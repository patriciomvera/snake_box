import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2400987 : Store4 := (node (node (node (node (node (lf 155653) (lf 16040452267) (lf 140202833862871) (lf 3359031)) (node (lf 12013723795) (lf 2072763) (lf 1071983720075411622) (lf 3359083)) (node (lf 32437673631771) (lf 1925339) (lf 1974385) (lf 32437673631771)) (node (lf 6778363939) (lf 122609976533143) (lf 115457138711704186634747966) (lf 6778363939))) (node (node (lf 1122313) (lf 11879653521) (lf 106390194929471084095537184) (lf 3342661)) (node (lf 99516071190675) (lf 69823216672799) (lf 1941613) (lf 3219847)) (node (lf 4228128799) (lf 62128917192781) (lf 974947) (lf 4228128799)) (node (lf 56628540137507) (lf 16846135515) (lf 3195139) (lf 56628540137507))) (node (node (lf 24740957888517) (lf 12282388643) (lf 13060772241828668530722) (lf 3375445)) (node (lf 30238650343447) (lf 9371806279240076607646) (lf 139104396091621) (lf 1245208)) (node (lf 1318945) (lf 5704933395) (lf 137454121795762) (lf 1318945)) (node (lf 3825541159) (lf 68725718556701) (lf 3211535) (lf 3825541159))) (node (node (lf 5436088337) (lf 105015642742935) (lf 15839568098) (lf 3342687)) (node (lf 963870386419851410) (lf 125908377182341) (lf 69826438324327) (lf 1966192)) (node (lf 123705863905425) (lf 121510330785989) (lf 16980599019) (lf 123705863905425)) (node (lf 1053944578930204834) (lf 9298167940976811278492) (lf 3326235) (lf 1053944578930204834)))) (node (node (node (lf 1335443) (lf 1450033) (lf 140202699612319) (lf 3522871)) (node (lf 15944596496403) (lf 1417373) (lf 1621357445551783976) (lf 3309935)) (node (lf 10404369013426501156891) (lf 6241787981) (lf 111225898279995991999184976) (lf 10404369013426501156891)) (node (lf 6778363945) (lf 122060220711062) (lf 140203773386943) (lf 6778363945))) (node (node (lf 84122371432581) (lf 8855234388183685070992) (lf 123710025212065) (lf 3293511)) (node (lf 86321931657349) (lf 12819325103) (lf 68726792478765) (lf 3441021)) (node (lf 4228112407) (lf 15101206733) (lf 1007699) (lf 4228112407)) (node (lf 100616656707747) (lf 9224371956933029675162) (lf 3285391) (lf 100616656707747))) (node (node (lf 112710479126669) (lf 1482805) (lf 15772475619) (lf 3539285)) (node (lf 87421443301523) (lf 1613893) (lf 132507057627309) (lf 1409068)) (node (lf 53328528777241) (lf 14698586323) (lf 7986798679) (lf 53328528777241)) (node (lf 97318121824393) (lf 123709890977949) (lf 3358995) (lf 97318121824393))) (node (node (lf 14027071633) (lf 104465886920854) (lf 1892455) (lf 3490145)) (node (lf 84628054144109948558278664) (lf 21878325319) (lf 140203907735787) (lf 84628054144109948558278664)) (node (lf 1335331) (lf 120960574963860) (lf 17114816699) (lf 1335331)) (node (lf 15906218155) (lf 53332690034775) (lf 3178785) (lf 15906218155)))) (node (node (node (lf 4630585349) (lf 11879702701) (lf 1144036915530088606) (lf 3522875)) (node (lf 46732801122323) (lf 1135009372759752860) (lf 109412288176133265261609002) (lf 3482023)) (node (lf 981886983952629915) (lf 14027432133) (lf 132507192107217) (lf 981886983952629915)) (node (lf 6778429485) (lf 53332287348761) (lf 140203706269886) (lf 6778429485))) (node (node (lf 10268778629) (lf 3959873587) (lf 1013431976714698912) (lf 3244363)) (node (lf 117110136316053) (lf 12819292319) (lf 68727060930605) (lf 3359103)) (node (lf 10805829783) (lf 16175079633) (lf 679987) (lf 10805829783)) (node (lf 127005875314855) (lf 68725718605909) (lf 3449251) (lf 127005875314855))) (node (node (lf 1433745) (lf 1499191) (lf 1876069) (lf 3490135)) (node (lf 118208171548823) (lf 1459221259950268420) (lf 9298240007368015970476) (lf 102266795671606)) (node (lf 10805829789) (lf 14698569875) (lf 8389615723) (lf 10805829789)) (node (lf 96768366002312) (lf 139103322218709) (lf 3375385) (lf 96768366002312))) (node (node (lf 1812111379) (lf 31339638497305) (lf 108202919607636519910162470) (lf 3342691)) (node (lf 84628054252200188107194376) (lf 114362498449544) (lf 140203773485287) (lf 84628054252200188107194376)) (node (lf 6644129827) (lf 1761367) (lf 14020102025499227553884) (lf 6644129827)) (node (lf 3154468903) (lf 69825498701855) (lf 3408169) (lf 3154468903)))) (node (node (node (lf 10000343173) (lf 11879686313) (lf 53332690018385) (lf 3547567)) (node (lf 46730922074117) (lf 69823216705591) (lf 15906726059) (lf 3539315)) (node (lf 51129505521691) (lf 15906480325) (lf 132507124990128) (lf 51129505521691)) (node (lf 30239321546787) (lf 6376087579) (lf 70926889525345) (lf 30239321546787))) (node (node (lf 11342585993) (lf 12282405043) (lf 6913040483) (lf 3178833)) (node (lf 7822122132367603810436) (lf 105015911309487) (lf 132507057873125) (lf 3506559)) (node (lf 12819095703) (lf 1080987069898653840) (lf 2056371) (lf 12819095703)) (node (lf 819750800968704162) (lf 53332555767837) (lf 3211529) (lf 819750800968704162))) (node (node (lf 1140957193) (lf 93696104703966975552176150) (lf 7047258181) (lf 3211615)) (node (lf 118209782210711) (lf 15369674949) (lf 69826572574827) (lf 1753174)) (node (lf 10805813401) (lf 12544200349672429731860) (lf 8523833435) (lf 10805813401)) (node (lf 32438613270563) (lf 139103053717709) (lf 3522841) (lf 32438613270563))) (node (node (lf 10134659219) (lf 9224227823600260169882) (lf 131407143526567) (lf 3359079)) (node (lf 84122707067016) (lf 13960249480) (lf 1080995317913796782) (lf 84122707067016)) (node (lf 1017911383730471075) (lf 103367511432038939215151126) (lf 1711438235534458972) (lf 1017911383730471075)) (node (lf 7449600047) (lf 12913288357382577635358) (lf 3424565) (lf 7449600047))))) (node (node (node (node (lf 286725) (lf 12819226791) (lf 123710025162911) (lf 3408183)) (node (lf 14161207443) (lf 1482925) (lf 62129454243941) (lf 3457387)) (node (lf 32437539397651) (lf 15705260236) (lf 70926084202605) (lf 32437539397651)) (node (lf 6778429475) (lf 122060220809414) (lf 115457138711704186634616894) (lf 6778429475))) (node (node (lf 22541666164741) (lf 16174686377) (lf 106390194929471084095471648) (lf 3162439)) (node (lf 117108257235091) (lf 11732412989545260630046) (lf 68727060930667) (lf 3375485)) (node (lf 6375612447) (lf 62128917192721) (lf 974931) (lf 6375612447)) (node (lf 56628540203047) (lf 14832853147) (lf 3227907) (lf 56628540203047))) (node (node (lf 42334217805837) (lf 12282388627) (lf 15504023779) (lf 3391829)) (node (lf 47832447000599) (lf 1564849) (lf 132507057823949) (lf 1277980)) (node (lf 18144022470681) (lf 5839151123) (lf 8523800679) (lf 18144022470681)) (node (lf 2751782921) (lf 68725718491165) (lf 3244303) (lf 2751782921))) (node (node (lf 10805715081) (lf 104465887019174) (lf 15369781444) (lf 3375457)) (node (lf 1253401) (lf 1026937276964839556) (lf 13503521126143666995246) (lf 2064508)) (node (lf 15100813465) (lf 121510330785941) (lf 16980599003) (lf 15100813465)) (node (lf 1053944579064422562) (lf 9298154428528259072156) (lf 3490077) (lf 1053944579064422562)))) (node (node (node (lf 10872832132) (lf 62125695672361) (lf 140202699579551) (lf 3359035)) (node (lf 46730922074131) (lf 2072749) (lf 7315742763) (lf 3375473)) (node (lf 10404369013426501148690) (lf 6241755205) (lf 111225898279995991999184944) (lf 10404369013426501148690)) (node (lf 3557105669) (lf 999917328870719638) (lf 140204511707358) (lf 3557105669))) (node (node (lf 92918464454789) (lf 3691421747) (lf 123709890896033) (lf 3342663)) (node (lf 117108525703317) (lf 12819325087) (lf 68727060930661) (lf 3473789)) (node (lf 6375596055) (lf 16174948557) (lf 1007667) (lf 6375596055)) (node (lf 127004935774371) (lf 1810525) (lf 3293443) (lf 127004935774371))) (node (node (lf 918828892453707908) (lf 3825639445) (lf 15504007331) (lf 3359063)) (node (lf 100615582834835) (lf 55531042086981) (lf 139104127590605) (lf 100067638165556)) (node (lf 53328528777233) (lf 14295916691) (lf 7986798647) (lf 53328528777233)) (node (lf 96768366002312) (lf 139103053766869) (lf 3211543) (lf 96768366002312))) (node (node (lf 7674638256168252833928) (lf 31339772813353) (lf 61029808365639) (lf 3514795)) (node (lf 84628054252200188107210772) (lf 15503909063) (lf 140203907735783) (lf 84628054252200188107210772)) (node (lf 319523) (lf 117112082825364) (lf 16846250171) (lf 319523)) (node (lf 1062946280693907596) (lf 69825498701915) (lf 3162407) (lf 1062946280693907596)))) (node (node (node (lf 172037) (lf 11879702697) (lf 1843297) (lf 3244351)) (node (lf 15944596496389) (lf 1564735) (lf 16040960235) (lf 3359091)) (node (lf 981886983818403986) (lf 14832771277) (lf 132507192107185) (lf 981886983818403986)) (node (lf 6778363909) (lf 53332287332377) (lf 70927023841393) (lf 6778363909))) (node (node (lf 11342520453) (lf 3691405347) (lf 123709957996704) (lf 3260747)) (node (lf 117108525670533) (lf 17114325175) (lf 68726792429645) (lf 3383707)) (node (lf 12819112095) (lf 15101206673) (lf 13651140118577370775602) (lf 12819112095)) (node (lf 127005338427555) (lf 68725718605853) (lf 3514795) (lf 127005338427555))) (node (node (lf 1433759) (lf 93694038668630720082395158) (lf 7315693667) (lf 3539287)) (node (lf 118209782161559) (lf 14295867589) (lf 9298226494919463764140) (lf 1490998)) (node (lf 10805829785) (lf 981902380739747986) (lf 8389615707) (lf 10805829785)) (node (lf 11812544648) (lf 123709890928797) (lf 3408153) (lf 11812544648))) (node (node (lf 5570207763) (lf 1531963) (lf 108203214755541699262988326) (lf 3391845)) (node (lf 88520954929289) (lf 114362498449544) (lf 140203773485231) (lf 88520954929289)) (node (lf 11476983971) (lf 52232775721031) (lf 1711438235534573676) (lf 11476983971)) (node (lf 7449468971) (lf 69825364451415) (lf 3309867) (lf 7449468971)))) (node (node (node (lf 13221568645) (lf 132503030833321) (lf 53332689952801) (lf 3178821)) (node (lf 46732801155093) (lf 69823216705583) (lf 16846282987) (lf 3252619)) (node (lf 10478164982626875818004) (lf 15906611405) (lf 132507124760752) (lf 10478164982626875818004)) (node (lf 30239724216359) (lf 104576584825608357357961242) (lf 1729453183866896480) (lf 30239724216359))) (node (node (lf 11342651529) (lf 12148170915) (lf 7181475939) (lf 3244369)) (node (lf 7822230220957683957892) (lf 140200551866551) (lf 132507057873069) (lf 3539327)) (node (lf 14966579351) (lf 1728595) (lf 1859795) (lf 14966579351)) (node (lf 1035923583082487970) (lf 68725987057693) (lf 3326217) (lf 1035923583082487970))) (node (node (lf 5435957261) (lf 93696104730989123407757334) (lf 7315693637) (lf 3244383)) (node (lf 819742003801809042) (lf 14295801989) (lf 69826572574823) (lf 1835104)) (node (lf 10805813393) (lf 12544182333624451366932) (lf 8523833403) (lf 10805813393)) (node (lf 58827831877675) (lf 121510330736797) (lf 3162395) (lf 58827831877675))) (node (node (lf 10403094675) (lf 1532085) (lf 130857387704518) (lf 3408231)) (node (lf 87971199107208) (lf 181426532859980) (lf 1144046262788374702) (lf 87971199107208)) (node (lf 3020234787) (lf 103367511405016791359471638) (lf 139105000063196) (lf 3020234787)) (node (lf 11879702699) (lf 123710025195735) (lf 3473717) (lf 11879702699))))) (node (node (node (node (lf 141839281831940) (lf 16040452263) (lf 140202833862815) (lf 3424567)) (node (lf 7748434236364146507923) (lf 1482909) (lf 62129454243881) (lf 3211631)) (node (lf 50031738724379) (lf 1679437) (lf 62129856716849) (lf 50031738724379)) (node (lf 3557138473) (lf 122060220809366) (lf 115457101795695841518534718) (lf 3557138473))) (node (node (lf 22541666230281) (lf 132503030800529) (lf 106390194929469984315408416) (lf 3211591)) (node (lf 117108525670547) (lf 11732696719070832476190) (lf 68726792478821) (lf 3391869)) (node (lf 2080595991) (lf 1513262256791060496) (lf 974899) (lf 2080595991)) (node (lf 10847144907794660253730) (lf 14967070931) (lf 3252619) (lf 10847144907794660253730))) (node (node (lf 9887797121270329483268) (lf 12550824099) (lf 15772459235) (lf 3424597)) (node (lf 47832447049751) (lf 1564833) (lf 132507057823917) (lf 1376296)) (node (lf 53328528793625) (lf 12470404365078758055954) (lf 8523800663) (lf 53328528793625)) (node (lf 7046766631) (lf 123709890978005) (lf 3260687) (lf 7046766631))) (node (node (lf 11879456905) (lf 104465887019158) (lf 129757741859012) (lf 3408225)) (node (lf 48932092911641) (lf 1630279) (lf 13503584177088541573166) (lf 2080894)) (node (lf 15100813457) (lf 121510330671253) (lf 17114816747) (lf 15100813457)) (node (lf 1417261) (lf 9298167940976408625308) (lf 3522845) (lf 1417261)))) (node (node (node (lf 1089541) (lf 62125695672337) (lf 1008928926708973726) (lf 3391803)) (node (lf 29139004465171) (lf 2072733) (lf 7449960491) (lf 3408241)) (node (lf 837756402579759250) (lf 7315497029) (lf 111225344864161882050265136) (lf 837756402579759250)) (node (lf 6778429481) (lf 53332287348821) (lf 140204511707326) (lf 6778429481))) (node (node (lf 9731907717) (lf 3959857203) (lf 123709958095056) (lf 3162443)) (node (lf 99516071190661) (lf 17114325179) (lf 62129722662957) (lf 3506557)) (node (lf 6375858207) (lf 14027432081) (lf 811091) (lf 6375858207)) (node (lf 100617059377319) (lf 53332555817045) (lf 3326211) (lf 100617059377319))) (node (node (lf 148437157003280) (lf 1387139475112869908) (lf 15772442787) (lf 3408215)) (node (lf 118207768879251) (lf 55531042021381) (lf 139104127590573) (lf 116560312827956)) (node (lf 53328528744465) (lf 14698602707) (lf 7986667575) (lf 53328528744465)) (node (lf 11812544678) (lf 121510733455517) (lf 3227927) (lf 11812544678))) (node (node (lf 1204243) (lf 31339772813337) (lf 108203214782563847118798918) (lf 3539297)) (node (lf 84628054252196339615170568) (lf 15436792007) (lf 132507192058031) (lf 84628054252196339615170568)) (node (lf 352291) (lf 990909030104334484) (lf 16846119099) (lf 352291)) (node (lf 3288719399) (lf 69825498701911) (lf 3211559) (lf 3288719399)))) (node (node (node (lf 4630683653) (lf 132503030849705) (lf 53332690051153) (lf 3277119)) (node (lf 29139004497941) (lf 34638576148527) (lf 15906726115) (lf 3391859)) (node (lf 1286173) (lf 15906513101) (lf 132507057660081) (lf 1286173)) (node (lf 6778429445) (lf 1794139) (lf 70927023841377) (lf 6778429445))) (node (node (lf 92919001391241) (lf 3691405331) (lf 123709823778976) (lf 3293515)) (node (lf 117110136283269) (lf 17114325167) (lf 68726792429613) (lf 3408255)) (node (lf 14966595743) (lf 16174948497) (lf 2056419) (lf 14966595743)) (node (lf 127005875298467) (lf 53332555767885) (lf 3547567) (lf 127005875298467))) (node (node (lf 11678236816) (lf 93696104730989123407855654) (lf 6778806341) (lf 3490139)) (node (lf 100615985488019) (lf 15369609413) (lf 1957999) (lf 1523770)) (node (lf 123705863954585) (lf 1744981) (lf 8389615675) (lf 123705863954585)) (node (lf 1400875) (lf 139103322218701) (lf 3424537) (lf 1400875))) (node (node (lf 1812127763) (lf 11585104751532957909034) (lf 108203214782563847118569510) (lf 3424613)) (node (lf 720660063086346376) (lf 13289160840) (lf 140203773452463) (lf 720660063086346376)) (node (lf 12013854883) (lf 48934106488855) (lf 1711438235534573660) (lf 12013854883)) (node (lf 4228243495) (lf 12913153249393756520478) (lf 3375413) (lf 4228243495)))) (node (node (node (lf 10000375941) (lf 11879686289) (lf 106390194929471084095537232) (lf 3195205)) (node (lf 46731190509573) (lf 69823216705567) (lf 16040943787) (lf 3449251)) (node (lf 10478164982626875768844) (lf 8707854109071898083468) (lf 132506990543024) (lf 10478164982626875768844)) (node (lf 56628003282983) (lf 14967087323) (lf 3162371) (lf 56628003282983))) (node (node (lf 756688309946753156) (lf 12148170899) (lf 7181492323) (lf 3342673)) (node (lf 1237015) (lf 140200551833775) (lf 139104127639781) (lf 3211649)) (node (lf 14966841503) (lf 5839167571) (lf 1859763) (lf 14966841503)) (node (lf 1035927981531652258) (lf 68725718556749) (lf 3178765) (lf 1035927981531652258))) (node (node (lf 2214731785) (lf 93696104730988573316399126) (lf 13134568226422340206660) (lf 3277151)) (node (lf 963857191877664914) (lf 15369543813) (lf 62129856897071) (lf 1867876)) (node (lf 15100813469) (lf 12544200348022960848916) (lf 8255266875) (lf 15100813469)) (node (lf 10994736874783114616866) (lf 8265136760400524181660) (lf 3195163) (lf 10994736874783114616866))) (node (node (lf 12013707411) (lf 1532077) (lf 130857387704486) (lf 3424615)) (node (lf 87971199090824) (lf 1794253) (lf 1144046262788341934) (lf 87971199090824)) (node (lf 3557105699) (lf 103367511432038939215052822) (lf 2089087) (lf 3557105699)) (node (lf 11879702695) (lf 140202833862875) (lf 3506485) (lf 11879702695))))) (node (node (node (node (lf 1335429) (lf 8781505959783715651750) (lf 140202699612375) (lf 3506487)) (node (lf 1220629) (lf 2072757) (lf 1621353597059760168) (lf 3285391)) (node (lf 10404368998033204142098) (lf 5436448837) (lf 62129722499121) (lf 10404368998033204142098)) (node (lf 3020234757) (lf 118211594469526) (lf 140204578693311) (lf 3020234757))) (node (node (lf 1188972292932182020) (lf 16174686353) (lf 123710025212113) (lf 3227975)) (node (lf 117110136283283) (lf 12819325111) (lf 59930565189677) (lf 3416479)) (node (lf 6375596059) (lf 1513271052884082704) (lf 1007715) (lf 6375596059)) (node (lf 96218610196643) (lf 16846151899) (lf 3260675) (lf 96218610196643))) (node (node (lf 95118293082253) (lf 12550824083) (lf 15369789603) (lf 3490133)) (node (lf 10256777031044749778962) (lf 12752126112) (lf 139104396091597) (lf 131952938975276)) (node (lf 18143888220177) (lf 14430150867) (lf 8523800631) (lf 18143888220177)) (node (lf 89464347826477860678582280) (lf 139103322218715) (lf 3326223) (lf 89464347826477860678582280))) (node (node (lf 14026940553) (lf 100617260679318) (lf 15839568068) (lf 3440993)) (node (lf 84626873552489231146975240) (lf 21878194247) (lf 132507192090855) (lf 84626873552489231146975240)) (node (lf 8264866511433774596240) (lf 120960574963908) (lf 17114816731) (lf 8264866511433774596240)) (node (lf 3288703019) (lf 1826911) (lf 3522847) (lf 3288703019)))) (node (node (node (lf 73733) (lf 62125695639569) (lf 1144037465621479582) (lf 3440955)) (node (lf 46731190509587) (lf 16979959965) (lf 7181459499) (lf 3457393)) (node (lf 981871590655615122) (lf 7315496973) (lf 111225898279994892218925104) (lf 981871590655615122)) (node (lf 3557138437) (lf 48934106603545) (lf 140204511576254) (lf 3557138437))) (node (node (lf 92919001325701) (lf 3557187603) (lf 123709958095008) (lf 3195211)) (node (lf 117108257235077) (lf 12819292335) (lf 68727060930637) (lf 3539325)) (node (lf 86441664369572614550798358) (lf 123709085556881) (lf 811059) (lf 86441664369572614550798358)) (node (lf 127005338443943) (lf 53332555816989) (lf 3350935) (lf 127005338443943))) (node (node (lf 1302673) (lf 12148162708) (lf 1053968771944571042) (lf 3424599)) (node (lf 100615985504407) (lf 1459212463857246212) (lf 130307497500845) (lf 1474612)) (node (lf 10625756950164884652048) (lf 14430134419) (lf 8523849851) (lf 10625756950164884652048)) (node (lf 11342758024) (lf 123709890928845) (lf 3277079) (lf 11342758024))) (node (node (lf 1543675923) (lf 31339772715033) (lf 108203214782563847118798886) (lf 3309923)) (node (lf 84628054252200188107210760) (lf 13960265924) (lf 140203907735727) (lf 84628054252200188107210760)) (node (lf 2886000675) (lf 120960574849172) (lf 2072701) (lf 2886000675)) (node (lf 4228259887) (lf 53332690001951) (lf 3227943) (lf 4228259887)))) (node (node (node (lf 565253) (lf 16174686383) (lf 53332690051105) (lf 3350935)) (node (lf 46731190542357) (lf 34638576148511) (lf 16846266603) (lf 3424627)) (node (lf 18143888236565) (lf 14832738501) (lf 132507124990160) (lf 18143888236565)) (node (lf 1368103) (lf 6376104027) (lf 70927023743073) (lf 1368103))) (node (node (lf 10268844169) (lf 3959840803) (lf 1859683) (lf 3342667)) (node (lf 6641530511650192507012) (lf 17114325151) (lf 68726792233005) (lf 3441023)) (node (lf 10671579287) (lf 132506252353681) (lf 2056403) (lf 10671579287)) (node (lf 127005875364007) (lf 68725987057749) (lf 3178761) (lf 127005875364007))) (node (node (lf 1187857) (lf 93696104730989123407855638) (lf 7315726437) (lf 3162463)) (node (lf 118209782145171) (lf 13758931077) (lf 62129856929895) (lf 1736788)) (node (lf 15100813471) (lf 12544200349672429731908) (lf 8523833451) (lf 15100813471)) (node (lf 32438747504683) (lf 123709890863261) (lf 3490073) (lf 32438747504683))) (node (node (lf 82814444134824463330082835) (lf 11585104751532957909018) (lf 108203214782563297027211302) (lf 3457381)) (node (lf 87971199107220) (lf 13960265864) (lf 1144046262788374758) (lf 87971199107220)) (node (lf 15235080355) (lf 103367511432038939215151174) (lf 1711436586065690716) (lf 15235080355)) (node (lf 7449468967) (lf 12913288357932669026334) (lf 3391797) (lf 7449468967)))) (node (node (node (lf 13221666949) (lf 16174686381) (lf 106389051217826615441096736) (lf 3227973)) (node (lf 46732801187861) (lf 69823216672815) (lf 9224444023324234498218) (lf 3187075)) (node (lf 14832345237) (lf 1712209) (lf 1007735) (lf 14832345237)) (node (lf 56628540153895) (lf 14832853203) (lf 3187075) (lf 56628540153895))) (node (node (lf 24740957921293) (lf 12550856883) (lf 6913024035) (lf 3277139)) (node (lf 30238247673875) (lf 140200551833759) (lf 130307900350637) (lf 116558433779736)) (node (lf 8191210140627843104918) (lf 6107603027) (lf 1728691) (lf 8191210140627843104918)) (node (lf 1384489) (lf 51132995575837) (lf 3162383) (lf 1384489))) (node (node (lf 5435957257) (lf 100617327796375) (lf 129757741859012) (lf 3318163)) (node (lf 963870386419859607) (lf 125908377247941) (lf 69826572574767) (lf 1884262)) (node (lf 10805780625) (lf 12544200349672429617172) (lf 17114833147) (lf 10805780625)) (node (lf 1053937981860438178) (lf 9298167940976811344028) (lf 3277083) (lf 1053937981860438178))) (node (node (lf 14161191059) (lf 1532061) (lf 127008761233574) (lf 3178857)) (node (lf 1269787) (lf 1925325) (lf 1144045712696983726) (lf 1269787)) (node (lf 3557138467) (lf 103367511432038389123694614) (lf 115457138711704186634747998) (lf 3557138467)) (node (lf 11745452199) (lf 123710025195679) (lf 3522869) (lf 11745452199))))))
set_option maxRecDepth 524288 in
private def p2400987 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14ec1c1468783ae16921bdc6070c6a0dea341c04f04511a062a382548cdf13c423d465184561944126866b8dd6180a32fc4450a810916123824500150db618d831906d9195e21d85c68cab14dc1b546518456095a31fc22b04a9185e2a688188b5b185c2d645e18c2e17822ddc6170b750bee32f82fa800b197c00246298cbe18a22d3c6870b4d17be34d85ee8b9b1a6c2e646278d36189a317c6a10c5d168635085a08c3b1a8430e404d8d3e01322f5c69f0bd5176e34f85da8c471a7c32b46198d3e188a097c619025d172634e85c88b871a9c2e1460d8d4e18321cdc66b073518d633586508b7f1a442df45e78d221a3a248c6b3092101de35980768a671a6429945c98d2e14ca2e1c6950a65124634084908b7f1a0c24844418cde11021cdc65507350d1631f834485f718d417d412f8bce04ba03bc5c900ed01362df804c8b57170c02640058b5600122d3c5a7000916b62d6800490330e3c40c46e98a961ba23bac2310ee9208e01d81ce90431f042ba481f85660b1a40ec401085d206e175847a90330cf40618378902f0bac3e345c58b8a01323fdc3c10ff516862d08004902b00ac0e548138d5215ca308c6190c21182e359860a9023111c0bc480f81ae09922e3c6b30b8d19c600284410b5a185c338480d81b20992405c5390b1d20261d0839d0b1d1ef63de824c900f14e413148058f7215d2401c03b01f9200626284668fff05d42a045e9809a16fc34f85e88ffb13c42c647fb813e17e23fcc54f0ae918561758388854b0a9430a804c8b8b1a1c2e247f784561e7a3fac54f0b050f8e08a83e28193032407b47f38592021c1ae47f1867a0d623f7c0cb01e91fb60d682628fd7146c28e831b09260c0a3f4c29309aa16023f3c39f073a0e0a3f2c31706260bba38dc4d50e351f8e15882af00a91cfe110873e893716442c785390936098c0d884f88fc30af415f80548e83034c07d46478c8e1d042bc43e5867a0dea1efc3e505fa0f7a3efc033039d1e0e29285230fad17e612685f90f0615d23eec443088a13fa3edc54f0b2a160a2cec69f0b3a001230fc69b0c3d1f6601d81d0898f131c2bd47d7849a1f5638783588fa715543e8c3bb0ae918de31b82fa81cf09342fb80e68f9f0e4c04d80f10bee09323e6c22b04b104ce1338265040604ca3e5c7c30c8a15d23e4c24f0a7e0daa3e3c03b05e91f1621e843f0de51f0e1db83588f8314a41ac47bf818202fc2d247bd8a620d623ddc5770f7319141ac47b78ae61a3428747b583521c923d9c0c30a9a095a3d8c21d042201523a4c149084919de3a486768bb312ac2b945d58d3a17522dac5b50bb117062e0804c8f5f035c13346318c620bea20bc41701d51eb61f3841e8f57034c13247a981360d6a3d3c0f3039518ce0d482628b530bec2d486328f4b14dc16983668baf19ac2eb47a385ba118a3d0c4430e691e7e2a5819f04a91d8e2aa85930532151c3b185728c971acc325479d82be1e6e11082c68c2b171434386148f33110c3a3479785c2118a3cac3fb0f270d341c14791819e0152388c7110c151ac635886b30be91e3e37e86a2842b085402a478d89721e2e222845e8f1300c416d82f48c5b089c10b80548b3f167c31682fa8f0f0c8c28747858a9e15ca3c1c69d0d511e0619e83788eff065c0d886df0872150c237477d8ab609d23bdc5250a56160a3bcc6cf0e97063436e46458d5216ce34e86448b6317e42fe85b10b661aa4323874a8eef08640e547758a8e0a6412b47738a5615d23b8c2d908bd1dbe175838a8edb111c230462f8c5e0bea2f1c5b30bc51dae200858e855714dc1c242a985520aaa3b4c3ed0b051d9e29d83688ecb0ca421a47638b061d8639086a28ebf0ad415b80548ebb16641db84248eb70a9c13247598886117a3abc4c108c11d5618c83170af51d4e2af857a8ea30bac1c3474f8a9e12d42b9474d8aaa15d23a5c35d0a5215d23a4c6910d551d1e16c84628e8b0acc2c642ab855601523a1c1ad055e09a23a0c66b0d5904ce09980548bcb16d42f2473f84260152339c6a70ce51cf614386e286230bdc17a831105c51cee1dd811c8e6314ec223873106d51ce619e835a8e6f0f042bb473585d611fa2eec6a10bb9021605380848d8f086411186c68e670cc421a47318146002a042c34b01091cbe16c82f48ceb1a7433a472d8446146a395c2990b05180630086b30ba11ca626e84d70e4f013417d85c10d4218ba392c26304ce04e406e46698cd619a2352c4210d4a1a9c332468d8dfe1a32391c7210d1519f634e867c8c1316d430447218d661ac238fc44308f91c761f684208e370f9c2bf4719868e0e12302c69d0c09193e35b869d0c9d1c5e12685ff8b6a17fa38ac34707051c4e07685f78bee1a9c2e946938a6615d434987118d661a8a387c7030bf91c361e085748b8f1a4c29945b7809a009c2df869f0b6d16be02685af0b8d1c2e1dd84208e13055c0b280548e0f08b42bb824d0e0b1bbc35447038b66191a380c22d04991bfe35386a48cf31acc33c46fd8d66180237dc22503a6019c28e46f9823a046c020810302021696002804d0b421a842e045a3800a16942d146f78d2219da37ac22b0499190e35386428de7001417d85a30d3618c2378c3d10af51bbe2d885f88ddb15542b946eb8d4e17da374c1a309ba11ba1d7c3af07d21082373c2d906cd) (q (ReplayFast.packedGroup 6 0x198c0c886c90cfa1b641c8828905161b0c45286e28cfb1b7c2a188f70efe19f435b8903122915fe390857f1206156c37188db85021b521bec1b10d161b641c8837d03a31f8c01c822103a10df62a2826904c602f429e823f08fe11f436a82e509aa156c1be468b83621a2a20ac3ed0db2244c20a88f70e6b0644364468b85d61cd423f82210426243220ac597032e06c436f854309b6120c46d867b0cf21bfc34581910a121b2420a8579122b0a2c3714913895612b447cc69d0dc523de10c87af11ee002c01981ca91ef18cc47b87768e6b06c439a853d036223e2488c2d90f15243e13886ce921b14f4485c7e3101a015215cc23f035a0ae4131402b844200ac0e949098d9e09b43694907800e0064454801f03a6118c0fe844303791d863b0876891c3238435a47b580121ed2482c1db09210e2e1a780d7071504e6133813904c5240e2a785950afd239628e88e50a35240619e83c1012e1eea47fc24301b907ae0f5829091fb14fc127467786d60da416483ab08ba19dc2bc42bd835a0af413147b584821ed2319c2410c6523ee01982dd05e523e613181d111ef00e43f147138a86136c25584830e26142c149868b04c619e40cb88da8e370bac40d871b070523d601981d28c8b0c5419c424b876e092c2bc86450f851c4e2a784ab0e25206614c881891e712ac3464647812e0f04323835891e3025c1e0880491df0bac17a48ed86d2029c00548eb867a025c1e084b50f7523a6255854f11d1236612188d891d315c446fc54311bd23663f188d900a9239e02a875f058e04d42c748e5892613fa471c3bb02921a92470c6ff0e9d237e26d86a30cf2236a46ec2310532097246dc439090611ba46cc0d504c9235e01d81d291ab00e40e945058d2a141424848d387fa159c2c748d1848206d413348cf81ee006407d42e380360b8a466c3c110c51afe04f80950d7d211e1dd86a48fa3153c3e847af84861eba1a8c567108d01ee1a8807b075122fe45f82588f831f042b848b38442084c3f18055019e09a21d9c3b3116516762ce861b059d232e27a82b50b19232607e813101f117be2f785aa811b0234126415b8306168a0a8c15b02a1231e27384491035231611181cc82a3054402a48c388861e84245881a9183086c28c47238aa212a42b9471389061c8a2d2c38f018608ac04d87130d2d066e0cd81990b4922fe0e180ec917b1bf433c825908e602f41728386917710041c183890a6e0d3c06d81390b1d22e61c983b70841026604580990b4122de04485a2916b08cc12c47238d4e136c39148b38aa615d21f4c3ef07d21c9a405c131026a202a3eac09b0faa1abc35485ff0b661ef23eac09b0ee615d434b85290fa922c62c98784915f128c2a88572915b0b6423347cb867a0edc3e548ab867a026c3e146a58d4a15d2454c019039d229e00d81ce914b052438548a387560d9a1bec86f0c9e0df23e4c0b10f912286164845c9017202c132489f870e0e0c09d889d80f2036a44dc31705c5223e30386050c6a1adc447489981fa01e40704897867a0dda44ac34706cd224e2ac857e8d2b0c8c34a489181860e443d9853106f1223e1bc85290d65180612c860101d91936321864c911b026c32842e185c2119a445c4470e8d22260a480ea910f0c5c233478f8f1e0962442c2d906d5173e12c82550b4e04a42e780c691070e4c115809b04da22063e1870f04991ee604b83c10f721c32101c203040a16320efc1ff03bd21b63d9886d0c2d077e0b981de842b089410a487f8472098a3adc23f0eb521f604080e090f70f141fe842e90f3008c04980f08f231f8c1318265036e1e4243bc23904cd21d612088738486002a119c233046a1682438c2d908c614ec1b5468d8f0a199e346850a8bab1754333486f8a8a0fb42bf48598ae61a342844835812e0f0442c870c8bc320d4382874c891708140dc407584ee01d4083c27504ee122c08385e10c6d1ede258820b0f6d21b631a860690d7035c1a787508e730e3c39c486987260edc42c857090cf08e41274865847a08ec0054863871e1fc2430c393064605343ae47298202050c08d450f8a1e142c19183210e51217e1c987c290bb0a5c14a85aa90b70d4411e854090b31aa42d9835e8d0b1aa42d9835686b70d041ad44e38d0a138a386c5550e19210611880c11081215e22581b508f9215614c858090a713642c0485185660992427c12504ed21361de84af0ae1212e00b82d09093110c2304847869a1502422c4d708d9210e22384648c47186c31183f890830a5c12b483f898215ea41ec22d0d2d0a7e150829f0b8120ee0a5842486130c24183835e907318bc185c35906160d6a1cbc39707e917a619f85c6872f0cfc1cb8358824704840918582829f17a40a744df8ab60a6c26f8580906f135423e4835845a09c434b483389b6150c2bf43ad867e0eb41ac483185aa117a391c7230a1516f62cf85bc905f132c25e8302905b124c27c482b80f20372414c64b0ba1209e1c9809707720d62041c0830a81209610181ba9033156c35947698ab61a9a359c5450ed11a9e2a184db0b011a862d5862705d1105e061833d072617d42fe864b0bae1c0c30b841706b11a7e14686c28d3b0a2c364469b804a05340784077868202fc03b469986820d6234bc09b04991a5619087268d231234002c0050be60772347c2eb08f6) (ReplayFast.packedGroup 6 0x1221d3c0e3074e133238ac7e10092038c36c854d0da606c4159826304d214e412180dd0276163a32fc1b1068e21ac175838308fe14cc203844b00160cb4181458790361c543b344cd868e0bac1c1889f0a66101c41d8368874f0d1c175886b070614cc203883b074d0f6e1a383da80931b14024874a863b18b418a40498f161f8426680490aca159c181831d0b0e0ad43af8709065e10ca18ec4cd0f161f8402485650ace0c0c29c8535063a1b7c2a585490da61b6420085910afe13e41ebc20504c50c76266878b0fc201242b2856706060c74200859109ea1c241eb831308650f5e200859109ea1c2440e431d899a1e2c3f0865f013601242b486d50e0217f438185350db21ce416484628093038c02482b30da6152c2a686df0de21b62024c65f01361dac469858f0b1a1b642028549071e1b7c39988cb09e21b0c02a830307ae012419782d5063a133c3ca465f81c61b5c3b286d90572197c2b2856706060b7c1e788948cbf10041c2876b05660adc15a80db0e12020440e887b0cbe0f3c18147658dae153436982b311a61d9429b856506060b7c1e783668ecb153436982b311a6152436f8745119613c418187090dae0f3c3b247338a46149449244cd8f16133437189270db91bc617588ba899b114418b80e30dca1b8c2af86f10dae13341c787330db21b7c3b5854b05661b4a266c09b062e1b943c183ab099a1d4a492c3c10fad0b7e16f83028f171b6c3c58393013622062918525124a220437149258f060ee434f478b8db61b5c3c589249253111c2a0478b8dae0c5c372824912521e2c370877910130d1c37387150dbe152c36982b3101224ac38b85350aca15fc181492b844e0cd43f5492984920f2c3bc492783121a72492c785062e1b9436c854d0da60acc2a486df0db61e2c37084eb0e8a164429c8567081a04ec132478b8dc616642fc874a8e4b06d439247338db211a4175873311751bc62af86f1099b13343ca45f986aa147c29282d90f321b7c2a482b90dce0dac1d580870bf10f2e1a382d90dce0f641e58303105e1e2a3f0c3170dc91c5e3f0858f0b1a102c27780548cef1dcc33b86af010e1c5a477c3470dcd0cb601982d711dd00b601682d7065a0be218bc5470da6150c36f83170d8a151434586d892470d9c00f83688e2b231c17587150fca0e74181492185b60bba1d3c36906ce007c169887500160c0c22583a70a810c5e3a585430dbe1e6418b49198ac2158c1814915817a1d6a18bc3170f2b061436443178dae0c5c48a4785830a1a72399c6dd0db21b7c48b82eb036a1e54435800b105e0b743ac43178136151436c85430dbe09c40df80e30a46149434b85fd0e06217c36d87330b261b8417588c706621e5448c830305ee0b5c18b876500c600f2399c5230136149413886970bfa1c0c42f86db0dde1aa42b7851f0ff61e143fc86c30756057449087331119248629282710d2e1bbc35487850942151c36985450db2150c36f8451122e21ac0da891f8016247616e846692370b74005491986620bba48bc6df0db21e8436e436f85b20dba447c3cb10770f6418145bf87da223a26cc4d90b7d0c8e191883a8fab0edc3ea441d81861072489c4af0af1243e2588572921b14a441949038696002a47bc27b0da905ce0b981b884cf032c133468184621a023fbc26b0fed23ce037825891d308d405f825884b704a4075425384b6149412948dd836a098a45fc26b0da517de2fb80ea9157026c360488d8dba1b8425586e28d67153c35944bf897e2232448c22b0f652236267830287b70b4c1ed836690e70b6c059836a8ee7147c2b9468185321a0234cc6eb0dfe1dcc126408b81161a6218ac51b062a1462422c3b706bd20de0a6802501dd1f0632186ff0f81205625c84609017062c0be85a28fbf065c41b47818772027c19e838d0fad18e61e5857a883b09b444640778b2623a2030c08b00ed01361db85950a9e15d4351872110de0e34325833d0a8a0fb41bb86a90b660d5c35686690d6607e43c081290842107403085ab0c4e0ba4183804d0c72136c19347cb84de22fa3dac54d11211a362c9868c8f5f164c479477f871a1f2a2d2c26d0b4919f615f880a8cdf0e4c4554077846a01da322c54711b918ae22188308aff130c418453f921e1b12299c4490cdd141e19f83410b5a18ac31b82e7108914163d986090a6513f602e85b6882b16642bc438181860e44444437d8a0e141215cc6d7068e1b62103c38105e105e6484890f0d8a1b3c20a86dd02f21b5415382070c660ae424c420792121b3c48786c5082a1b742cb84130a021b641f6837c82f31b3c484890f0d8a105436e859708261404103817906fb0df417680e303aa13f43da800b0fc613dc0d688d889fb0b7447d864508cd13de3ef887304c505e63678909121e1b1420a86dd0b2e1a2c0bc81ad035212660ea88d91216002c29e87a281af035c1a78384840f243c36289090b2e1b3c20a86dd07da1b643458179035a0f9c103890b0a7e097c1c24207921e078636281d5844223520bcc6df045a09cc280857d03c209043198447052605e43b481d50d7618443be41e18f5e002c0f487e304d2036413180550a7a13dc0f041e9844220520f0c213055e081c0e5801b08ca12640f481e089ef13f427b82130926072c00d8464882b10542cb837d0dbe150c26d84830afe))) (q (q (ReplayFast.packedGroup 6 0x14ec22587328ecb153c2ec463d8ab604041f8877b04ed16fe2df87b30c7a1ed23afc4c308cd18de25b84a90c6d1d461d8833f1009117e261845e8adb15b42a046f18a8e1bc2328c0950ca11cce49188ec893f111440a40a38146127a057c2d90e8e02bc4384713815a093a092c7210dfa049c092877b04ad0e6e19f839a8a0f0cf428340f38b2a03ca103c38d040d080e1c682028a0f148c28345058a9a1412359c5930e25147e2a1851e8ca30034328463f8b2a1f42101c545040502ae12080aa883b153420e422f8b2a1aca0ffc00d0c7d05ce0ff817281230244117824c8e6308cc12b46b18d6220f234bc22b0d2d1c960b781a48c67085431981ad039918ce10a88d500a9149631985248e2f034407d43bf877e0b2c1ab4715876215d2384c4db09061eba346c4b109b61a32378c6fd0e421a043ef85808c9f08c436a463d8c9e1dea2ddc3e5105203b2237c1f508dd03c61c9842501e2017c1848327004e16ec31e468b8682171a33bc2cb06bd195611786548cc316b433045598ab20fac2c140af815e1cc2333c23d0142093a32fc16b03491956048865486b702441ad451f89b6147a32ac3410fad15260cf86808a67027c37a40018002031a290c38d0dad147e33c872108de149c41944c9921a0de2024c6dd05ea012448d449f815e002a238c445093d03e611c80d301f223440f0408d901608bc046442387761a6207cc0d301f203dc031813286a30134371432d904a21da18ec09f0f0214ac3bf42d78dd6190c3de42078772027c3f8420387da225a0f0c0a1015a002a079c54f108d01d64278074815700243924029814e02d4005400d801a1b0401483db0dbe150c2a586e50da60acc069826504d214e4120858f040606ec20580658f3a0152014c00d0d8200a4371851f0dca02ac0af815902c6054c18b875f0d861b6c27a88cb00ca164429a85370ad2159c181840d0daa03cc18e86e081e70f9c1dd81410b321f4c356866908460c7c17587510902033407981b3040e0b5c00540ab8a3e1b94196875f01561b740c681e0865b11c428f86e500ca0d442908303001a1b0405586dd031a1b14175803b065a0c42238c47101570034360851f0dca0d4405582b70a6502ae28f86e500ca0d442908303001a1b041b885490992034405545f984fe1b521a8c51f0dca1b642a686d305660b1c00686c106a2033c3d8873f0d9216f60c286c48a67110c17584c9103614cc2a485890f260c0a2a4c2eb05aa0bd2290c5670a9102ae22186d90ea20d3423182d5060501962b287fc8053003436085210abe232c18b85f90b7a14842af88cb001a1b0401486d30a9a1b6403280d100aa00d405545bd80521b4c2a686d9001a1b0403280d101561cfc0e940ab8a421b4c2a680ab0db10196014800d0d821484369854d0db2157c46580fb00ca0adc2644065858e163c032840b00a900a6290800d0d82157c159844311960d4406580cf074e015401480fd003e118a290c6e50a3f003436085470da6151436c80d30a3e0d4407d80370fc5147e0af87e306a113de113851c8993110c3d0881b006e081402a44bb810e1dfa238c00d0d821b740c686c5100602bc051819100161b240d5821903990e9e43a88dd00150d46132826910ea06dc467831782be054c02a42bd806e03ea0f5c6c9099212ec18141e3898612e4181417585aa118a055c44311861e840ba8351105e2122024c1a9039d011601b8054805b199c2b9401d81561b0a006c249062e0124484853f0dca0acc1d383db001a1dac29c82bd12161c243cd400d80920924484853f062e1b941598633074e0f6c292800d01c6148c28f86db09ee1b7400e86d701360e4c32f86e3076e217c3dd8649111a12cc25284b50bca088c40f86c9028219f4144827d0d86059c36a873b0236015c02281050b79007627b80490db6092448483170dca14fc1d383db0dbe197c1a382b30c66149416d802d0a7215a42b285670caa0af448588731246078c181801d04420c6c0f5402d856618cc29280330b1e1d14203840b09aa1cfc238871709d200b418144718dc61b74290851f0dc222342cc848310b21dcc18f86a305e219e40e582e508e1197e27b85f98dba161e145873489ef01241248909062e1b94159853f074e13dc1ed4549880e163a27bc63309ee06b424c452590ea203c00543a780920924484853f0d160e9a1e5c1b10c6613da1d3c049062e1b94124853f12120acc0d8826901c6098c12180dd02760f2a024c3a700920c5c372852507b61b7c200854b0da60acc2c78539057a242c3848221103d14961d383170dca0124071852508020f2c37845258db2153436981b105660f2c1348263080a23fa1e5c1b10566201c2c743a7874e1b5c04d86db072622021d3c3a707b61f8436d86df079615242924471832e11c2292c0490a961b4c29285870a7215942b382bd12160c0c49587a48b0f01242a586d30a4a075438b45258dba1b8c1a385210a4a1b844468599090619da2a4c3a70fc20f2c37186db07b620242fc85990dc10f2e14586c9079613360c886dc87970f2c1edc6d90a921b7a1e6c1b103990e9e38a87e10db6197c1d384cd0da6038c1e684eb068e0bac44f8586879b1b8c370888d0b321dcc35785ff0dea021c04a86c3068e0bac1ed83690a660f34181465f81c613341a382eb05b2227c1b544cd8cbe) (ReplayFast.packedGroup 6 0x21cc21a82f70fca0b8a3cec16502ae20ea3b5c349078a1b9a1c1c34705d6215c1c144e78206022408d441784721502126c4e70ed5053e1a3884e80bb0034116824d0bea1bf442084170f661e742d2829500ba053a09ac135058d222645586d6906324644448535106122262b1882e910f099406583a68d07014c34140b7822a02da178c33305e122061ff843090f7055c02a40d18076058c07d82c701a21cfa43bc33302ca10ca439c2eb05dd21ae2018055008a0ccc17b485f879e10d242bc33107f60bac3ed806705dd0e9619880b102c603dc21a813b078a18b43f54367873a0e941b348558356073a427c2eb07052126198851c908f10b421a813502ca20ee02a862d09da146a3e8c1630869068e2a581a2818b1534062412184da0482264c249099113662aa84d883e7156c0f941278ab6049a282c26d0a0917de13685f685bf0bf416f45bf8a9a16fa092c54702491ef613687bc833b12140ce479d84da1e7210ac04f04291d962a387d08d23151c3484171865605c234bc26d0d2d1b6e2c987648827014418b41678826059a1f0c41307c10f7620983dc8673104c19c440f8826103a206c41308190f7e20983de886710cc36d443188621b6a217c42f0db510b621686da886b10d436d416182c21b6a0b2c1650db505560aa86da82af055c36d43fb87f61b6a1e4c3c90db50f1e1e386da878b0f1436d416382c61b6a215c42b0db50cbe19786da866f0cdc36d433386661b6a198c3310db510a621486da884f109c36d440388061b6a202c4050db50ffe1ff86da87fb0ff436d440188021b6a1e7c3cf0db50f561ea86da86530ca436d43d387a61b6a1e8c3d10db505760ae86da90730c6c443482d899618aa414c2eb08fd1bc614c86f08f4f0c5c0d687a70e852096175889e80df08b42aa800d0e9a19dc35186fd0c161c8403742678486099a192c1ab11890b3e18382cf0f5e0c92240c4d5090120860d588228f7f08c43df43cd84460f32272c1f909c9207604f89249037111c0054817888615022bcc3c10af108be175822e902b13043e5471384721c4a407c4eb0b15202625e891082d708dc0b547e98fc60b1a3d2c1b50f4a1fa41314801835e0152079c3ed01e5046608c81fe837307f40dc47fd90ea034c467442184d61bd2091c3f1024610823ddc0951111095e19a82568a57025437a448f8a5614c43dd446988d2123a196c46906591d56234882c8dbf1d5436f46f18de21b7a3b3c7670dbd1a3e34786de8fe3234436f40f981f21b7a055c0ab0dbd0f6e23483da8e3f1c7c36f43cb87961b7a1e6c3cd0dbd0e9e1d386de8fdf205c36f46158c2a1b7a3b7c76f0dbd1c6e38d86de8fc3206c36f47df91861b7a3edc8c70dbd1e463c886de8fab21ac36f462b8c561b7a3e5c8490dbd1e9642b86de8f331e6436f47a18f421b7a0d9c1b30dbd06de0db86de835f06bc36f41ab83561b7a0dac1b50dbd0bae17586de89db13b436f44f589ea1b7a278c4f10dbd139e27386de8897112c36f41b183621b7a0ddc469037513e623484f8837b11a40de448189021b7a23ec47d0dbd11fe23f86de88f711ec36f44eb89d61b7a23cc4790dbd113e234844e8893112436f444388861b7a176c46905d913fe23484fe8ed712e428b475187621e92395c3e70fb51c8e2aa890e8027156c009471182b616aa2a9c5530ea108f601781d2810b08f404246918ab61caa343c10300c1197e060814301d519460a3811c8c7b0ee43a444fd81421fba196c2390012032c196826489bb0a7431e44d984ee1c442b9449d8e46127438a8630870f156c0ed84d88243030c04d822b001a190432486fd0b6a224412c80ed01d604840fa87cb001e13f2117c34f019a0e1a0b6c3bb0b321ed20b5c55b04ee1df408081030d0d01c62ca88e1045d004e0f980130efa09dc2c0848d02da01c4002406f83e6004c14c87750d021df42c0806f02d61a42264c90901861942226c53b089a1daa0e1c1c30cbd083e2a2864b0e4213220cec4dd033a11d20e3c20f038d1f462ad88548f7f15542e347bd812a0e02363c1910d8e074a247c051066a239214dc48f053503ce0a480f28f6b12c42bc47af8c3e18ea350c6430dfe20822c1c3350a3515ae2b58540824f0a7413b81270b050de61c987d48537025c1c041f3853609d40f9858086ef0bf418084d2818b0de41bb80c50d411e6e11587fa8f2f14f4121879700151b46121880e8bef17dc37a445f85b2200216fc2df08bd19de3a687050e0114163cd86f482b706540ad448f8ba6190c1fbc09711990c3e08e830f0aed0ed61da8676873308ac11686d084af00e417940998a9a15541c7833d018608c412b886d0a0a180c306864304ea026413b41718986145a04cc399024e123c0b883f70cb2026441c4759845a1f5a3aac75509961d623d2c33f06b1096e1dc811a8243048412d479d81361a5c1c7879b818617da3c9c5f50c96185a25fc4bf0d91085610a8792893b0ef43cd41df893a077a3cdc4b70af10e6e2a983b107351e561de89128e2b154c38a4237846e07643be4793807201aa08cc1f70b01045e08c811706b11e2e0c7817f0b451d7e16a875e8f0708e43d541a384aa095c0d181a10f7d1c761c8871c8ef71db448f4773867a191a2dfc0c307220fb42df476b86ce019e169830280330b6417a82ef00ce00f400c88708ecf)) (q (ReplayFast.packedGroup 6 0x6c605888028353110c2314199846a23ca0bcc2350d1504de4188816826b0b641a388ef06d60eac0438676826306d4225882881b311242b54077833e071a016c55109ae00b2036c593026d0126020803f046205aa00bc6c5079606b403b806d002e06a40cb804903621e9c36082870dc608e442b80d90db21fb402786e506b6018c09840d98dca0a1c371854f03a21b5c1c7833d050a1b0c47889010b26128416386e10df61f8a03bc06d0dca005c3d380770db20fb414386e30a9e165414386e30d821b641c8828511c61b0a03bc0170e7a01b437280770daa005c36281b1079606a42ca82390fda013c0e886d7076e1fe435187210056149406c81318c661b8203bc27b002d01b603680170d8a0acc02483cb035a08e4428805502620b1a036c04f0d8a0acc036802b0a4901b600b823910a21e9c4158866802f1b141e581ad009206c400b82b3033201b403b82210936013c2068567035a0c0427c874480ef1b141e581ad00aa012400b82b3026a1b1402483cb002e066415981ad093501b6159829c802f1b143d381b100920f2c360807700da005c36b82d902f21f8c01c833505f105e60d488f50016005c36b82d9035a1494176825711b101b636786dd00da161c371406d835a01b4110806d03921b0c372850102f10726144873482f303cc36c852500661b1a0a8c335042901de36287a7036201241e58017035a065c03b86e30516065c0d6801700ee05440e486c90d9e064436e80170dae06a40d682c70f2e099409887a103a505460d6822111aa1f8a03bc6e10dca153c2c98077054e09f436484b10ae61a8c390883311ea149436c83ed044101de37086e50d9e1b0436a81510d86025418586a30d5e17fc380817910ae01da185c6e50dc2018c36e85930a9e1b5c2b984a11159054637286e10b26054403b86a30e4605fe14486c880ef1b8437285930e420364163406391be1b6a00bc6cf035206b40cb86c1002e1b8c03186e106161b9447083ad02fe0e3c36c807705121b240c8835a80ef1b8c36183c100ee0d6e24c86dc853b23d4292417f8136154c1ee86c305121b242fc84b10a9e026c09b81910e460a7435186a90d56063c0bf87210b6620cc1cb83bd070e18c4379861f05a20d6a1c3c43d070d0e5e431808b0cc20e5a1eec54f078223c403b833d0dba126436c43ad8dc2238437286e30d9e05e41bc430b80c6005c37186c10d9e026c0d682b30dc2126c16383e70282054442b86c307260edc2cc86a10cca1c2a031c0630333207c33e863280c71b9400b86e30d821b3c04d81ad00c60e4c1db859500da0b1c0a886a10d86199431e831f109d018e42b806d058d005e3678017035a066440f855f11ce018c0e9419985161b240c886dd09821f72036c4690fc5005e46d8355035a005c159855f0e8a0884146875509f20bfc18083dd0ea5005e367822d0dc21b0404d800d035206b437284db0ab6066414982210726237447a800b0a4a01b436c833d10de1ad432185c3075a0c2c39c80170f89066636081ad03310886110887b058d066636786e50dc207543f18055033223740bc86b10ed11ace2c386ce87971b1402481cc8443059416341c98d9e0a9c36a82b30dc61b8446e80d90d76184434e82a70daa0acc37287e300ae0a4c371869f045a063c0b5413985121b0a079c39101e504de3b0872281b30a4c15987690dc903561c788ea809306c4362822304321cfc10982210d92012406a81a903920a1c36781910dba036446c800a81b30ac424c88b310620b7448e87a305da0bcc265882f0a760ce41ff8265078e04dc1d440d58d8a06c4024873f04321b2414386cf032204e2024c0490dca1cfc10982190d92088c06a86dd01b2214411c825f83221b3a06cc2b10795035615888b307960992024c73f0446082402480d901aa1b7206cc6e30e121b8206ac2b111660992024c6e304461b8439f820901aa0364176890b0392097c359804892171b8c370870902731b744598138879704ec24d41d18052219a0d8c6c5036207441e548b38a7a1e8c43a47e9803e03f23d3c0650d891cc608281010e4d09860b180fc80cb1cc403280fb04c21cc401a81c90fd11e2e01d80fa80cb09840d6806484c322cc3c54065819e0984032451f87da147a398c7310f4d23fe1e086a091cb21d43c848e18dca164c37148dd8dc2165c372478b83961e9c01a87e88bbb0f3c37341618bba042a0aac16102aa015224ec6ff0f161272469c161066610ca468c44b035620a230ac8290c2a23360cb88cb817a071a463c3310869230e3ce843091770cc428b473184260c5a12ac163058d06660ab82c6817f08cc3988255017e06642d047cd84e20de20e3c00d0f99009601281c68fdb1f8c3f6890a915707f40de489786620be2209c74101a6104c099478b81221e2a1e8c3d10af51f762308519040a1f72407c3fd101d100e0ab8403086511a611284689123088c3f54313885e0c4c219488187aa15ea439c73f058d21ae08181050de51f9e17587e690af055c0b28054907f20c441f4269819e099413482410375213e28d851d092613fa383c5550e0d1e860318054836706cc1c4c0d30f420bac1c481b710d51ff606981630fb703ec3fe87ab806e1f8c3d541b386621f6c17588730f421f7c17b82d503660c0c02287e702aa220241dc3310f390b8e19882eb0f3a) (ReplayFast.packedGroup 6 0x112c3ff43ad8dae1b6436a83ad0d9d1bee36e86330d89138e14c860b0e4207cc1ad82370eca076c2d084e28de30f9c05e876e8dcb0aec2c6420f841e1742361c73907e90b6e19e82da815300c405480fc8d670f9c2c745918d461abc2ff80128afb0ccc035406d853201b20b3c40500a9045608a816687c304541f04253822a094a05cc115017102ee08a80ba87bf04541ef404b822a012a087c115021d044608a8110821b04540864113822a044a1e4c3c90d85011e02386c2815302a436140b381661b0a08fc11f0d8505660ac86c2814b029436142c18afa0b02207c57d081d13fe2be84fe89f715f427d44118afa10422c5c58b0dc9163e2c786e48b1b163437245898b221b92202c4050dc913c627886e48813102437244f389e61b9215bc2b70dc90ad615a86e4857f0afc3724407880e1b92205c40b0dc913d627a86e4855b0ab437242b385661b92277c4ef0dc913a627486e489d713ac37245698b121b9215dc2bb0dc9159e2b386e48acb1594372455d8ad21b9226bc48309ad050e1c7814282fb09ac0be424184821e92002c191000900b6251802c872f12141cb437b8a9a0dea1eec00d07b9147e2cb851e8a570e3c4804121871e0482136c26d0a550e0e1dc86b285c70e0c17144a78aba129a31ec3930c7901de1358076844b08942c140d9847e03622b0c90311d903862b080e0849309242f946cd83e21c92238c02906d9038625e84708107038443e808282fb00340be430f87860c3a1fec3fd0dc91b2e36b8889076e1c1a364c11b023a010443540138e42182c116800d00261c02359c0970292047224cc33102c612622dfc6b305b2119c2df87470a7a111c363c029049d1ace37084850f311ac601d88d70e7e054c38b46518632132216fc76b05b21e3418182df0a761772200c4010dc9078636786d312121bd20b5c231009219440b540698db2234417581e100761fbc4648069015a200445346a186920f141b445c98a9a08c42e4468d83c2093a345c1890505129e25389048d072194341417f82fe1b0a335c6810cd614ca341c811001519f63d1800a8b7f16fc367417f830a05fa336c4430f4505860b0829e8cc70fec21944f7866a13da2dfc18509890e0614186ce85430a0c3bc4147830a1b3a044c3bb0b2a0fb41c8826f01860e042df88a50126022415086630cda1bf42da81468ce709f436a466188c6093c1648087108906ce198883b05d606cc17b8435007a1f9c495449b86620934221857f09360c0a2b6c23f0ad9120629d855b0901104e21683290605077613a827703ba0414209465787f610b2307c097012a1b321eac3d5078e183a326c25f0db917ce13885f28c6f07640ed86f28c6706343674617844621221eac3d5050e1acc36e84450ead0f5618183d50c1f20fc2fcc6dd050e1aca2f9c01712110a3613a827703ae1cc20f7c28d03de1bd224ec6eb0939123e04d838f067a123c3eb45d5801a151c36545cf868e22121bec23906f916ee31682548a0f155430786a904ea09dc2bb81d7020a040428345b7876e10522d7c80f0dc9104e17d85f2851f0a3c361437d8f56104a0f3c1e707e20df2048c5f50d460242215c5f90d8505f635186af0dfa17fc0be43d385ba1fba0ffc42b0a3507de1e986c283df0254361415d82ba1b0a0f6c1f70a1607b40f781fe8b4b08ec494458785b21f22117c21911ad02b6468822f0015024604887150f2a22bc4058630805f02b401780fc8ae3157432b456b8f261a5a095c12b07f1157e2ca87cc8aaf16541bc452581360f041af870f0d2d141e2d7863680bb026c136805c8a0b193430b4423812a108a27cc39106cb0254282407380e60d1200fc365003e226a14dc26f05350b2e16682ca8703052438e85d50701135e37f8673087212ac45082310aaa170c2bb833b114507960f2868289a72304364437783ca0dda22fc45f0d91077e0f281de89a31ec436444cf8eee1b22023c0470d91084610886c88097079402544c983ca1342188c1e509a50a3e14786c884330864364422983ca08a2148c4cf0d91094e0f282908437086c364421d843a1b220cdc85d04ed051e41b819b0622094a0a1c09704a2141426485a5028e050c14a800f0b6d00160c18195000907de0fb81f903fd066611782eb11a21e24005418b8aae214a0bec17d031503ee07d807901f9062e11586f5031606642e744818dfa1c843408581032e1202262c4c50d910e1e1988386898f1b643a080d3045e00c43f8800a89370cc43ce849988d20e7421940ed81860e3c076446f85321612141c2830d910dee19e80c30f660e3c1bd4071853201c2234c3310fa110f614386ce87ff1e7428e843107fe18b213fc27f0d850a1614283e087d7065c48b413982721b221f4c2850d850f76061809b071e16ea1ecc44b00150f2e2a588bc875b08b43c0439784161a321c3c15508650d6e11882990ef90d5e1db85708623151c150829f033622d210fc21f0d910bd61ec84c684fb09f4364406985ee0c4417a80690fd10c2e2d0829e85b70e341ab42cb88720b2c28342a787d6224a14ec1f908dd0a2e2ad8277046e21aa144c20d0f0d0996124853f0d81095e124823592121b0210ac0170da507462ad86f0828b06bc3ec4125828a0a8409241c987761d2205ac2db016a0daa097c83b118d03161f480c4824b030409283f1025d)))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc04280dd0475021624b83eb080a1cfc20086dd010a037c163815d10ae10a436c8909050609ec25a86d50aaa14ac36b81cd034e00a447e873281bf021424b840508020fac39f86dd037e085436c80c30a9a037c08885550462097c06a86d704e60b1c42b842903d20d0c37084d70c0609640cb81cc84e709cc12943438ece13d40d7847c84bf1b7411fc3e904bd044636a827b04bd037e20086dd07d6125c04286d9037e08542a680c3080a0ff41f3828302721b3c04a856b045609b436b85f50bf61bbc37e86f70d5209640cb827d0daa155406f8055022210e40d087bf068607a4370888d09061c1c22e8195078616720f4c4ef0e59044611f84f50a6a11f206fc165066610d41d58891111a15da042c49701c6101420080df07d61cfc1fe86dd037e0a4c15687490ad21b542aa84b909a61b6410a89090186153411883e90222035436b8085044a00e40f486e10396135c0cb860304b907a60df82150462015c0f4819703560974014860511fa0da41d5850683d307a41ec847c89a70ab436a84b90dba12d42aa874900ae0a4c24b83eb037e134c10a810f0462180c30686ff032209d42bb86cf03b60fa41e1828c89a7100436c44b9892e12e4141890889730ab436a85550e9205942b4849708020fac0df86d9042a043c19982250c0610d444686ff075615da24bc3eb080a125c15980dd10e5125e202849710e6058c3604497880a10043a48165057e1b02209c3cf082512560ed828c88f31594278858c87470ccc3e8423f8b1a163c27a84f1080a0ff442b805506060ccc42f410f85260ab432787b28197058c15982c70746094c0f2855d047e1d6c0ef82670196043a226c21f09d606b209fc405027d0fae36286fb0d161b72100c70307ee1b64200842d040210ca1a7c55d069d0f761f4864d02710e7e275839e87af10040ae8877086610bc3a4832907921c3c2c743d3880a10ba1d2c6850aed0afe01d88990f150aee19883a5109109e615f880c848713ac26941df8aba090c15d81df04f1090e2ae86e4835b160c18a823c803f007c23440dd856601940ab8857035a1d0c131880704861cd420080dc874b06a4216415589ea05521d1c5bb04a6033c3ad439f866222ec0d4884685570aac2c7401d803a200a1c3c49509261f821b1c4010c290cde04d833686c31d242c7434f855a163a19bc12110c50c9602483828623158c31c426787fa1cd2074c02101d1077e0ef8262836f099c27e81b700890b0e0b18432856b15942c742af8566163211ec7490e2e08f2154c347016a11342b04285852a217445b86f884ab10042c74245844e0b1a11ec4eb0b1908ee15982c68443001c45488ab047907d61a7867c815b0f4c05641c381860dec1f283dd0ca6003c30482d104b2186c0fa85eb038505160a283168403215c15a823a83ff1bd40dcc185042906a61ea86e3035212841d5833103721b3c0ff81e305be0e741d083a309321b5c44486c10e0e123c36a86d90cc621dc2018857055218b428d820104f214f43d1824483ff0f5437181b90d9e06a425083ab03fe0f141bb849911121c1c33941ff8dba06e4367819103d506e601e81ff044206e211dc4290e82215a110c01b09720c6c25083d5066200f436b851b042e215c3a283e3073a198c1c383df0b1107fe198801b0586146a0dcc31b07aa0884141403d803606e439683310a36085c316885708060bb4490803c837306e400d831b07aa0cc428d821f03fe08861bb83e307d107fe00d81b90dae0c6c1ea84b9088616bc3f0849b06061c941e4403d878a0cc44958433007a0bda0dcc22103fe125424b83c500360c6c23e833110761cb421981b91256001c2258361112e00f61d2803c837306e4142422183fe125424b836283ff0c6c3a9401b83fe1b4c18d849306060f1436b83c907420e7414181a90756006c15786c0803712841ea86e304f61b542aa84930606144429586d9003613bc42b8662803712841ea86e30aaa14ac2bb86a30dfa08c4249831108a2006c14c86810d8a1e7c1f541ff87aa0a0c18d849306060e7c1d083110a2608e412a822109fe0cdc1eb41a98eaa144c0ff831b09261d5c0e682050e620c0c1d083c50792006c27581bd0012001c11d824f11ae02e200dc4930606144c1ea81cd040a074c27f832508f20a0c18881a910b6006c00547578eaa144c39881ff11ae08d201ac0350e911d5639681fe8ea70f141814749856e0ad402a472d86621cb200fc03b1006007c44b474587920c0a2d7c7170b5e0c0a110c2b3058e0884214874189de1622398c1ff0a2b06fc00b42558886105a0ffc6c503fe095413586cf05061d04157c163066210ca12ac6d304aa0abc1c3839d0e6207aa12ac16304aa087c28a84330e830e74398c1e30b4b062436e41ff89420f543988301073a0e841cf83c507921b0429f86c50dae09bc36982390e6a0a0c1ef83770b4a1504221833710fe20340dd862d040a07fc16343378fc60abc161833709fe146a39ac2b30b1d1cc618d83d506061cc41f186c107d214fa398c495092e099436786c50d8209bc36983638472105c1b1824e8e4b12841ef471d8db20e3c36043df8dc61b64360854f0a550a1628d8331050a1c2c1ef83e8850b0a1418085190e161e641888282850b146c385828506611c5e2b3870f8aca0c0a266c4cd08791c2e40a85f88897) (ReplayFast.packedGroup 6 0x151c2a7803d0dba164c2ec86a30e4210e438486a702f206040c9820d061501a610a86c50dae0314013854f007a1b7412f85930bb21ab433486a90b661abc2da84ad009a00fc074864d00d21b0206ac7650da900fe01385470d56179c35187210cf200f42c9854f0dba12b426d8439090620cc374850b0a120a9c0f340378fc20e1c414820509f5007636286c102b20072018c031006d00f6370803f0dae00f406a403f807e0cc408480e3004e03142a786dd096a15bc326825f07820f7c2bb82e308061a8c2a181890c5a1c84362821505761cb41f3827b09aa11bc36a41098d82035401f806788d206a430b403d807e0f54326802706621cb430b803d06ee124c463842d00ce055c44a8410803709ec111833110761cb430b83cd058e006c2768431027a0b02049c23105320d6c087876480e70bac39086fd05321a443ba84810de101862d486f30bbe0424030403f8b4a1b7401380c50b2a097c3a786af0bca1a8c390860b038e1b0407983bb0292193410a8547007e09ec36a829909ce15640248237023a024c0ec85a7087201cc3df403f804e1b74062859504be1d3c35686690d5216cc35785e50776071c3608393012e0e0c31e808b076a010401f83270c7606042d141d98a8e1b5411884e2838f071c37041cb809a131a0e3c6dd031205160e386c4821f123414540df82ba037a01bc03711c9037e0fb88c68163043c36c407b8ace101c2c7402781620a0c36781cb01be051403d86dd01621d2c1dd80270956105435785ff04da0852013c0170492025437086c50da607842fa85fd0dde175c2f186a90f7a19cc04a81490e760eec08d822b001a15542738707020a0c3c25084a5048618bc2d484390b721efc1a287cf032a016401340b38166002a0e5c7790d8202c411786c4834f13bc28c4169889213c423e41458dc602c434e40df816204e2062c73d0c9902c636e8189099a193406f807b0dba072c370825f01621b1406284ad042a005c37186c1077605b40a486a30d5e1aa435686fd0c1616d42d9866901d21b5c0a28323084a229413d83e70daa053c2aa86d90a9a030c1d783ef02d20a4c14a85890d2a135421d84a682d308c40d3825c81d305241dd80970726191c3ae83f711720d7c19d831f0db20f9c16482eb0ede03a417941458dae1b041c886d90572053c4688407104a0dac39982d307c102c603d84cd03961b8405880c58b321b8a058c25f03961b8432686c5099a037c13d82150dc61b5406286d701620512062c07b02da1ab433486a90b661a8c325860b046215541dd86dd0c9a037c1aa806902d2153419e8323077e15c406282950519072e36280df02ed051601d880311921cfc0a2417789d6088c0d6416980f60e34080c6b10db1037e36e807b0396193426680df03121b8447b83e90d82052424184ad08721b8c10a859902da0eec11886a30d5e1aac33c85e50bce06040c986e909ce0a2414285a109b204042e040df8dba062432688f7099a1b8c03d864d0d8a088c1f483bb03961b040a482150a961b7425a84390aaa15dc35186af0f7e179419d80df0dae05dc2b3856506060c14195831502d214720bbc64d0dba01ec21c81cb0d82133437186c5042a0fa406f86d7077612d42aa85770a961a8c3df833b0d5a19a40ec807b0d8a088c1f48149041213a40e98177006621942a040df8776052425a85550aee1abc2f284e70d5a19a435485b30d460e4c04b8751108a0e0c1da8729059a00fc104863701be135424882950e4d082611182250a361d2418f87ad0b11068e118885d034505a6238836d09aa05a404384a70d9107661f4807b07221b6405a88650a8205dc17f830107c20aa20bbc44f02ee23120e6c2b3039a075c2c687830b12014c2b3840c83af13bc0e6c2b3062e091413480548397035436e81c70dc2120c256807b047e019421c86d30a960644367843d0dc605b435186a90cf219d422e818105921f2436b82cb0f7e23da0e3c22311ad03a605e80e880bf16e432c802707f2017c20f41b18b46023c364410d869a101c3b7406b80aa0114035407b8bf201ea06ac6dd03121b12068c6d50db21b3c369805d0dad021636c86cf0da60cdc36b407b8dc60fac0df86dd010a08540e6858901a209cc0eb86d90186071c141827b096a1b542aa80d50dae06c437081cb02ae215c279807b08260c0a03dc567078a0d24350807b021a0ea20e5c58909aa0b1c189842f086608241d583c5063e15dc18186ab08f2179c241850c838f06fc00b82150d9e2424115809504da07642fa82530dfa08640e382c7032e050407380210395075e06880e3039a0fac0df8085002e163c29c85370ace159418181d706520e14201889d049d075e1f58085039a163c2b285670606157436a827301a206fc00b86cf121202540eb4273839a0fac36e815d058e08fc10c41d783620ca4446842d07561c1a0d8c223057503460e683eb037e1b7404282150d82058c1638219096a034436c81d704e609ec36a827503621b5a13ac5550a9a0cf41e085770d461efc21c84790b1e159c189830284e7094c0ecc55d0b1d075e0b18803023e10ba0e6c08510ee1d220d3c27504ee075c36681010bdd04462aa86030c0a183428382750786125206fc4b50462155404b83c10aee1a8c357860b0d0e179413a872903b2075c2e080dd83261682042c3eb080a)) (q (ReplayFast.packedGroup 6 0x20e0d686e080ff00d436286cf030a1b4c3718595006a1b14135803f0dae0edc0fa4035807e1b5c37183b703ee00d413d81eb07d2050436a81ab09420b242aa86c10aee0e4c04b86a90b66211201ac03f0dae1b8c367800d00fe06bc0bb86e1010608d418b8035058212c435186a90d56192c2d985e70b3206fc01f86d7076e07dc056803b0db20cf41c682db0f860b2404380f5017a0f9417282e908f60bcc30c84d5063e19fc0788508806b06bc18b8034810705dc37085990d9e00fc36b86d3010604e418e83790db202b4360408382ee1b842cc81af007e1b5c160849d06f21abc30186c10bfe0c5c37a8087104600ec0cb88cb01e901fe03f808304690746164814081071b8c01f86d7009a02b436c407f8dc6153c2ca86cf007e1b5c1db86d303ee1e6c3fc86a303a210aa03ec69f035e0c5c01f81f7043602b401d808301ea02ec03e807f026d020e12b8083056e04ec2c74109816604220d6c4eb035a05c4113823c835f13d40d742c1896216da123c247026d0aee15c81ea8357208c33381ab04ce002a15cc1f7006d0aa60fb847f08960aa2102c875110d06be0d78204855307dc23f848b08f50a9e12881b8829b053418141f580de19ca002c81b0009070e0fa8004815b02b40024027804e070a150c75f00090a7e2ee8004836706cc00240e181c2001214ac68300090a463308004851716fc00242858936001213ac0270ce109ce2e7800482eb05d40024269910a0012133c66d0009097e4458004826f04dc0024135826a001212bc8310009094e3b58004849b0e240024245849a0012121c871000908fe24f8004844b2024002421b8f46001210cc78d0009083e3a38004841b20e40024209905a0012102c71f000907de221800483e71b7c00241f18fbe00120f6c36f000907ae3e5800483c7078c00241e78c5600120eec91d0009076625f800482e305c400241d3908600120e3c45f0009006600c8004834b1dec00241998eda00120cac72f0009064e47780048323009c48b418d922200120c4c82f0009060e47d80048303241c00241798ee200120b7c2e1000905ae2bf800482b7009c4254157804e11020a7c6e70009053625e80048283118c002413d85ba0012098c02705a104be2618004824b0a4400241238996001208cc4610009043e23280048213119c00240f1804e121a074c0270911039e223800481bf111400240dd898a0012062c4c1000902ce16a8004815f0b6400240ab8ace099a051c5870009018e0578004806b08640e98035058d00fe3cc8004807b0b7c002402788a2001601e800505061b3c36e818d002d001601f86d70da600f434e8004803f0e441f687bd0186083a002c0b30d9e0f7437186dd003e009c31f86a30e42182c11585950baa153c05180630daa0a640f9835b0eca09dc270800481471b4c01e80b30d9e23e436e802707ba007c2ca863f0d461abc39085ff031a09b436086c500c61b5440c81990db101a603986d880c304c4055403f80d20d54030801f807e007c36b403f814600fc01e80c5002e0a0c11a40c581461b0401f803d037e0a0c29f40a3807a23e401e82830d9e01a410a86c507ba018c36a80a300ce1b82051c027053208ac00686dd0b2612ac36d84d90d46182c390835b03e6062c002403f807a04e401e827d0dba1b5401f80b30c6500fe36e803f078202cc367809f0e021c1c2fa84a50966182c0518214816700f414140a3845a009c2ad803d053219ac1ad81f102de0772034c03d0541007e01e8283003e1b3a031c03d04f9007e36e818d003d00160818004803f1b1400f80b3007600f401386dd02c6200c47c80a300d2133c0cb80628167007c01e80270dba1b0410a801705061b3c48488f90956164c13e86d50dda0a642c840a5814a02ca00fc6c50dc203140b1801e818b1b8401e821b042a005c36082830d9e2424115833101be185c15d8095035207ac09788c707f6050436c82ed01860bdc01080e681171b441c582930e5501c60ea87ec80c3009c01e803f0b2a153c03886dd0dae085400b86c1076e151c1c9806109560d5c35186ad0e4219a409183810dae1b0425583570d5a19a44308393076e1aa42d9808b0d56179c35186fd1112095c06281ed0e21018601e838100e21b0410a86d7007e222412480dd007e1b5c1db86dd00e21b041c98215045606540138595007a01bc2a787fb1112151c4348845094a12cc3208649024a060c22985e900c103761db86dd0726065401385470b2a153c0c1845b08aa0d5c3e086a30d5e1aa430185d30cca1ad40bc81250b6603c40ad85a1029a16ac14f8118818b116422b886880e31b1401e822e80d306ac267403f91f200f636e818900d20d5406280270a9e00f436e825f0b26176435187210c161bf436282150a8e00fc038864d005e09ec36086d5053208c413b84df046e043c08186d9018619140d280dd0bd901c6013854f007a1b742c985d90d5219d425684db0872120c384885908ba064c10682ce807f085403480c5004e153c01e86dd0b261764256803f0c9a09ec36a876300e20f9c0a786d880d31b740c4825f018a1b5c36e86c5042a01a40c886cf01d200bc360810911ed043e2a787f50b020f9c26a868e8213025c1e080270a9e00f436e85930bb21abc2f286a30c160a640c9816a805f058c01d802f01f6215400540e9804e) (ReplayFast.packedGroup 6 0x5c0c2869d000500c608980368007000c36782a7001d000e001803503ee086c0184037819e04fa018c00f10ea00fc018879102c603f407d8051009e087419980bb008e01aa01ac0030dc607dc10d803f0dae003c10288e50566057c0e540038dc61b3c007801700de061429b8037001e020401a86e10daa000c055871703b2079a001c6cf001e005c0df8265007e222438086ef0d5217f438185f50e42155411686c1001a1b5c4588593094612bc03e87150c620bec36c861f067a1ce42e381310006055a037c6e30d9e003c00b8185006e1b3c0078017037e099401f88890d821b5c0fb80810dc2086c43a8541067604e41e0827d0daa1d64037838f0566095436c406f8d9e003c00b81bf04ca00fc44487010dde1aa445884a103d500de36786c1001e005c01f86d70f9a157c2cc8082806b003c0fb856d01b207640f38302805f07fc13e40278a9e08e43c8815f009e1c4c0db8027078215d435187210482002a013c03f0dad004e19387af0261003e0078287004e00d4007801302aa06240f540278d9e009c01a800f0026048c12b86d3007e1b5c3608235035614cc07085f506061bf41fe81770162163a013c69f001f00dc007802707d200fc03a802e806f009c01a80130091009e01a803f0dae1b4c00986e30d8200dc039806f004e01d61f1831b03cd01ce1f384010db214141fb4027802600d4013816510ae1d2427a8588804f004c01a802708620ca438b406f806a004c00780d50d8a1b4c360826f0dc600fc36b81f70ace0ff442d858f05260ab415b86d501b6026408686d8806f0fa4007c6e3006e00d40078013007e07dc024802f07c602cc034c31b021d01262b383fd11a60d82013c013006a162c2c78027086100de01a800f0d9e01fc0bf86c4805f004c01a83a30fa21d2419484790605009e2788749065e0c0a007c2350d821b3c00986d3006a07dc007836307ae180c375826c801f1b3c01f8889046a1b04369822b001a1b5c0fb86d9010a0cf41c780c302420ef43d4802705ca0ba423f8625032e1874300800f0261006e13586c4802700d4009828700361a7434f86cf0b7a058c09b401b8d9e1b0401a801307aa00fc00d83ab0576021200dc03500260f5412b86d3007e1b5c0fb82810af61b5401b8299083a1b62009c6d3002600bc13d86d5053208c4141801b0d8a1b8c2a7803f0dae151c01a82850dc20aec2c984b10e461b641f484d90d461aa419e81030c161c842e482370316061c13a402f8da600bc36a82990462006c36286c104de00fc36b8069035e140402482bb0db20fcc43640698da600bc36a82990462006c36286c104de1b8c01f86d7006a0e5402486e101520cc436c886d0f660f9c30188c30c860fdc1e440498da600bc36a82990462006c36286c104de1b8c2a78547007e1b5c280859305761b643d9837b0c06181417486ff0d6e1894426818b0c5d00be13d80128037004c01a801b005e1b0200dc6d3002609ec36a829903ee050414183e9007e1b5c37183c10a9e07ac25085770d46182c02486af0bca00d400d86e10b260b242a380970a5620d408e86d901ca01ca009c6e30a9e00fc36b86d30d9e08ac03486c504d605cc36a82990386164c0c280910ff601bc37e860b00260ec403a41c38d8a00d43708185010106be370803503ee0cc4122816b060501d61de87750dde01d440941738d9e1b140b4c18504f901a603486e302d2164c2a786e3006a05cc0b1813700fd05ce36986cf007e1b5c3608173096215cc382869682e707640f540698dc605a42c986d30d9e08ac2a78547007e1b5c0b9822f0d8208d43fd827d0daa20f402e80690be905ce18082fd02d21404367803f0dae1b8c36980350962132445881dd0d5e17fc34b86c102c601fc01d80f104c105a636786e1044600d4369803f0dae0cc442480670352078c36088c30cae0f9c2b586d882ab095c1e383fd085e05542c540e189e205a40b980e08247095c091888083571a7c34e825703ee06bc0f9885703560adc3a4873f0436012c01c857c8357095c2c7847907fa0c0a09bc03f03ee086c01d880301e303ec05d40d583d607dc0a08319073e0a0c0ea84c90e9211e2054c1f1000e06ca040c331043e037428e407f82ba00ec07d80a91042002a03ec1f70e3500d601a82870d9e01fc01a82570da600fc0fb820901aa04dc03e86c504d60eb43f0817709e20c0a03ec0d5026e00fc03f803503d6062404083ad00fa08d2040c1f70436043407888d10102002a0bbc2eb069a0aa206ac6d30d9e08ac01a8257007e1b5c09b80d50d8a09ac0f581890f021b640c881f1069a112a06ac03f0dae04dc1dc807f006a0354042807d0d8104de34f803480ff00d4143807e81e30d3409b407f80fe1b4c367822b007e00d438586e10b2e1b5c07886d502ee0aec36c41778ab60a642a3833d10321aec35a86b90c22170c31a835b046e080c0ed82e90c52055a078c281006903560fb821b11a2070c123800a80ff1a7401ac6e3006a01fc141803f0dae0edc0fb8267035a2194370859901aa1b641c687b50d5216cc14840d583ee1f840f584f10ca2050203fc035007e1b5c37183510db200fc36b83b70b2a1b4c3fc86a30e4207dc3f0827b09aa035201ac0350d8a1b3c0c286e3006a01fc36286d30d9e09ac01f86d7076e113437085990272027c056c6770ce5))) (q (q (ReplayFast.packedGroup 6 0x31c2e581870b41000600e80110d9e008436280010da6011c069815f026614f410d88748003000c03186d7013e0eec1b880e3033e10840be85f50c7e1bf403b87f7017a04a414980010b3201ec02786e10057078c27b80368003027c2bc8575076616c42a8830d0c62187c2e680010261008635880118dc600ac008801d077600fc01086c10dae1b1436c8149012e0fdc32485e505361b4c11c828301e60e0c08d8041008603fc0ef86d50aaa05ec43584a90a550086001803f005600441ed801d0db21b0436280210da608e407982b304c6000c12f81bb00a2014c02b402180060e440a480af077609bc0cf80c3011201642cc86e104f61b5411882590c0e175c33480ef00420be418f832b066a107c38b87490d65016600180c3033e09bc13d86d50fa608c43c7403f800600ac00883db003a06fc13d802f0d821b5c36c82150daa0fdc19e82310aaa19042e3852b086e128408c402f84be083c29e86c680571b8c008801d005600fc36086cf0dae1b64307853f0cde0eb432485ff005d00fe36086cf0d8a1b640a4853f072203cc1b286d3056600fc2cc86e1030a02bc10c821f01ba05e428e851909ee14d419584ef00aa163c2048302807f02541dd84230cee174c36a89150f7500ae00e8011037e1b0436782150db200a60a484f8802300443714013867e0e0c1af80410086017c30e813080230074008802b005200fc360800304720a0c12882150dae004c159827910fe1b4443380b9000e06ec028805783fa045416340138006025c1c983bb0b2a0e5c31f88ff0d5e1aa433285e50b6607241c1835f0612010402d8012807f08e40384029815e0d1c0c98273016a029c002841707420f84014831b03a500ae008801d005600fc36086d30d8a09bc02e85990b2a1b84141827b0daa0164001823105261d243cf805702210176001801d0dae025c1c9819f04de152c0a4837100ba23fc2a986030cf6174c33288e90d3621e4075865f114a04ac32d86590cba189c2d180bf0b8a0b9c21f81f908ed0176001801d012e0e4c13781490776153c47f857511e2154c35286030ba61abc298834107e2152434d85e50f3e058412d403f805600441b8801d04f6075436086d30dae1b5401f85990b2a1b843a4805980f608fc1508302807f155404b839302920eec38688350d4a154c47f86a30d5e199435a860b0bca0a0c31e83830e520c1c02080930c4604c2015c011068e09cc012c0b5014e001410740118022009401586cf04ca1b0436b83790aae1664159807b0dc2078c27b803708161cd401f8716805714540084025802209443678215030a007400880250d9e09940e386e10b3204d4339402584e6064c0578025016e05bc01988f500560c6c17c82230671009636880d705620acc1b3840e8023000c00e83bb046a009436786bf0d821b4c36b81491106078411583930a4a0b5c3e7852906820cfc2fe86ef0bee180c00885e30d5203041c1830f023604c402c861b0c3e176c0d1810a804b007402e802500d6019e2de86ce804b000c139834700ce227c1728087046a0eec2cc86cf001a04d434c86c10da61b14301867b0be208ac0cf828b0f3e01dc0ce802501820a92035c00304e6021c1a382350d9e1b0436986e10d8a0784115819f01ba0a2c2fa83cb086e05e2033c273010e08d4367863f0d5e17fc37a86d280bb09cc0c980af003a060405b80790e320d9c10683e0803b0fa400e805d0dc61b3c0338139030a0f5c0ae86c5002e200c15f811f07a5019e001815d0272019c1cb86e108d2126419882c30fd618b409d806a80cf000c362821500ce1b84036842a80d7047c07b405d87d2007437186c10d9e04e40c286cf042a005c02e86e10962002c36b86970dde1aa4458827f07ae034202ec0170d8a057401e83310c2e06a40f1843107f609fc0684027800609c438086ef0d5217f4381822d001a153c2c985e101220ec41de860b0e42049c41988af0c6218bc30f865902b61b0a00ec3e9004e1b8c3678139054e061400e404f8db2102c155401d8da600740ac86c50076051437082c10d461abc37e85ff009e0174030c1010d8901761c684b10b320cf4125404f809e1bd200ec0e30dae061400e404f810e03d446681ce808f034c3ed402787d2009a01bc62d034e0152013c027000609fc01b8355046a04e437186c10d9e1b5436983b701360e4c006839906f21554365883d00ba155c44182d70caa166425484b70bea14b419f86030cf6167c17d862f0c16210433f86890c4a041c17384e508da11dc0e280e8807f14d40b5403780161b5a01ac1250211009e367817f002d003e06f83028017097c05282428007000c143800304ce00d4371800f007e1b5c1f48283006e1b54005855505660e7c10283a70dc21b0436884b10a561b62005c00f00060fa401a86e30016093436c82850a8a1b842c9802680171b8c2a78003001e0a0c1f4803f0dae1b040058501096214ac36c82b90faa0692005c00304ce003c1f48035002e06fc01f86d703ee1b84198816b048a06cc030830307be002c42d83a109420ffa01bc27b000500d6371800304ce003c01f86d705060fa401a82b3035a08141d386e10d821b442cc84b107261dcc36c40358006003c1f48267007e1b5c31f804d0d461aa436c81910e4216cc07c82eb036a1b0400588270a46022a001c6cf001e) (ReplayFast.packedGroup 6 0x1b3c36986d70daa07bc14c85f50bfa182c2f18324800b000400286cf0f0a005a002c003000a002c00080110dc21b6436086cf0da61b140cf8485030a147c14785d10f7900460078000800b02bc0028000801702bc00080050dc2003c0018597037e1b6436086cf042a007c005400f844a223c0c9400584ae031417a810f0622003a000c6e30006000400e801102c60064051801b050609ec01586d705da0f0400a86e109621b5436c8555067a15dc35485b30042009436982390e260acc055823b10fe0cb40f281fd000a0d4c02280550a820bc40598716804b000c00c801100360a0c051802b05da005437086d7003a0f0436c833d096209ec36a85550aee1aa42d98025059204f41ae8865010e093a012c0030032000400d801104f6028c01586d50db20a0c17680150dc212c400e86d7078215542bb86a9067a172421b8025004e1f4403483e2804f000c00080190022006c14180a300560bb400a86e107b6058c36b801d07821b6419e84b104f61b542aa85770d5216cc01086c50416121435585e70d46192c18f8329066614341f1874908d610bc16383e7045207f40fd837f017a03dc46780a10529009600180110032006c051802b05da005414182fd06021324087402190061fcc3e3401b802200640518283004e008200cc0110002007401286cf005a00c43698019003600ba018c16300ca0acc06580ab047609f4108821d09a22364018402f80060044012802d0dae00ac36c833d00420074367800d0da6006411585330d8a20742fa86ef090a067c37e86790d5201dc1ba847508e6149c3fd85030e6d00b603180108033000c000816300320072015c00102c60074200842f062601241f1402580060004008801d0a86153c36780630dae0f0404f802109b6164c3fc86a30d5e1aa433c87210bfe16cc419802500560bb436c833d06ba201416483730f8e1b1424281c108e900ae1b887fd117e0182012c09f078207fc056402180060004370801500420bb200cc03b1006088407840158002007423483310fca0b0c1ce83e28023007400a80110dae1b0400c827b0daa155401286d90a5612c41414025804a0004011c40110ee1d2412a853502ea1c5a00cc003003a004400a8001004a1b5c36080970dc200841ed82ed0db21c7400c83f7067a1b1432086490dfa16d4016859b0d7a00ac369826f004500ae15980ab10fe078c01540238006067c06180ed04b2008c119402d8f7223da015c0031092066410b81ba8033000430b81a90031009600880250506009e0018397042a09ec03686d4804b000c00a86d700020074370833100420f7c25088490a2e085c42b84ff05fe0c041f188c680430cc4201862d0a3a06a432b81e280230054000801d00221b0436786d70c1e0f0401086e10be61b5c36780250db20e3c19e848f0eb212c4339402588020d3c43b86d50e921c1c12a84b1006a1c5a010c01d0d9e0054360860f0dae00040088081066209240ff82010bf900660008331010200740f486170306215c097804b086205440b3401180060054000801d0a86153c01080190b261b0436786d70c1e1fe435186af0cf21c842ff86a710660044136812d090a09c401387fb011a14bc309829d054500662a780150002007436086e10d9e1b5c3078081066209240ff85fd0dde1c0c35483f70e6e1b6425084030031008600a801d07821b5a00cc62d109100560178003002a0bb401081bf00310086001801505da007401280210d8a00041e78253015e06541778039084e1d242c4830309260632012c003000200f400a82ed003a153c0168021075615d436286af0bfe097c0ca8033120609a404380108043053c0f6853b0696086c05b4015800200f41a38273005600940168273010e064c1d58015037e1b3c1328020805b164c37040218cee008200ac193075609cc00a86e080570d1c14f8253080221dc18187490569005604385930ff21abc2ff80118d82005c0f040018dc6000c0008011003a1b6400a80a304f61b5c36a804d0aaa00ac03281cd0dc2166425d88668057000c008801d00020f6c36c801504f61b5405186d7009a14841dd86d3005a1664370802b0a7a039c346402b84f61b542aa80a30dae0cf401b84a1005500de0d284f7014200dc0a980c8805b000c1188555067a0eec3bf870d0d26027404786a30d521ab421f85ad0b46182c2d986690c420b6c0988307084a052c08b819a805707441d2401580061b3c00a81bf00c61b5c103809f009a19242ff84210da600ac2cc86e103ae0abc0b887168057081c2d986a907761d34010c1690da900563628063045e1b5c10385b311ae1aa4111816d0dc100063718011000200541be86d2802b0044000827b0daa155435886c5003a0a0c1dd837101c6008400a85990dc200ac30186ff0aee12840d280a1019a00fa00ac00301c60dc403186d705061ac4362827b0daa0084118855507761c3435186af0d521aac35686fd0c1605ec2f285b30bce00ac37084850962082c3db8289005a0c84146829710ba143c19f81050736106420d83a506b200540d8402b800609ec36a82310d621b140cf804100561d2416282bc8083000c2a580bd019a09740d2829300f6078a01fc02b058a03da015c37100f6013c0154021800608c40cf8555077616543fc82990d461bf4305872102f6191426e82770206)) (q (ReplayFast.packedGroup 3 0x3f2006c063000b000414380010d3a1b3c15380030d9e000400282810daa08b434f869d001a003c36b83d50dc21b0430782350da6051c0f081430bea1b6437e860b0e421a1c01186811082136c2ad82990342161413b810507ea196c0c785a2801f0004091825704a605341e8400580020a1c000869d0d3e003c36086cf0dae0ee400282a70109001600080050d3e003c34e86cf06e20a9c36b83b90d820e4c36781490c1e08d436981e1028e0b5c11585f70bfa19943eb87cf0182178c3818012801f000434f869d0d821b3c00786d9005206e2002c00500171b3c00b87850001001611a800500021a74140869f0d82) (ReplayFast.packedGroup 1 0x20a1c00580010d3a019c001800d0002001401d869f11ae073c39f8213037a054c00480070176)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2400987 : (runProg 6 (evenMask 217) (s2400987,get4 s2400987 0) p2400987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h18 h32 h58 h60 h92 h94 h96 h100 h108 h116 h122 h123 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R u18 Z864 18)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R (R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2400987 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u71 Z1171 71),Z2414,Z3572⟩,⟨(R u65 Z427 65),(R u96 (R u94 Z1530 94) 96),(R Z2646 u123 123),Z3801⟩,⟨Z602,(R u101 Z1901 101),Z2859,Z602⟩,⟨(R u18 Z871 18),Z2214,Z3233,(R u18 Z871 18)⟩⟩,⟨⟨Z141,(R u96 Z1225 96),Z2458,Z3641⟩,⟨Z469,Z1572,Z2753,Z3868⟩,⟨(R u7 Z713 7),Z2025,(R u57 Z2920 57),(R u7 Z713 7)⟩,⟨Z932,(R u101 Z2310 101),Z3319,Z932⟩⟩,⟨⟨Z264,(R u121 Z1276 121),(R Z2511 u33 33),Z3707⟩,⟨Z499,Z1605,Z2790,(R (R Z3957 u60 60) u124 124)⟩,⟨Z758,(R u57 Z2074 57),(R (R (R u121 Z2945 121) u122 122) u123 123),Z758⟩,⟨(R u18 Z972 18),Z2348,Z3384,(R u18 Z972 18)⟩⟩,⟨⟨(R u7 Z343 7),Z1384,(R (R (R Z2589 u82 82) u116 116) u122 122),Z3757⟩,⟨(R Z545 u67 67),Z1758,Z2817,(R (R Z4162 u60 60) u124 124)⟩,⟨Z802,Z2148,(R u121 Z3136 121),Z802⟩,⟨(R Z1074 u69 69),Z2379,Z3449,(R Z1074 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,Z2424,Z3579⟩,⟨Z441,(R u96 (R u94 Z1540 94) 96),(R (R Z2673 u36 36) u60 60),Z3824⟩,⟨(R Z623 u5 5),(R u37 Z1907 37),Z2880,(R Z623 u5 5)⟩,⟨(R u18 Z877 18),(R (R Z2221 u108 108) u123 123),Z3257,(R u18 Z877 18)⟩⟩,⟨⟨Z178,Z1231,Z2465,Z3649⟩,⟨Z477,(R u96 Z1581 96),Z2762,Z3876⟩,⟨(R u7 Z722 7),(R u100 Z2048 100),(R u57 Z2924 57),(R u7 Z722 7)⟩,⟨Z945,Z2325,Z3324,Z945⟩⟩,⟨⟨Z288,Z1288,(R u121 Z2525 121),Z3715⟩,⟨Z520,Z1712,Z2795,(R (R Z4014 u60 60) u124 124)⟩,⟨Z771,(R u121 Z2096 121),(R u57 Z3013 57),Z771⟩,⟨Z1002,Z2359,Z3401,Z1002⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1392 u92 92) u123 123),Z2594,Z3762⟩,⟨Z568,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2834,Z568⟩,⟨Z811,(R (R Z2166 u108 108) u122 122),(R u121 Z3144 121),Z811⟩,⟨(R u94 Z1111 94),Z2383,Z3469,(R u94 Z1111 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1210 96),(R Z2434 u103 103),Z3596⟩,⟨Z450,(R u94 Z1551 94),Z2722,Z3830⟩,⟨(R Z649 u69 69),(R u101 Z1932 101),Z2888,(R Z649 u69 69)⟩,⟨(R u18 Z882 18),Z2230,(R (R Z3262 u123 123) u128 128),(R u18 Z882 18)⟩⟩,⟨⟨(R u100 Z182 100),(R u57 Z1248 57),(R Z2485 u128 128),Z3665⟩,⟨Z482,(R u96 Z1585 96),Z2768,Z3880⟩,⟨(R u71 Z736 71),(R u100 Z2054 100),(R u57 Z2928 57),(R u71 Z736 71)⟩,⟨Z952,Z2335,Z3333,Z952⟩⟩,⟨⟨(R u71 Z321 71),Z1341,Z2541,Z3722⟩,⟨Z526,(R (R Z1735 u33 33) u36 36),Z2803,Z4034⟩,⟨(R u96 Z787 96),(R u121 Z2109 121),(R u57 Z3110 57),(R u96 Z787 96)⟩,⟨(R (R Z1021 u92 92) u116 116),Z2367,Z3432,(R (R Z1021 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z1408,Z2617,Z3774⟩,⟨Z572,(R (R u100 Z1866 100) u108 108),Z2843,Z572⟩,⟨(R u1 Z830 1),Z2170,(R Z3179 u58 58),(R u1 Z830 1)⟩,⟨(R u7 Z1141 7),Z2392,Z3509,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 Z1219 96),Z2440,Z3620⟩,⟨Z455,Z1566,(R u101 Z2736 101),Z3841⟩,⟨Z656,(R u101 Z1937 101),(R (R Z2907 u116 116) u128 128),Z656⟩,⟨Z919,(R u37 Z2291 37),Z3278,Z919⟩⟩,⟨⟨(R u100 Z186 100),(R u121 Z1265 121),(R u57 Z2490 57),Z3689⟩,⟨Z488,Z1590,Z2780,Z3885⟩,⟨(R u71 Z748 71),(R Z2061 u103 103),(R u121 Z2941 121),(R u71 Z748 71)⟩,⟨(R Z964 u67 67),Z2342,Z3352,(R Z964 u67 67)⟩⟩,⟨⟨(R u7 Z335 7),Z1365,(R u18 Z2557 18),Z3752⟩,⟨Z538,(R u100 Z1752 100),Z2808,(R (R Z4144 u60 60) u124 124)⟩,⟨(R u96 Z796 96),(R Z2140 u58 58),(R u57 Z3117 57),(R u96 Z796 96)⟩,⟨Z1028,Z2372,Z3439,Z1028⟩⟩,⟨⟨(R u65 Z415 65),Z1499,Z2633,Z3784⟩,⟨(R (R Z596 u92 92) u108 108),(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z2855 u103 103),(R (R Z596 u92 92) u108 108)⟩,⟨(R Z859 u82 82),Z2193,(R (R Z3184 u30 30) u58 58),(R Z859 u82 82)⟩,⟨(R u7 Z1149 7),(R Z2408 u39 39),Z3566,(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1172 71),Z2415,Z3574⟩,⟨(R u65 Z428 65),(R u96 (R u94 Z1537 94) 96),Z2648,Z3806⟩,⟨Z605,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2861,Z605⟩,⟨(R u18 Z873 18),(R (R Z2217 u108 108) u123 123),Z3234,(R u18 Z873 18)⟩⟩,⟨⟨Z155,(R u96 Z1226 96),Z2459,Z3642⟩,⟨Z470,(R Z1574 u32 32),Z2755,Z3873⟩,⟨(R u7 Z714 7),Z2031,(R u57 Z2921 57),(R u7 Z714 7)⟩,⟨Z935,(R u101 Z2311 101),Z3321,Z935⟩⟩,⟨⟨Z267,(R u121 Z1277 121),(R u121 Z2516 121),Z3708⟩,⟨Z503,(R u96 (R u94 Z1634 94) 96),Z2791,(R (R Z3977 u60 60) u124 124)⟩,⟨Z759,(R u57 Z2080 57),(R u57 Z3010 57),Z759⟩,⟨(R u18 Z973 18),Z2349,Z3385,(R u18 Z973 18)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1389 u92 92) u123 123),(R (R (R Z2591 u82 82) u116 116) u122 122),Z3758⟩,⟨Z546,(R Z1763 u97 97),(R Z2829 u39 39),(R (R Z4165 u60 60) u124 124)⟩,⟨(R u96 Z803 96),Z2150,(R u121 Z3137 121),(R u96 Z803 96)⟩,⟨(R Z1075 u69 69),Z2380,Z3456,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1195,Z2427,Z3589⟩,⟨Z444,(R u96 (R u94 Z1541 94) 96),(R u37 Z2710 37),Z3826⟩,⟨(R Z625 u5 5),(R u37 Z1910 37),Z2881,(R Z625 u5 5)⟩,⟨(R u18 Z878 18),(R Z2222 u123 123),(R (R Z3258 u123 123) u128 128),(R u18 Z878 18)⟩⟩,⟨⟨Z179,(R u57 Z1239 57),Z2476,Z3651⟩,⟨Z479,(R u96 Z1582 96),Z2764,Z3877⟩,⟨(R u7 Z723 7),(R u100 Z2049 100),(R u57 Z2925 57),(R u7 Z723 7)⟩,⟨Z947,Z2329,Z3325,Z947⟩⟩,⟨⟨(R Z298 u69 69),(R u18 Z1302 18),(R u121 Z2529 121),Z3716⟩,⟨Z522,Z1729,Z2796,Z4017⟩,⟨Z773,(R u121 Z2100 121),(R u57 Z3014 57),Z773⟩,⟨(R (R Z1017 u82 82) u92 92),Z2361,Z3424,(R (R Z1017 u82 82) u92 92)⟩⟩,⟨⟨Z386,Z1396,Z2606,Z3763⟩,⟨Z569,(R u100 Z1799 100),Z2837,Z569⟩,⟨(R u18 (R u1 Z814 1) 18),(R (R Z2167 u108 108) u122 122),(R u121 Z3149 121),(R u18 (R u1 Z814 1) 18)⟩,⟨(R Z1125 u82 82),Z2385,Z3498,(R Z1125 u82 82)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R u96 Z1213 96),Z2435,Z3609⟩,⟨Z451,Z1553,(R u101 Z2729 101),Z3833⟩,⟨(R Z650 u69 69),(R u101 Z1933 101),Z2889,(R Z650 u69 69)⟩,⟨(R u18 Z883 18),Z2236,Z3266,(R u18 Z883 18)⟩⟩,⟨⟨(R u100 Z183 100),(R u57 Z1250 57),(R (R Z2486 u108 108) u128 128),Z3666⟩,⟨Z484,(R u96 Z1586 96),Z2770,Z3881⟩,⟨(R u71 Z739 71),(R u100 Z2055 100),(R (R u57 Z2929 57) u58 58),(R u71 Z739 71)⟩,⟨Z956,Z2339,Z3337,Z956⟩⟩,⟨⟨(R u71 Z330 71),Z1362,(R u18 Z2548 18),Z3724⟩,⟨Z529,(R u100 Z1749 100),Z2804,(R (R Z4047 u60 60) u124 124)⟩,⟨(R u96 Z790 96),(R Z2112 u97 97),(R u57 Z3111 57),(R u96 Z790 96)⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z2368,Z3433,(R (R (R Z1022 u82 82) u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z396 1),Z1447,Z2618,Z3776⟩,⟨Z577,(R (R u100 Z1867 100) u116 116),Z2847,Z577⟩,⟨(R u65 Z849 65),Z2175,(R (R Z3180 u30 30) u58 58),(R u65 Z849 65)⟩,⟨(R u7 Z1145 7),Z2394,Z3524,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1221,Z2444,Z3632⟩,⟨Z456,Z1568,(R u101 Z2740 101),Z3854⟩,⟨(R Z675 u30 30),(R u101 Z1939 101),(R (R Z2910 u116 116) u128 128),(R Z675 u30 30)⟩,⟨Z922,Z2299,(R (R Z3289 u32 32) u60 60),Z922⟩⟩,⟨⟨(R u100 Z187 100),(R u121 Z1270 121),(R u57 Z2493 57),Z3691⟩,⟨Z491,Z1592,Z2783,Z3886⟩,⟨(R u71 Z749 71),Z2064,(R u121 Z2942 121),(R u71 Z749 71)⟩,⟨(R Z966 u67 67),Z2345,Z3359,(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z338 7),Z1366,(R u18 Z2560 18),Z3753⟩,⟨(R Z540 u67 67),(R u100 Z1753 100),Z2811,(R (R Z4150 u60 60) u124 124)⟩,⟨(R u96 Z798 96),(R Z2141 u58 58),(R u57 Z3118 57),(R u96 Z798 96)⟩,⟨Z1032,Z2373,Z3441,Z1032⟩⟩,⟨⟨(R u65 Z418 65),(R u96 (R u94 Z1527 94) 96),(R (R Z2641 u116 116) u123 123),Z3786⟩,⟨(R (R Z597 u92 92) u108 108),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2856 u103 103),(R (R Z597 u92 92) u108 108)⟩,⟨(R u18 Z865 18),Z2194,(R (R Z3205 u122 122) u128 128),(R u18 Z865 18)⟩,⟨(R u71 Z1158 71),Z2409,Z3568,(R u71 Z1158 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1174 71),Z2418,Z3575⟩,⟨Z436,(R u96 (R u94 Z1538 94) 96),Z2654,Z3820⟩,⟨Z609,Z1905,Z2869,Z609⟩,⟨(R u18 Z875 18),(R (R Z2219 u108 108) u123 123),Z3237,(R u18 Z875 18)⟩⟩,⟨⟨Z158,Z1227,Z2461,Z3644⟩,⟨Z473,(R Z1577 u32 32),Z2758,Z3874⟩,⟨(R u7 Z716 7),(R (R Z2033 u36 36) u39 39),(R u57 Z2922 57),(R u7 Z716 7)⟩,⟨(R Z940 u3 3),(R u101 Z2313 101),Z3322,(R Z940 u3 3)⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1279 121),(R u121 Z2519 121),Z3710⟩,⟨Z512,(R u96 (R u94 Z1635 94) 96),Z2792,(R (R Z3996 u60 60) u124 124)⟩,⟨Z765,(R Z2086 u33 33),(R u57 Z3011 57),Z765⟩,⟨(R u18 Z974 18),Z2356,Z3386,(R u18 Z974 18)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1390 u92 92) u123 123),(R (R Z2592 u82 82) u122 122),Z3759⟩,⟨Z565,Z1765,(R Z2830 u39 39),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u96 Z804 96),Z2161,(R u121 Z3142 121),(R u96 Z804 96)⟩,⟨Z1076,Z2381,Z3458,Z1076⟩⟩⟩,⟨⟨⟨Z35,Z1198,(R Z2430 u103 103),Z3591⟩,⟨Z446,(R u96 (R u94 Z1542 94) 96),(R u37 Z2716 37),Z3827⟩,⟨(R Z646 u69 69),(R u37 Z1911 37),Z2882,(R Z646 u69 69)⟩,⟨(R u18 Z879 18),Z2224,(R (R Z3259 u123 123) u128 128),(R u18 Z879 18)⟩⟩,⟨⟨(R u100 Z180 100),(R u57 Z1242 57),(R (R Z2482 u108 108) u128 128),Z3661⟩,⟨Z480,(R u96 Z1583 96),Z2766,Z3878⟩,⟨(R u7 Z725 7),(R u100 Z2050 100),(R u57 Z2926 57),(R u7 Z725 7)⟩,⟨Z948,Z2330,Z3327,Z948⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1311 u30 30) u58 58),(R u121 Z2532 121),Z3718⟩,⟨Z523,Z1732,Z2797,Z4025⟩,⟨Z776,(R u121 Z2102 121),(R u57 Z3015 57),Z776⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z2362,Z3425,(R (R (R Z1018 u82 82) u92 92) u116 116)⟩⟩,⟨⟨Z387,Z1397,Z2615,Z3764⟩,⟨Z570,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2839,Z570⟩,⟨(R u18 (R u1 Z817 1) 18),(R Z2168 u122 122),(R u121 Z3150 121),(R u18 (R u1 Z817 1) 18)⟩,⟨(R u7 Z1135 7),Z2388,Z3500,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1215,Z2437,Z3610⟩,⟨Z452,Z1564,(R u101 Z2732 101),Z3835⟩,⟨Z652,(R u101 Z1934 101),Z2901,Z652⟩,⟨(R u18 Z884 18),Z2276,Z3267,(R u18 Z884 18)⟩⟩,⟨⟨Z184,(R u57 Z1251 57),(R (R Z2487 u108 108) u128 128),Z3668⟩,⟨Z486,(R u96 Z1588 96),Z2771,Z3882⟩,⟨(R u71 Z740 71),(R u100 Z2056 100),(R u121 Z2939 121),(R u71 Z740 71)⟩,⟨Z958,Z2340,Z3339,Z958⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1363,(R u18 Z2551 18),Z3739⟩,⟨Z531,(R u100 Z1750 100),Z2806,(R (R Z4062 u60 60) u124 124)⟩,⟨Z791,Z2117,(R u57 Z3112 57),Z791⟩,⟨Z1023,Z2369,Z3434,Z1023⟩⟩,⟨⟨(R u1 Z398 1),(R Z1469 u30 30),Z2619,Z3778⟩,⟨(R Z593 u92 92),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2850,(R Z593 u92 92)⟩,⟨(R u65 Z851 65),Z2179,(R (R Z3181 u30 30) u58 58),(R u65 Z851 65)⟩,⟨(R u7 Z1146 7),(R Z2404 u39 39),Z3563,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u96 Z1222 96),Z2456,Z3633⟩,⟨Z458,Z1569,(R u101 Z2742 101),Z3861⟩,⟨(R Z678 u30 30),Z1957,(R (R Z2911 u116 116) u128 128),(R Z678 u30 30)⟩,⟨Z924,(R u101 Z2304 101),Z3317,Z924⟩⟩,⟨⟨(R Z188 u67 67),(R u121 Z1271 121),(R u57 Z2499 57),Z3696⟩,⟨Z493,Z1597,Z2784,Z3888⟩,⟨(R u71 Z751 71),(R u57 Z2067 57),(R u121 Z2943 121),(R u71 Z751 71)⟩,⟨(R Z969 u67 67),Z2346,Z3372,(R Z969 u67 67)⟩⟩,⟨⟨(R u7 Z339 7),Z1367,(R Z2562 u58 58),Z3754⟩,⟨(R Z541 u67 67),(R u100 Z1754 100),Z2813,(R (R Z4155 u60 60) u124 124)⟩,⟨(R u96 Z800 96),(R Z2142 u58 58),(R u57 Z3123 57),(R u96 Z800 96)⟩,⟨(R Z1046 u5 5),Z2377,Z3443,(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z421 65),(R u96 (R u94 Z1528 94) 96),(R (R Z2642 u116 116) u123 123),Z3787⟩,⟨(R (R Z598 u92 92) u108 108),(R u101 Z1891 101),(R Z2857 u103 103),(R (R Z598 u92 92) u108 108)⟩,⟨(R u18 Z866 18),Z2195,Z3211,(R u18 Z866 18)⟩,⟨(R u71 Z1161 71),Z2411,Z3569,(R u71 Z1161 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1177,Z2420,Z3578⟩,⟨Z440,(R u96 (R u94 Z1539 94) 96),(R (R Z2671 u36 36) u60 60),Z3823⟩,⟨(R Z621 u5 5),(R u37 Z1906 37),Z2875,(R Z621 u5 5)⟩,⟨(R u18 Z876 18),(R (R Z2220 u108 108) u123 123),Z3253,(R u18 Z876 18)⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R u96 Z1228 96),Z2463,Z3645⟩,⟨Z476,(R u96 Z1580 96),Z2760,Z3875⟩,⟨(R u7 Z720 7),(R (R Z2034 u36 36) u39 39),(R u57 Z2923 57),(R u7 Z720 7)⟩,⟨Z944,(R u101 Z2316 101),Z3323,Z944⟩⟩,⟨⟨Z287,(R u121 Z1280 121),(R u121 Z2523 121),Z3713⟩,⟨(R Z515 u3 3),(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2793,Z4013⟩,⟨Z769,(R u121 Z2093 121),(R u57 Z3012 57),Z769⟩,⟨Z995,Z2358,Z3390,Z995⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1391 u92 92) u123 123),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3760⟩,⟨Z567,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2833,Z567⟩,⟨Z806,(R (R Z2164 u108 108) u122 122),(R u121 Z3143 121),Z806⟩,⟨(R u18 Z1077 18),Z2382,Z3467,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z1201,(R Z2432 u103 103),Z3593⟩,⟨Z447,(R u94 Z1546 94),(R u37 Z2719 37),Z3829⟩,⟨(R Z647 u69 69),(R u37 Z1915 37),Z2885,(R Z647 u69 69)⟩,⟨(R u18 Z881 18),Z2227,(R (R Z3260 u123 123) u128 128),(R u18 Z881 18)⟩⟩,⟨⟨Z181,(R u57 Z1245 57),(R (R Z2484 u108 108) u128 128),Z3663⟩,⟨Z481,(R u96 Z1584 96),Z2767,Z3879⟩,⟨Z728,Z2052,(R u57 Z2927 57),Z728⟩,⟨Z950,Z2333,Z3328,Z950⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1338 u82 82) u92 92) u122 122),(R Z2537 u97 97),Z3719⟩,⟨Z525,(R (R Z1734 u33 33) u36 36),Z2798,(R (R Z4031 u60 60) u124 124)⟩,⟨(R Z782 u32 32),(R u121 Z2106 121),(R u57 Z3106 57),(R Z782 u32 32)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z2366,Z3427,(R (R (R Z1020 u82 82) u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z1402,Z2616,Z3773⟩,⟨Z571,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2841,Z571⟩,⟨(R u1 Z823 1),(R (R Z2169 u108 108) u122 122),Z3158,(R u1 Z823 1)⟩,⟨(R u7 Z1137 7),Z2389,Z3501,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R u96 Z1217 96),Z2439,Z3613⟩,⟨Z453,Z1565,(R u101 Z2734 101),Z3837⟩,⟨Z653,(R u101 Z1936 101),(R (R Z2906 u116 116) u128 128),Z653⟩,⟨Z917,(R u37 Z2278 37),Z3272,Z917⟩⟩,⟨⟨(R u100 Z185 100),(R u57 Z1253 57),Z2488,Z3670⟩,⟨Z487,(R u96 Z1589 96),Z2773,Z3883⟩,⟨(R u71 Z742 71),Z2057,(R u121 Z2940 121),(R u71 Z742 71)⟩,⟨Z961,Z2341,Z3351,Z961⟩⟩,⟨⟨Z334,Z1364,(R u18 Z2554 18),Z3750⟩,⟨Z535,(R u100 Z1751 100),Z2807,(R (R Z4137 u60 60) u124 124)⟩,⟨(R u96 Z794 96),(R Z2138 u58 58),(R u57 Z3116 57),(R u96 Z794 96)⟩,⟨Z1025,Z2370,Z3437,Z1025⟩⟩,⟨⟨Z410,(R Z1470 u30 30),Z2620,Z3780⟩,⟨(R (R Z595 u92 92) u108 108),(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z2853 u103 103),(R (R Z595 u92 92) u108 108)⟩,⟨(R u65 Z853 65),Z2191,(R (R Z3183 u30 30) u58 58),(R u65 Z853 65)⟩,⟨(R u7 Z1148 7),(R Z2406 u39 39),Z3564,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u96 Z1223 96),Z2457,Z3635⟩,⟨Z459,Z1571,Z2748,Z3866⟩,⟨(R u94 Z697 94),Z2011,(R u57 Z2919 57),(R u94 Z697 94)⟩,⟨Z926,(R u101 Z2307 101),Z3318,Z926⟩⟩,⟨⟨Z261,(R u121 Z1274 121),(R u57 Z2503 57),Z3703⟩,⟨Z496,Z1598,Z2786,Z3951⟩,⟨Z754,(R u57 Z2070 57),(R u121 Z2944 121),Z754⟩,⟨Z970,Z2347,Z3382,Z970⟩⟩,⟨⟨(R u7 Z341 7),Z1381,(R (R Z2588 u116 116) u122 122),Z3756⟩,⟨(R Z544 u67 67),Z1755,Z2815,(R (R Z4159 u60 60) u124 124)⟩,⟨(R u96 Z801 96),(R Z2143 u58 58),(R u121 Z3132 121),(R u96 Z801 96)⟩,⟨(R Z1072 u69 69),Z2378,Z3446,(R Z1072 u69 69)⟩⟩,⟨⟨(R u65 Z422 65),(R u96 (R u94 Z1529 94) 96),(R (R Z2644 u116 116) u123 123),Z3793⟩,⟨Z599,(R u101 Z1892 101),(R Z2858 u103 103),Z599⟩,⟨(R u18 Z869 18),Z2196,Z3232,(R u18 Z869 18)⟩,⟨(R u71 Z1167 71),Z2412,Z3570,(R u71 Z1167 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2400987 ok2400987)
