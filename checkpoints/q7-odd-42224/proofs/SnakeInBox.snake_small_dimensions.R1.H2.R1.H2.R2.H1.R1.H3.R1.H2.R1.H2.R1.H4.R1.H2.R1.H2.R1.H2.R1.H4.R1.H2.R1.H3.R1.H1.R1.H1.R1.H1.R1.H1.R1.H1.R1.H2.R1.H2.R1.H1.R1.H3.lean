import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (lf 22542605918217) (lf 53331750395977) (lf 1135037413527748780)) (node (node (lf 1187975) (lf 13087473688) (lf 1187975) (lf 1187975)) (lf 4362412049) (lf 123709622493385) (lf 141304224768221)) (node (node (lf 7896026202252887867526) (lf 12214460470) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 34638576148511) (lf 6376054815) (lf 3211553)) (node (node (lf 106113677861009) (lf 15301640271) (lf 106113677861009) (lf 106113677861009)) (lf 8486430125394151096454) (lf 1612349146651181094) (lf 3457357))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (lf 58827831861283) (lf 6107619411) (lf 811059)) (node (node (lf 663569) (lf 1278019) (lf 663569) (lf 663569)) (lf 12282388643) (lf 6376087579) (lf 141303956119745)) (node (node (lf 50031738740763) (lf 117660227125306) (lf 50031738740763) (lf 50031738740763)) (lf 860289795624386718) (lf 141302345490653) (lf 3195179)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 8560262138234951729288) (lf 136904835899593) (lf 3473751))) (node (node (node (lf 1368199) (lf 12482723847) (lf 1368199) (lf 1368199)) (lf 90673421238057828838834188) (lf 186923151433796) (lf 16712130743)) (node (node (lf 14295474323) (lf 11274838056) (lf 14295474323) (lf 14295474323)) (lf 855784546461073558) (lf 68725987057741) (lf 3416479)) (node (node (lf 2080595991) (lf 136352327729216) (lf 2080595991) (lf 2080595991)) (lf 1614019) (lf 6778806307) (lf 3522875)) (node (lf 11342749829) (lf 1794243) (lf 15906726059) (lf 3514795))) (node (node (node (lf 110511187435657) (lf 14362402902) (lf 110511187435657) (lf 110511187435657)) (lf 12819226795) (lf 119311441649815) (lf 140754200477912)) (node (node (lf 47830836387863) (lf 13087637548) (lf 47830836387863) (lf 47830836387863)) (lf 1126002723126591642) (lf 139103053717661) (lf 3227927)) (node (node (lf 35736342749209) (lf 16643981379) (lf 35736342749209) (lf 35736342749209)) (lf 125907840344261) (lf 13134568224772871192612) (lf 3227973)) (node (lf 88858040197222780681601030) (lf 14832738501) (lf 8389500973) (lf 3359083)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (lf 92919941079177) (lf 53331750363153) (lf 909415)) (node (node (lf 1302663) (lf 116558433779736) (lf 1302663) (lf 1302663)) (lf 11215908652483279650832) (lf 119311307448473) (lf 140754468946156)) (node (node (lf 1261025489527685128) (lf 123157516910646) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4228309039) (lf 123710025162911) (lf 3227941)) (node (node (lf 1335331) (lf 16643981391) (lf 1335331) (lf 1335331)) (lf 40136939708425) (lf 9076870068535266394310) (lf 3260753))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (lf 102815948431523) (lf 14698586323) (lf 2023651)) (node (node (lf 1204243) (lf 1695900) (lf 1204243) (lf 1204243)) (lf 1458340) (lf 16846135515) (lf 141303889002688)) (node (node (lf 120409073885339) (lf 136351925076026) (lf 120409073885339) (lf 120409073885339)) (lf 1441187619047702560) (lf 123709890961569) (lf 3522861)) (node (node (lf 24741763391493) (lf 126459138850916) (lf 24741763391493) (lf 24741763391493)) (lf 745549) (lf 1117020816129425608) (lf 3178845))) (node (node (node (lf 40133852209157) (lf 1597447) (lf 40133852209157) (lf 40133852209157)) (lf 129753983303844) (lf 14832804037) (lf 1117028512710705334)) (node (node (lf 1253509) (lf 13892911144) (lf 1253509) (lf 1253509)) (lf 1107989974220062870) (lf 12839492372788973043788) (lf 3547567)) (node (node (lf 6375858207) (lf 647235) (lf 6375858207) (lf 6375858207)) (lf 1613893) (lf 106993846205060452603936802) (lf 3277117)) (node (lf 15369347237) (lf 1679437) (lf 15772442795) (lf 3375461))) (node (node (node (lf 7379382255801213173892) (lf 15436144742) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 9076770979996205891734) (lf 16980599003)) (node (node (lf 47832447049751) (lf 116559775957036) (lf 47832447049751) (lf 47832447049751)) (lf 68723839311917) (lf 9298167940976811344028) (lf 3408153)) (node (node (lf 53328528744465) (lf 13422420040) (lf 53328528744465) (lf 53328528744465)) (lf 125908377247941) (lf 130307766132901) (lf 3375433)) (node (lf 100616656707747) (lf 14832738445) (lf 59930162339885) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (lf 1044928033423917192) (lf 123709085556937) (lf 131407344681134)) (node (node (lf 1695919) (lf 126454038577176) (lf 1695919) (lf 1695919)) (lf 3691405331) (lf 136904298930329) (lf 7449862207)) (node (node (lf 153933775577096) (lf 138550679928886) (lf 153933775577096) (lf 153933775577096)) (lf 106115691405487) (lf 53332690051153) (lf 3260711)) (node (node (lf 3422871587) (lf 117661971955796) (lf 3422871587) (lf 3422871587)) (lf 1477224663142154248) (lf 9076870068535266164902) (lf 3375445))) (node (node (node (lf 13221798021) (lf 1277959) (lf 13221798021) (lf 13221798021)) (lf 129205167055019) (lf 14698569875) (lf 2056403)) (node (node (lf 1269907) (lf 15302099044) (lf 1269907) (lf 1269907)) (lf 30239992635415) (lf 14698569883) (lf 3219847)) (node (node (lf 14832345243) (lf 109964048269376) (lf 14832345243) (lf 14832345243)) (lf 140750441922720) (lf 8302034753247350751392) (lf 3359031)) (node (node (lf 10773096719422698307588) (lf 138553901154406) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 876635) (lf 1925227) (lf 3277151))) (node (node (node (lf 40134926016521) (lf 13422878792) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 52232641372183) (lf 3080313)) (node (node (lf 1745053) (lf 125355600674856) (lf 1745053) (lf 1745053)) (lf 34638710399019) (lf 139103053766813) (lf 3162383)) (node (node (lf 14966595743) (lf 14227767363) (lf 14966595743) (lf 14966595743)) (lf 55531042054213) (lf 15772475619) (lf 3375425)) (node (lf 1368103) (lf 6241755205) (lf 8389501035) (lf 3506533))) (node (node (node (lf 112711552966797) (lf 16912539772) (lf 112711552966797) (lf 112711552966797)) (lf 385065) (lf 119311441764553) (lf 1135045110511911098)) (node (node (lf 118207768879251) (lf 126455380754476) (lf 118207768879251) (lf 118207768879251)) (lf 1423205656265465900) (lf 1826911) (lf 3522841)) (node (node (lf 10625756950164884619280) (lf 126457259802696) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 8412670172895966150788) (lf 1062975421309026468) (lf 3490121)) (node (lf 127005338427555) (lf 647239) (lf 139104127639725) (lf 3457393)))) (node (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 1728595) (lf 909393)) (node (node (lf 139273) (lf 11544002604) (lf 139273) (lf 139273)) (lf 1532083) (lf 9150593986187843240088) (lf 210014103650366)) (node (node (lf 10805780617) (lf 109963645616186) (lf 10805780617) (lf 10805780617)) (lf 105015911309487) (lf 1585320401457348640) (lf 3408169)) (node (node (lf 15235063971) (lf 136353669906516) (lf 15235063971) (lf 15235063971)) (lf 128107668971721) (lf 128108608659625) (lf 3490133))) (node (node (node (lf 319495) (lf 11543085063) (lf 319495) (lf 319495)) (lf 1417261) (lf 1531274456545771588) (lf 1728691)) (node (node (lf 14161240211) (lf 94569274638376) (lf 14161240211) (lf 14161240211)) (lf 1396146124410372118) (lf 68725987057755) (lf 3285391)) (node (node (lf 2214846491) (lf 117660629778496) (lf 2214846491) (lf 2214846491)) (lf 565315) (lf 9445746396616225063072) (lf 3506487)) (node (lf 125905692565667) (lf 1794253) (lf 7449960491) (lf 3408225))) (node (node (node (lf 84122371432581) (lf 1695879) (lf 84122371432581) (lf 84122371432581)) (lf 4228243495) (lf 1540282755446259734) (lf 141303956299993)) (node (node (lf 17044108140563) (lf 100067101294636) (lf 17044108140563) (lf 17044108140563)) (lf 855786745484361882) (lf 139103322218701) (lf 3293455)) (node (node (lf 12819095703) (lf 15033983072) (lf 12819095703) (lf 12819095703)) (lf 55531042021381) (lf 55531981545509) (lf 3522881)) (node (lf 56628003282983) (lf 100344827939109294114897932) (lf 8389501029) (lf 3424615))) (node (node (node (lf 385055) (lf 100065759117336) (lf 385055) (lf 385055)) (lf 368681) (lf 123709622509721) (lf 208915598770236)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 4362592311) (lf 53332690001951) (lf 3326235)) (node (node (lf 123708011454623) (lf 14228774996) (lf 123708011454623) (lf 123708011454623)) (lf 98531217785703672605851654) (lf 61029808365607) (lf 3244363)) (node (lf 8486285992611741450374) (lf 1695943) (lf 139104127393965) (lf 3424627))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (lf 2751782921) (lf 5436448841) (lf 1957999)) (node (node (lf 1302673) (lf 109961363914776) (lf 1302673) (lf 1302673)) (lf 532521) (lf 136904298930389) (lf 139105067180253)) (node (node (lf 7896026205551422750854) (lf 13893025846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4228341815) (lf 105784551419033653416149022) (lf 3277089)) (node (node (lf 123708011454617) (lf 15302516836) (lf 123708011454617) (lf 123708011454617)) (lf 8486466157489704943750) (lf 1612345298024710182) (lf 3178833))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (lf 10994520702001000833058) (lf 5839151123) (lf 679987)) (node (node (lf 10805715081) (lf 1597596) (lf 10805715081) (lf 10805715081)) (lf 12282388627) (lf 12765570287955625000986) (lf 141304157634784)) (node (node (lf 1270064574955216914) (lf 123157785346106) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1581121) (lf 123710025212065) (lf 3260715)) (node (node (lf 24741763391523) (lf 136353804124246) (lf 24741763391523) (lf 24741763391523)) (lf 8560262142083443769480) (lf 136904835899561) (lf 3490135))) (node (node (node (lf 1630343) (lf 12483354682) (lf 1630343) (lf 1630343)) (lf 130303739125925) (lf 14295916741) (lf 16577781975)) (node (node (lf 1745043) (lf 13087604776) (lf 1745043) (lf 1745043)) (lf 1107989974220161190) (lf 68725718556749) (lf 3449251)) (node (node (lf 6375596059) (lf 138551351017536) (lf 6375596059) (lf 6375596059)) (lf 1630403) (lf 7181492323) (lf 3178813)) (node (lf 15369314469) (lf 1925315) (lf 16040943843) (lf 3539297))) (node (node (node (lf 110512261177481) (lf 15033491552) (lf 110512261177481) (lf 110512261177481)) (lf 16040452267) (lf 9076798002144061571270) (lf 136905708339416)) (node (node (lf 47832447000599) (lf 109962706092076) (lf 47832447000599) (lf 47832447000599)) (lf 35738222026797) (lf 139103053652125) (lf 3277079)) (node (node (lf 53328528793625) (lf 16644595832) (lf 53328528793625) (lf 53328528793625)) (lf 125908377215173) (lf 1603340847750348836) (lf 3211591)) (node (lf 88859811084653856798556166) (lf 15906480325) (lf 7315497005) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (lf 128104447402149) (lf 5436416017) (lf 7449927727)) (node (node (lf 1433735) (lf 117657945423896) (lf 1433735) (lf 1433735)) (lf 1466419) (lf 136903762026649) (lf 140754468946140)) (node (node (lf 153933775577110) (lf 125356540198966) (lf 153933775577110) (lf 153933775577110)) (lf 4228309023) (lf 1008928926708908190) (lf 3309861)) (node (node (lf 2617548835) (lf 16644694136) (lf 2617548835) (lf 2617548835)) (lf 1477224663142154308) (lf 9076870068535266394278) (lf 3293521))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (lf 129204227498147) (lf 14295916691) (lf 2023635)) (node (node (lf 1812127763) (lf 14228357204) (lf 1812127763) (lf 1812127763)) (lf 1499191) (lf 14832853147) (lf 3162371)) (node (node (lf 120409073868947) (lf 138550948364346) (lf 120409073868947) (lf 120409073868947)) (lf 141300197744801) (lf 123709890896033) (lf 3178801)) (node (node (lf 55528357437477) (lf 136354743648356) (lf 55528357437477) (lf 55528357437477)) (lf 876621) (lf 1049465172316979368) (lf 3277149))) (node (node (node (lf 40134925950981) (lf 1105987) (lf 40134925950981) (lf 40134925950981)) (lf 129753983303820) (lf 990910679573217476) (lf 2039929)) (node (node (lf 1745049) (lf 116559507521576) (lf 1745049) (lf 1745049)) (lf 9076653868811560468630) (lf 139103322218715) (lf 3178761)) (node (node (lf 86441664369572614550798358) (lf 1695811) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 46734412161093) (lf 15504023779) (lf 3309885)) (node (lf 125905692565637) (lf 5436448837) (lf 9224444023324234498218) (lf 3391845))) (node (node (node (lf 1207006482650996740) (lf 16643981319) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 3154485289) (lf 9076798002144061472918) (lf 16980598971)) (node (node (lf 84023517438318590189256710) (lf 117659287601196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1423172670715281452) (lf 9298167940976811278492) (lf 3424537)) (node (node (lf 53330676293657) (lf 116561655005256) (lf 53330676293657) (lf 53330676293657)) (lf 125908377182341) (lf 1062977070778040516) (lf 3408201)) (node (lf 127004935774371) (lf 15906480269) (lf 68726792233005) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (lf 1044928033423917192) (lf 123709085524113) (lf 131407076245678)) (node (node (lf 927837191354318982) (lf 136349643374616) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840803) (lf 136903761928345) (lf 25636487262)) (node (node (lf 10805780631) (lf 105565599039546) (lf 10805780631) (lf 10805780631)) (lf 106115691405471) (lf 53332690051105) (lf 3309863)) (node (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (lf 1477224663142137864) (lf 9076870067985174806694) (lf 3391829))) (node (node (node (lf 1105927) (lf 1278087) (lf 1105927) (lf 1105927)) (lf 129205167022243) (lf 8043744303020015894674) (lf 2056371)) (node (node (lf 1728659) (lf 15436316774) (lf 1728659) (lf 1728659)) (lf 34638307581975) (lf 9224371956933029675162) (lf 3227907)) (node (node (lf 10805813389) (lf 12885549120) (lf 10805813389) (lf 10805813389)) (lf 140750441922720) (lf 9445746397716005191840) (lf 3408183)) (node (node (lf 11342749859) (lf 138555109113976) (lf 11342749859) (lf 11342749859)) (lf 12175328519692063703106) (lf 7449976939) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 647175) (lf 40134926082057) (lf 40134926082057)) (lf 516143) (lf 1540282755446358086) (lf 3080313)) (node (node (lf 1745029) (lf 126455112319016) (lf 1745029) (lf 1745029)) (lf 11584834534455804051498) (lf 123709890928845) (lf 3211535)) (node (node (lf 10671579287) (lf 14228676692) (lf 10671579287) (lf 10671579287)) (lf 46734143692805) (lf 15504007331) (lf 3408193)) (node (lf 30239321546787) (lf 7315497029) (lf 7315742765) (lf 3539301))) (node (node (node (lf 918820095555379332) (lf 10470227992) (lf 918820095555379332) (lf 918820095555379332)) (lf 532527) (lf 136903762043093) (lf 2072701)) (node (node (lf 100615985504407) (lf 136350985551916) (lf 100615985504407) (lf 100615985504407)) (lf 1564735) (lf 53332690034775) (lf 3195163)) (node (node (lf 10625756967207516225552) (lf 136352864600136) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1630279) (lf 1062977070777794724) (lf 3539273)) (node (lf 127005875298467) (lf 778319) (lf 139104127590605) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 3506557) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827026571307) (lf 5839167571) (lf 893009)) (node (node (lf 5435957257) (lf 12215091254) (lf 5435957257) (lf 5435957257)) (lf 1466531) (lf 9150593986187708924056) (lf 141304224751841)) (node (node (lf 972865490711134344) (lf 12482895930) (lf 972865490711134344) (lf 972865490711134344)) (lf 105015911309471) (lf 12986944728738600452128) (lf 3457321)) (node (node (lf 11476983971) (lf 138552693194836) (lf 11476983971) (lf 11476983971)) (lf 8560262142083443769540) (lf 136904835915977) (lf 3359063))) (node (node (node (lf 581639) (lf 11543830572) (lf 581639) (lf 581639)) (lf 3020251173) (lf 186923151433810) (lf 1126035161941164210)) (node (node (lf 10537345171) (lf 100066832859176) (lf 10537345171) (lf 10537345171)) (lf 1396149973036613654) (lf 68725718605909) (lf 3293443)) (node (node (lf 2214846487) (lf 123158187999296) (lf 2214846487) (lf 2214846487)) (lf 581699) (lf 1859683) (lf 3522871)) (node (lf 15369281699) (lf 1925325) (lf 13355938164705535475754) (lf 3440993))) (node (node (node (lf 110511187370117) (lf 14227767303) (lf 110511187370117) (lf 110511187370117)) (lf 7449468967) (lf 12617996332616565440534) (lf 141303956185305)) (node (node (lf 30238247673875) (lf 102266124582956) (lf 30238247673875) (lf 30238247673875)) (lf 1126004372998078634) (lf 123709890863261) (lf 3326223)) (node (node (lf 14966579351) (lf 15301640259) (lf 14966579351) (lf 14966579351)) (lf 97926090784102505085681668) (lf 1603340847750594628) (lf 3547567)) (node (lf 56628540153895) (lf 14027432133) (lf 7315693645) (lf 3457383))) (node (node (node (lf 647199) (lf 102264782405656) (lf 647199) (lf 647199)) (lf 4362444817) (lf 136903762043081) (lf 208915598639164)) (node (node (lf 118209782210711) (lf 12214362166) (lf 118209782210711) (lf 118209782210711)) (lf 4362592303) (lf 6510338079) (lf 3359007)) (node (node (lf 106113677893785) (lf 14362001487) (lf 106113677893785) (lf 106113677893785)) (lf 98531217821735768159698950) (lf 56631493189671) (lf 3260747)) (node (lf 8486322024707295297670) (lf 1827023) (lf 1135037413930598604) (lf 3539315))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (lf 2751766537) (lf 6510223437) (lf 7449960551)) (node (node (lf 1433745) (lf 10201194520) (lf 1433745) (lf 1433745)) (lf 335889) (lf 123709622493337) (lf 141304224653533)) (node (node (lf 1253401) (lf 116560447045686) (lf 1253401) (lf 1253401)) (lf 4228341807) (lf 123710025195735) (lf 3293473)) (node (node (lf 123708011454609) (lf 15435874383) (lf 123708011454609) (lf 123708011454609)) (lf 1646665) (lf 1612349146650951718) (lf 3211601))) (node (node (node (lf 1122437) (lf 3441023) (lf 1122437) (lf 1122437)) (lf 10994736874783114616866) (lf 102157552558725185994768402) (lf 203416228479026)) (node (node (lf 14026940553) (lf 13423050824) (lf 14026940553) (lf 14026940553)) (lf 12550824099) (lf 14967087323) (lf 141304157634752)) (node (node (lf 102815008792731) (lf 125356808634426) (lf 102815008792731) (lf 102815008792731)) (lf 4362592317) (lf 141302345490641) (lf 3309867)) (node (node (lf 55528088969251) (lf 138552827412566) (lf 55528088969251) (lf 55528088969251)) (lf 8560262142083443753096) (lf 128108474212521) (lf 3539287))) (node (node (node (lf 1122313) (lf 12885426183) (lf 1122313) (lf 1122313)) (lf 130303739125901) (lf 14832836821) (lf 16577781943)) (node (node (lf 10537345157) (lf 109962437656616) (lf 10537345157) (lf 10537345157)) (lf 1107989974220161174) (lf 12839366271999406669900) (lf 3482023)) (node (node (lf 4228112407) (lf 13422362691) (lf 4228112407) (lf 4228112407)) (lf 1728707) (lf 6913024035) (lf 3195197)) (node (lf 125905424130181) (lf 1925339) (lf 16846282987) (lf 3228003))) (node (node (node (lf 110512261243017) (lf 15301640199) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 8191327264458147414166) (lf 140754200363224)) (node (node (lf 30238650327059) (lf 11543371820) (lf 30238650327059) (lf 30238650327059)) (lf 68723839311931) (lf 9298167940976811344076) (lf 3326231)) (node (node (lf 53330676293663) (lf 16912449603) (lf 53330676293663) (lf 53330676293663)) (lf 117111478853765) (lf 130307497681093) (lf 3227975)) (node (lf 88859811120685952352403462) (lf 13758931085) (lf 68726792429645) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 92919873962120) (lf 6510223377) (lf 909359)) (node (node (lf 1433759) (lf 123155503644696) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 136904298930377) (lf 139105000063196)) (node (node (lf 153933305790472) (lf 126456051843126) (lf 153933305790472) (lf 153933305790472)) (lf 96111964126363120197550110) (lf 1004422578034032798) (lf 3211559)) (node (node (lf 2885984291) (lf 16912449615) (lf 2885984291) (lf 2885984291)) (lf 12101424440460528091144) (lf 8781695141208057757862) (lf 3342673))) (node (node (node (lf 1351813) (lf 10200743943) (lf 1351813) (lf 1351813)) (lf 129205167038635) (lf 14698602707) (lf 2023603)) (node (node (lf 10109185075051814371347) (lf 14362574934) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 34638307680295) (lf 16846151899) (lf 3187075)) (node (node (lf 981871590655615122) (lf 12885450816) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953567392) (lf 141302345441441) (lf 3211569)) (node (node (lf 55528088969221) (lf 138553766936676) (lf 55528088969221) (lf 55528088969221)) (lf 745551) (lf 1117020816129196200) (lf 3162463))) (node (node (node (lf 22541666230281) (lf 1597575) (lf 22541666230281) (lf 22541666230281)) (lf 1062944631225090188) (lf 1761367) (lf 3080313)) (node (node (lf 1286277) (lf 117659019165736) (lf 1286277) (lf 1286277)) (lf 1531963) (lf 123709890977949) (lf 3227913)) (node (node (lf 10805829783) (lf 1597519) (lf 10805829783) (lf 10805829783)) (lf 55530505183301) (lf 15772459235) (lf 3277119)) (node (lf 15369281669) (lf 6241787981) (lf 1941613) (lf 3424613))) (node (node (node (lf 95118293082253) (lf 16644104312) (lf 95118293082253) (lf 95118293082253)) (lf 385069) (lf 9076798001593970114710) (lf 16846250171)) (node (node (lf 84023517546408279781031942) (lf 123156845821996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1423205656265465914) (lf 9298154428528259072156) (lf 3473689)) (node (node (lf 53330676293649) (lf 117661166649416) (lf 53330676293649) (lf 53330676293649)) (lf 7822338331541218279556) (lf 1062977070778040484) (lf 3424585)) (node (lf 100617059377319) (lf 1695823) (lf 139104127639781) (lf 3408241)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 127554691580040) (lf 1008921229322191048) (lf 7449976913)) (node (node (lf 1187857) (lf 138548666662936) (lf 1187857) (lf 1187857)) (lf 3959840787) (lf 9150593986187843240136) (lf 25636487230)) (node (node (lf 10268893321) (lf 12482797626) (lf 10268893321) (lf 10268893321)) (lf 106115691372719) (lf 53332555735073) (lf 3326247)) (node (node (lf 11476967587) (lf 125358553464916) (lf 11476967587) (lf 11476967587)) (lf 128107668906183) (lf 136904835916005) (lf 3424597))) (node (node (node (lf 73735) (lf 11274616839) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 1744981) (lf 1859795)) (node (node (lf 10403111059) (lf 16644276344) (lf 10403111059) (lf 10403111059)) (lf 1396149973036711974) (lf 1810525) (lf 3252619)) (node (node (lf 14832378013) (lf 13893107776) (lf 14832378013) (lf 14832378013)) (lf 17181450400) (lf 9445746397716005126304) (lf 3424567)) (node (lf 125905424130211) (lf 1695949) (lf 7315742763) (lf 3342687))) (node (node (node (lf 79790579942186610048679940) (lf 1695751) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 909359) (lf 1540282755446358038) (lf 3080313)) (node (node (lf 954848893111255172) (lf 136350717116456) (lf 954848893111255172) (lf 954848893111255172)) (lf 11584834534455804051482) (lf 139103322218709) (lf 3244303)) (node (node (lf 12819095707) (lf 14362001475) (lf 12819095707) (lf 12819095707)) (lf 55530236715013) (lf 8634112179769926238370) (lf 3440961)) (node (lf 56627600613411) (lf 7315628109) (lf 68726792478821) (lf 3359079))) (node (node (node (lf 918828892453707908) (lf 92369177608216) (lf 918828892453707908) (lf 918828892453707908)) (lf 4362444841) (lf 123709622509769) (lf 68726792364093)) (node (node (lf 118208171548823) (lf 138550008840236) (lf 118208171548823) (lf 118208171548823)) (lf 35738356244535) (lf 6510338139) (lf 3244315)) (node (node (lf 106113677910173) (lf 138551887888456) (lf 106113677910173) (lf 106113677910173)) (lf 56630687899719) (lf 1892455) (lf 3162443)) (node (lf 127005875364007) (lf 909391) (lf 139104127590573) (lf 3359091)))) (node (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (lf 58826892337187) (lf 6107603027) (lf 202317522370640)) (node (node (lf 270353) (lf 12483526714) (lf 270353) (lf 270353)) (lf 1466515) (lf 1794139) (lf 141304224751809)) (node (node (lf 1269787) (lf 13893058618) (lf 1269787) (lf 1269787)) (lf 864796144299262110) (lf 1585320401457250336) (lf 3522857)) (node (node (lf 15235113123) (lf 123159664394326) (lf 15235113123) (lf 15235113123)) (lf 7969930299079227113608) (lf 136904835915945) (lf 3408215))) (node (node (node (lf 1122439) (lf 12214255623) (lf 1122439) (lf 1122439)) (lf 4094009381) (lf 186922681647172) (lf 16712130791)) (node (node (lf 1253523) (lf 102265856147496) (lf 1253523) (lf 1253523)) (lf 105015642742935) (lf 53332555767885) (lf 3326211)) (node (node (lf 4228128799) (lf 125357211287616) (lf 4228128799) (lf 4228128799)) (lf 680003) (lf 6913040483) (lf 3359035)) (node (lf 11611218085) (lf 1794255) (lf 16040960235) (lf 3473761))) (node (node (node (lf 110512261111941) (lf 14228185172) (lf 110512261111941) (lf 110512261111941)) (lf 7449600047) (lf 119311441748119) (lf 1153058410315186392)) (node (node (lf 47830433718291) (lf 105564659515436) (lf 47830433718291) (lf 47830433718291)) (lf 1126004372998078618) (lf 139103322218653) (lf 3490067)) (node (node (lf 14966841503) (lf 15302418532) (lf 14966841503) (lf 14966841503)) (lf 97926681079912863791333380) (lf 1603340847750594596) (lf 3178821)) (node (lf 56628540137507) (lf 14832771277) (lf 7315693613) (lf 3506535))) (node (node (node (lf 647215) (lf 105563317338136) (lf 647215) (lf 647215)) (lf 532525) (lf 119311441666201) (lf 1711436585126035516)) (node (node (lf 6715326495144419672198) (lf 13087719478) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4362592287) (lf 6376087639) (lf 3522847)) (node (node (lf 106113677893777) (lf 14362992726) (lf 106113677893777) (lf 106113677893777)) (lf 127008023060679) (lf 61029808136231) (lf 3293515)) (node (lf 1384489) (lf 1958095) (lf 1135037413930598572) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333088032240467976) (lf 6510223433) (lf 909419)) (node (node (lf 1695889) (lf 13892780056) (lf 1695889) (lf 1695889)) (lf 532497) (lf 136903762026697) (lf 1153060609606910172)) (node (node (lf 18143619768329) (lf 117659958689846) (lf 18143619768329) (lf 18143619768329)) (lf 4228341791) (lf 123710025195679) (lf 3326241)) (node (node (lf 8264866511433774596240) (lf 15436734566) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 44535120453701) (lf 128108608413863) (lf 3244369))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (lf 102816082665643) (lf 14430150867) (lf 2056439)) (node (node (lf 936836693155217544) (lf 1278031) (lf 936836693155217544) (lf 936836693155217544)) (lf 12550824083) (lf 14832853203) (lf 141304157438144)) (node (node (lf 102814874558611) (lf 126456320278586) (lf 102814874558611) (lf 102814874558611)) (lf 35738356260897) (lf 141302345490593) (lf 3326251)) (node (node (lf 55528357404707) (lf 138553498501216) (lf 55528357404707) (lf 55528357404707)) (lf 647245) (lf 136904835670185) (lf 3359067))) (node (node (node (lf 22541666164741) (lf 12886007872) (lf 22541666164741) (lf 22541666164741)) (lf 95119165653132) (lf 14564368581) (lf 16577650871)) (node (node (lf 1286297) (lf 11274936360) (lf 1286297) (lf 1286297)) (lf 1107986125593821334) (lf 12839492374438441861196) (lf 3514795)) (node (node (lf 6375596055) (lf 13423370312) (lf 6375596055) (lf 6375596055)) (lf 1859779) (lf 7181459491) (lf 3244349)) (node (lf 11611185285) (lf 1053962173398220994) (lf 16040943787) (lf 3309923))) (node (node (node (lf 6198790635083801870468) (lf 15301927012) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452263) (lf 9076798002144061571222) (lf 16980599019)) (node (node (lf 47832446984211) (lf 13892943916) (lf 47832446984211) (lf 47832446984211)) (lf 68723570860077) (lf 8265136760400524181660) (lf 3375385)) (node (node (lf 35736342700049) (lf 16913031292) (lf 35736342700049) (lf 35736342700049)) (lf 125907571875973) (lf 130307766132933) (lf 3342663)) (node (lf 96218610196643) (lf 15906611405) (lf 68726792429613) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 127554691580068) (lf 101553310987325458780586000) (lf 7449960551)) (node (node (lf 1695903) (lf 125354526933016) (lf 1695903) (lf 1695903)) (lf 3691405347) (lf 123709622395033) (lf 140754468831452)) (node (node (lf 1261025489527685128) (lf 136351656640566) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115691405495) (lf 1843297) (lf 3227943)) (node (node (lf 2886000675) (lf 16913129596) (lf 2886000675) (lf 2886000675)) (lf 1477220814650114056) (lf 9076843046387410583718) (lf 3277139))) (node (node (node (lf 1613957) (lf 10201653272) (lf 1613957) (lf 1613957)) (lf 102816082649251) (lf 14430134419) (lf 2056419)) (node (node (lf 1237139) (lf 15033663584) (lf 1237139) (lf 1237139)) (lf 34638307680279) (lf 14967070875) (lf 3195139)) (node (node (lf 981886983952621714) (lf 13087801408) (lf 981886983952621714) (lf 981886983952621714)) (lf 17181450430) (lf 9445746397716005191888) (lf 3326257)) (node (node (lf 55528357404677) (lf 136354877866086) (lf 55528357404677) (lf 55528357404677)) (lf 876623) (lf 1117020815994978472) (lf 3211615))) (node (node (node (lf 40133852274697) (lf 13422362631) (lf 40133852274697) (lf 40133852274697)) (lf 129753983254668) (lf 47834326425623) (lf 3080313)) (node (node (lf 14295474309) (lf 123156577386536) (lf 14295474309) (lf 14295474309)) (lf 34638710399027) (lf 139103053766869) (lf 3178765)) (node (node (lf 12819112095) (lf 1695939) (lf 12819112095) (lf 12819112095)) (lf 42336097181701) (lf 15369789603) (lf 3350935)) (node (lf 8412490009117514285188) (lf 7315529805) (lf 7315742821) (lf 3457381))) (node (node (node (lf 95118293049477) (lf 16912449543) (lf 95118293049477) (lf 95118293049477)) (lf 4362461225) (lf 123709622509781) (lf 16846119099)) (node (node (lf 100615582834835) (lf 125355869110316) (lf 100615582834835) (lf 100615582834835)) (lf 1423205656064114732) (lf 9298167940976408625308) (lf 3490073)) (node (node (lf 10625612834976808763408) (lf 125357748158536) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 8412634141899923931268) (lf 1044961022799544484) (lf 3457353)) (node (lf 127005875314855) (lf 663631) (lf 130307900350637) (lf 3441009)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (lf 127554691563656) (lf 1008921229322190992) (lf 909421)) (node (node (lf 2214731785) (lf 11275567144) (lf 2214731785) (lf 2214731785)) (lf 1499315) (lf 8265118743802991411352) (lf 25636356158)) (node (node (lf 119307280507017) (lf 13087752250) (lf 119307280507017) (lf 119307280507017)) (lf 106115691372703) (lf 1585320401457348688) (lf 3375401)) (node (node (lf 12013838499) (lf 126458065109076) (lf 12013838499) (lf 12013838499)) (lf 128106595147913) (lf 128108608659657) (lf 3473749))) (node (node (node (lf 188423) (lf 11275395112) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 51132995625029) (lf 1859763)) (node (node (lf 14161207443) (lf 16912711804) (lf 14161207443) (lf 14161207443)) (lf 1396149973036711958) (lf 53332555817045) (lf 3260675)) (node (node (lf 990879889489084556) (lf 116561118134336) (lf 990879889489084556) (lf 990879889489084556)) (lf 1597507) (lf 9445746397715736690848) (lf 3473719)) (node (lf 11611185315) (lf 1679555) (lf 7449960547) (lf 3375457))) (node (node (node (lf 79791760605864921497911300) (lf 1105999) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468971) (lf 1540278906820018198) (lf 141303956300009)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 11584834533905444192282) (lf 123709890928797) (lf 3260687)) (node (node (lf 14966579355) (lf 14362894422) (lf 14966579355) (lf 14966579355)) (lf 55531042086981) (lf 1876069) (lf 3506497)) (node (lf 30239724216359) (lf 6241755149) (lf 59930565189677) (lf 3408231))) (node (node (node (lf 647185) (lf 94568200896536) (lf 647185) (lf 647185)) (lf 3020234769) (lf 136904298930391) (lf 208915598770268)) (node (node (lf 118209782161559) (lf 102266795671606) (lf 118209782161559) (lf 118209782161559)) (lf 4362592315) (lf 6510338135) (lf 3277083)) (node (node (lf 106113677910169) (lf 14227767375) (lf 106113677910169) (lf 106113677910169)) (lf 98530627489893313900199942) (lf 61029808365639) (lf 3195211)) (node (lf 6715398561535624495238) (lf 1712335) (lf 130307497500845) (lf 3391859)))) (node (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (lf 58827831877675) (lf 5704933395) (lf 811091)) (node (node (lf 5436088337) (lf 12886179904) (lf 5436088337) (lf 5436088337)) (lf 12550856883) (lf 6376104027) (lf 141304224555201)) (node (node (lf 32437673615379) (lf 116560715481146) (lf 32437673615379) (lf 32437673615379)) (lf 864796144030826654) (lf 1585320401323032608) (lf 3162411)) (node (node (lf 8338730055520019054755) (lf 125358687682646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8560226109437932765320) (lf 128108608430249) (lf 3424599))) (node (node (node (lf 1237127) (lf 12214919222) (lf 1237127) (lf 1237127)) (lf 7315365933) (lf 1531274456545771588) (lf 16712130775)) (node (node (lf 1286291) (lf 105564391079976) (lf 1286291) (lf 1286291)) (lf 135802505322647) (lf 68725987057749) (lf 3350935)) (node (node (lf 6375612447) (lf 126456722931776) (lf 6375612447) (lf 6375612447)) (lf 811075) (lf 7181475939) (lf 3391803)) (node (lf 125905692598437) (lf 1925327) (lf 15906726115) (lf 3490145))) (node (node (node (lf 92919001391241) (lf 14362001415) (lf 92919001391241) (lf 92919001391241)) (lf 11745452199) (lf 122610110881943) (lf 140754200477928)) (node (node (lf 30238650343447) (lf 11543273516) (lf 30238650343447) (lf 30238650343447)) (lf 1126004372998013082) (lf 139103053717709) (lf 3211543)) (node (node (lf 1318945) (lf 15436636262) (lf 1318945) (lf 1318945)) (lf 117111747322053) (lf 1603336999258325028) (lf 3195205)) (node (lf 56628540203047) (lf 15906513101) (lf 8389501005) (lf 3539303))) (node (node (node (lf 9961593105864873607174) (lf 10201096216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 368657) (lf 136903762043033) (lf 1711436585126035516)) (node (node (lf 7895918115861830975622) (lf 109963377180726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638576148527) (lf 6376087583) (lf 3178785)) (node (node (lf 123708011454621) (lf 15034081376) (lf 123708011454621) (lf 123708011454621)) (lf 7896134315035445444742) (lf 1612349146651181126) (lf 3342667)) (node (lf 2751782949) (lf 1712209) (lf 1067481769849749676) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d8e1a98b630b0615fc0ee860513a52d8e2a1854513a52d8625f843a96bf12343324b5d81be036c4ee4b5b83a20b1a593c351164d2d66203839296af035c5aac4f108d92d4e3508b5188ee19825a7c1f314752d360f48a3a9697038c15b4b498b4615ba395c2890e5601fa5a3c7cf0ab52a3e33b87cf951e1f3a378c5d90cf11bae40286ea8d931b2437846d38da601fa5a2c375168714f42bf412f82ae04ba5a0c59b0cb91e0e03f8783101a1b4259fc9ed0ca52cf63ff8652967707bc1614b3984ca0c8259bc64d138e2b6a59ac6270e352cce0c98a3a93c718cc3138015015e278c163826505891ac6088810b009a1ac238dc69d0cbd0f761ef83dd0d1d1b16362871a966318cc1544b2f8c662a721f2c3e50ae11e4e203851e8d831b041a88792965b03e416347798ef20eca3c9c7930f962c5a502ca050f252cae25a868e965306841544b278a7a156a592c0f708d12c8e2d38b218926198a58fc51302152c761a88562963705ac0854afd816a2bf258cc53d0bba157258bc55f162b187c21e4b1386a227f2588c35108812c3e07b82c4961b11fc3304b0b86921102584c5a10cb92c1e0298110960b12443304b038d3a1a3a580c5990ad91dee3d586b987661ae43bd4aff80e2093a358c28d01b6037c00386af0d621b4c03f81d705fe0ad257ec153025d2bde029865515ee043257dc65502162bde40486ef8f821bba1b3c3670add2b7656e81c515ed2be614b82c695ef084c2b6856f07c6009c1b64af5880e0e42579c0f7058d2bc62a5864306fa165c2c74ad58c7a166c56a4aef83b60ad2559c303156619e2576c03700720ae2221c44306d92bae0ed82068f3720843cd4ae9816212ac0964ae785320aa23a6c6d70fd21d32572c5d913992b8e0e2821295c30da42254adf8a960d8c2cb856e95bb07141b5856e8eeb03cc04945c5819622aa1b2c5c50c75016e02d836507411ab6356877507652b6e29e855c95b30e0c2cf837e95af16f4308826904c60b6a56ac37d152e18d42c74ad38b6616dc2ad4ad182ae12bc2854acf88361152566c53d0b011e56402879495970c0c15b4319844e0c62564c0c7112d10fe20e84bb087d2b1e304861c958b18bc3464ac38c8e0b12560c37d08d92afe4448abd81a221ca3bbc77707650c6618c82da95770b8c49546bf8dca0ecc35f877e94ff0c4453f4ab989ee1a5a55bc5a715552ad644b80c710e92ace34b8ab1903e2042520c4bf0a3d1f5652087d4955f0c3c1624aad8c82198a555c4930cc92a6e0218a9a95530724553c5f50ad92a960db82a89547152c2b746c38d86200c3264aa187c60f843434a9f83de084a54ec1c305510e8e53c83a107460d8420b4a9b9526198a54cc7cf0d8b193c3628806952f0df43218468952b179c33c49e993d2160a549c63d0c7e0e0a544ca8914d92a4631382dc951f1fcc40c4a8d86c615ba545c1e905420b1a544c3a307420d7c20b4a878a7a157a542c1830922046a541c01b15030d041a183a094ff0c4c0494a7b8f9e1fcc3cb41ed83da29ec18a8a7d8c5a0b2253dc315058129e61fb83f9074529de2498a56938f271c3e547ed8fda29d640a87ca94e729743284a7183660aa2537c29b055129b61d183a107b60dc2535c51f14d31b0c3dd49fd883610f23acc75913fa193a533c37d0b1d1b7e36f86f3901e1bca51bca370f2529960de820c94c717d43444a618b42198a390c80f0e41297e21e8a5d93aa200252dc1bd11dd254e4a9801a94b31a6c3324a578d3a199252ac85d12f2024a4e1c94710a2270a3e6c8050f99245e48b884300351c8e3f4872294a7124c23e89a28e231fa43884a518c821982527c63d0b2a1972526c5a30cc9292e3498a49903e1eda523c6370add29164f28716948718fc2398660948320843f54a3f86061a5a398c73110421b9a51ec07f07661b4c407877694770b0c163815901fd28e631e85950cbd1efe3e087be9027204c51bc8150f7128d62138468946727d43f64a318d2628be40f87ea94331d6450c86968fb320143ec473b8d921cea516c7c9103f208440f4a2b8fb228a64028824944f0a5c1624a258cd618ea511c805100528862a585990b15287e4f387fe943b054c05a80fc943713c43494a198d9220aa50bc8250e6b201439a4a15852e07bc161858f0b2215441348610942702fc4524a11904a283e402879e941b05542594a0b8b9a1a22504c1db0b01281e2138462940b205437447f58fea1892365c07f00ae1b4440686ca9407160431082b8940312d433b49ff8ece1b6e03f86bf0db507ee0cd81fa93fb1b2440549fb88fe25b23ccc16b06511b1e363879893f305ac4fc49f793ee0ca24fcc3290cf627de3a989f5902a204a4f9c48b0cc127c644189ef818e22924f6c9e50ffd27ae071810c93d31f244f3c8210fa92796410873093c7006c0fc89e1815e0b1a4efc00b002a073a4eec00700fe1abc40786d28d6b001c359c6b50d65276e3f987ce93b31b243ac49d788da035c15b49d5902a1e4a4e9c00707661acc3fe877893a3106c3298801139f1b043c9843a8d7b001c35f86bc939b19e44e5c64f1393204c4e3c81510011cae368880d0e5527160de82a8938706cc0e0801a93832464492891f06a210e24dfc195046a0f0e1e1801a937b076c2c089bb8c420ad24dcc0e308ad26de0ef860b0b0126d622a8623056d) (ReplayFast.packedGroup 6 0x74c0d1820695030fc44ff837a942b13c434b49e391320b8c44e49678b2a152c4b1c56f0ada257e1f1836c92bb1a7419a49598d16189c3304957851a075c15a4953918e23044ee494f84e6174451e494d866e1eb44ee4947861e0cb2114c29f05820b14313864505b608a40fc492f88ca119c321838091fb0a9c15283c091c319bc42682dc918714fc3fa48a38c5a2a42212c4f509ee1dfc35c84250d7a22062a087f490bb12ac337885d10c70a94170485d8cde0f0442682a705c116362c686290b21213609583c09093005c4024833844e08a43d980929043005c3f343a387462a0240ac6451429203e00889e2901b0fe454d401b90c6006a3fbc8710fed1fce41787f28fe321b43f847e9907e1fa23f3c8470fcd201642e89528fcb21843f247e390d21f8a3f0c8330fc11f6e43387da8f8f20dc3e347c590761f123e0c8510f81110e01784428ffb0fe456c43c790b20f1a3d6c8570f591d3e019874e8687010c1a1433790960cda3fdc26916c51fe61fc8a9283f701040fd438387f20e0a1bfc3f906fd0e061fc83808f6721643d9437b87e20dea1bcc3f106f10dde1f8837686f70cec1bd437986760de21bbc33b06ed0f1e42683c6803300641e3400f801e0f1a00bc017078d006e4ac801a8fef259c00d47f39102006a3f8c96300351fa647e801a8fcf24bc00d47e592ae006a3f1c95f00351f86451801a8fb7257400d47c79186006a3e2c8e100351f064a3801a8f67253c00d47ad929a006a3a7c84900350f061e0801a86870d0c00d4337866e006a1a2c34500350ede1db801a86830d0400d4347868e006a397c74f0e5d1c9e3a787268e2b1d3c38a47078e9e1c1a37cc74f0df11b963a786e487671ecc1d9407f8f6601fa003c7b3000d1c163d987048f171ecc3c546b78fd21ada3c4c7e90f111b663fe86d88e1f1ff438747098ffa1c22370c7fd0dc11d963fe87648eef203c3bb46af901e1aba3afc80f0ebd1d1640787448da32034368471f901a1c7a3adc80d0f59052e3ad814a8e3b1d6c38e47298eb61ca23c0c8050f011db6402876c8efb20543be46dd902a1b7239fc8150e7d02b63e080ac8f471f043d147718f821dc237dc7f30df50f663f983d88f4f1fcc3f8478f8fe61f6a3b7c7f30edd1bf641086fc8947208425146d590421b52312c7fb0c491e063fc86248efb1fdc31245bb8fca16ea37ec7e10b751bee3f385ba8dbb1f8c2dd45498f8e152236cc7c50a91128e3d384a2884b1e3c21243d98f020f621d9c77d0765052e37e814a8dab1bec0a540ad8dba02b203fc6d900fd1b46368807e8d771b5403f40078d76001a35bc6b7000d2d8e2de861095130d2c5b14a8195022a224f1c01713c52d7601b8b5c95bb003c56e4ad787fa2b5a536ca8114d91b2e01a86ca95370d0c54d44438682110a56ac47b15a9016e244805a95b30d0c56c4319853e0c62565c28d1595079601c81e483c300e40f041e38072078a212c33d0849152619f854886bb0ce41ae450387e6140a1adc33906b5015e01a805680ab00d402a437b80760dea1bcc03b06f10dde01d8376881f0fbc20740ed806e03b2075c03701d5289e3208a26979b0a6c5524a9386862a4a1b6c34106d9019e01e806680d300f4034441787ee105a20ac3f7082903fe01f80fe820700fc08140fd807e03f20fdc25f03f507e602081f883ef01040fb450b87f6142a219c34508650dbe1a0836e8c230ff4308461387fa184a2aac3470aa914361fd850c87070d0c1c1437f86860dfa1c0c3430701040601f810096f300f45bc40a3807a028a574c13115d12b461fd8ad0943b00fc50e4bcb8c122b325e4c64306fa16225e3c41b01c611525b2c37d16c916ce2d9869285bf0b7c03f46d78d2a09c43498149050a0c3636b830c8d5f1abc0034a2986a20e3a401c80314521a525e2c61d0c0e0a1451e422b845609225e1c4bf17612f0640389db0ac51d063ad87408e7b208439e4bbf81f20b123fac8210fe92ef611482da8deb19b416d46b38246001c35986f49777207c3ff4bb989e2118a5dbc123000a08925dac64701f60b121f4c3e707d2092a5c4c91d17112ece14f866d045a0b6a5d8c64f1393272433b47cb902a1f2c2b14baf8a0213f451e4ba7974e01fa5d6c517070e114a5d5c54b0c86164a5d4c07f02de2e9e368880d0dfd020e0428083064111ae304858488cb1194315846a8e9b07440ed8af111e11b5e3a6807e85bf1fa436b42d985be18cc16c4ba58c061642254c4a909560b725d1c92309ee24821b8c34106e1297620d8a5d0ca12e8620d843a973f07441074b9d87fa0fe42c84b9b82f6060c2744b9985e62e5e3018694972b180c50d4317862e0c540494b9381ee046a5c8c79b0ffd2e3e4e5867e814f017c0534b8d8836115a277c54b0b1113a627783b909d12b8e02e8ae29717272c33d4b899086024a5c3c06304292e1621084f308a51aae40686ab000d1d863fe87609707035c22b4b8181b60432366c7fd0d99297652e843896ff0dd45bec38b08a62dee3cd876894d314643cfca690f3d0466234846b085a142a051c0a3004a04640334b798146009408c806896ef279c408477f8efe0eca5bac6a70cc12dce2e6868c96e318ac2254b6f88120e425b6c6350b2529ae203865514d6200a5b5c7bb0a3d2da620d8351087a29ec2ad4b678c5a0aa25b2c0650741)) (q (ReplayFast.packedGroup 6 0x186434c4ca18b9e14fc2ae4c9f883a12dc21d4c9d860e1a5a64dc3610b2e15aa64cc11d09e212ca64bc2690c21325633385ed0d1930b660e88b480531cfc0148c2d120921260078848985b32546168afc992b1a74649c283126d32462cd853d124d323e64588d8991b23fc645c6410cbd30a649a8c289913164c4c3493b927611dc49c4bdd801e2f72643c037006a043207dc0fb08d132161b986030b11320e17d82fd0d75320653a876a98ff1e5c4ed855e97ff2754588402980521cfc1418c7f17fe2bf6320865f052e1a3c3458c610cce19a42b4802d0bfe073c1f58015032603541638afd026d31fe4ae88f89667190432f829710862f845994c7d85ee2ae263dc1ab0ab931e60e88c7785860b1c0ac8c75815e03fa604c8e318122292639c9030032003c00b87e898db18fc60c4c4f8506244a613c41b163611543cd86e680531a7439f8c4f050623e45e88641052e00a449f8609184e24e427b869310521e8c56780d7058a0b1c13281f903263182613c69d127e309c49e8609052e190434e8c61034200b46368bb705e6289c16180f903261f9a636c53d0c821a6c34e8823104e275453a878f162e15742bf858106a217341b981d112621a34163847b0c6219a407dc0fb0a16118a613c69d0c82318414b81bb039a1f9c07c8c6c80530a5c5e886410d3a309c49c802915720bcc51382c303e6318401680af0fcd00a65e884f7052e190434e88290f462b3c06b82c5058e099418e81f302aa227c09b8c61005231c605f87e6984f318c320869d188e309c0298930984f2f4434e8641188e24c42038c27127a0d44637c3930ed6275453a8b16984f1a7463081c9184d31b616282c704ca07e2635c54b0b2a15b2634c1cd06cd319e00a800d01a931962d0847b0cc5301e45780cd180d318e0d08c609427284c3e04c61852e0aa262fc1c9055131762c4858f18b7099c3084c5986fa152c578858904ce18440fb85bd032615b262bc6931422114a62ac3510abd314e25b84bd0efd313e6278c5296671a3c154802d0ad2073c00a8b32880310242008c3298a709e41418bff10ed31460c982a8989f1a74626c28310f9312e1a884070ee21b1c1c58b11162e0dec25b84bd0f921d8c40f86950c0e1dda624c3730715311e23d8c0b8b36198a5dbc6090d292a8e0db81c7181621ca39fc2830e7e266c44a892b15462eda622c6bb18871d941bc4c4183b630fe29e8582961311ec5844c11897a30ca5eac69714222f1a5dbc33512852b563b68824954726cc13c89430d42269c181828d131a21bc47a8bb716962bbc56582b5134a26c406b81d115aa25d40298aa3080e0e4c3b4876b0ede207c4ea8c110d2e144c2204bb7851a0c0c61187390e6a1bbc4128c310d2e13ec368807f05be1d0c39286f705e22eda39fc2830e7e2f544944bdf801e2f7a39fc73f186930f6334868a987709e44794bd3801e2f4a5f4c98b17d130e64c588f317d32fe45f44c3780fe0b7c39286f7044a048c16b4c3584f2307a619c4f509f628f2618c04d02d204425b6cb6d08d9307e60f88f298430444085804d16b91cfe141873f184130be0238206985b25e45eccbf917b12fd60078bf49857107c21d473f92ba1cfc6134c298032005c00787e6984f09e446e4c118dda2c1a3b9c71d0ee51cfe181823917fe1a7439f893697ff0cd4410c68b0cd21a3c2fc85f1126a2fe400c88208e7f1a745e88c2918560a346118933125a211439f8b4b15de2b2c15a8939127e035c0e88ad512620a140298acb01be2a04608473f851a1ccc39c8735184e1cfc37788250dee0b5434b814309422ffa615c28d184624cc422816302d20b7c03f86db0dee1c943b38bb716962bbc56582b512720dec49f80d701b6041c0e88ad512622bd43b4873d103e0b5434b84a102452ede39987350e7e209416a82d30d2e1a5425085b9176d30a6146869d18462f444998845184a0bc41468c23126624b442287470e921d946138b4b15de2b2c15a893906f624fc06b80db03a2074c35a8ad5008e24c4608c11118222bd2613c7390e6a1efc41286970d2a13ec27a860705be1ae420684bd0a3d30960b1816905e21d143694c2383ae183415a8a170d2930864ae887c983f22d45e68c1d819a02fc3f84be1923a2f8260bcc1704ea23d260dc5dd163930662cd847b0cb92a8e1a48351135a16540e48aa2982f22dc06680bf179a1fda60ac29b0fed304e191850f0d4d30463b786ec981f0d2c1c94c0d817e1fda5f0cbf917c1302e05f87f297cb2fe45f24c09979a02fc3e04c07979a02fc00d4c05979a300e05f88049803035c5654bff8246036c0854bfd880a28f25fdc5b9000e1c941124bf98d161a3c33386690bf2003a5fbc63d16812fd600b80190f892fce3aa86eb160d2fc613a88768dbf02ac09186df01d52fbe1be85890c6a118a5f6c7390dde04325f5c27511d12fa6345868f0cce19a42fc8bd297cf0c0c1468acb16d60ad25f2c68b0d1e199c33485f917c7006400b87f297c31a2c34786670cd217e45efc019002e245a5eec019002e1f825edc05315e92f66345868f0cce19a42fc8849803221225b5c1d716d52f5e3d8850297ab244c4ae892a92af0bfc4ab4bd38032005c3f84bd18d3a1a6c49d4bcf916e1a7444f4b6b83a62d725b1c10d0e622b2a56cc35308812a6e39c87a308ad2a4e3758b6a9523) (ReplayFast.packedGroup 6 0x1a5466785030c0e106c6134821904233b267bc6550ffe207c65e880b0d923354661899d100227545628a750ebe09e40b5851519e3208446e4ced84f20a0c46e428180520a046764cef86160c243694ced90f60a0c489869f1246194440089d5193e202c3648c3110121efc53a87ff103e246c4208cef04e233c43468ced0da613ec0b18ca299e3246c48a8841123a33c2676c27911b6246c48a85cd19da17d447b8925052e2ca465c4cf589f61a5a679c1a50ab933c633386690d2a1a5c5ef8607079230ca677cc35122533b613c88db04e2246c48a85cd0bea249465c81a5035a08145ae810c99d7236c44e8bcd19d302fc5f1c0cd122d1bfe0b38110850300a414082830dfd223644386670cd22f8a37fc87d0d3e223432687ff103e32fc65e88090f7e200453a8885105a21fc4398ce70d2e1a5430382850c321b4461986ff097a05bc28f4ce785e60c0c43c82970552338c0d081b70376064c43b888f0586177456d864511212bfe0db8aff003133960c48ce3817e03343f94ce199820a3447d4cdf896e146266ec5450b05336e01b8035021d0a06140802899a31bbc6684cd9879a0f2c2204cd19012193a361c6c30f75332e1a283470c7522063bf86ad0d7a1d74149888106b933261f783f30a3931661e98440984f1ea43bb4909880a12f428b42818ca21ffc4058801103e1b244ea8c8719aa2b14484832305ee1a5c34a8281199e309a3d4c43b07a210f2263cccf0da20b7c3d487b10a06106c4fe843b07a2131a613ccc30c9632f430386a90da60b7c2878cd0921324244cec65110161b24026809d02211c36357870c8b6f327c562881f198610ec3fa84bd0a261ddc2db86929213194440089d5158a1ffc40f880b0d9233546438cc314ea279465e86d3184e336457d8b07022201140238be712120a4c14a86ae9213242416f86e30da21d743698ac50c9626743548ccb01da1abc4e889fd18b23322665c93101ae2b14002841f01ba332c21e87f512720d2429e8475127e0df41ce852508c9267614b8ac50d3e0aa4016899d003602fc457499d81ae06240c986af058e0374323899c99b319443ff881f10161b2466a8cc3190e32f46624ccd999e140a659c2f3176d31665628cb30a8210743fa4c278ca21ffc40f8cbd10022754562880b0d9233546618a750c96143c3af85150d512b1619e833908791d7e0888047160e321c368875d0da627946668be70ebe274456289fc8a2b194440089d5193e202c3648c870ffe207c66a8cc3197a1b4c37986d10e86201c3d3873d0a2a188c20f827902460bc416a83030ca2202c3648c870ffe207c66a8cc3197a1b443a188070f4e20044ea8c9f0da6145419e827905e21cf431186f3083e106c16f86e301da04340238cd9184d16ce321859718b1145664f8cc3087610f425e85150a260ce45e285b30eed33660028123186a0b5266bc5f50d19242647c869f121133566638c9d0215334e0b08147021533463bb87b10a0627441e889fc999f107424f843a999b327c65944a3883a12dc27a84a28d6712843594c9d828e3272665c6d10da61d74357841f087610f4664c3d106b9331e09e813f0d2d33165d381728d6702ac3594cc387ea0fcc3494cc1867a0cfc3fa4c27993e1b4c357841f087612f428987770c0e1a4a3afc10b0222327c61880470da60b7c3af8cb30dc6309c0764cbf89f6327265ec3051977183434a4cb39966188c1498295087a0d643574cb3997632846598b16997706940d686af083e1fd42ac843c997332842b18cb386ae1dda613c41f087610f4562c4bd06b909465628570805300a445e88d711aa094465988bb184e21d465c868f0d16199c3348c0d0bf222e417182f4997305ac46788970d1e1a2c3338669181a0f741f585390a6a04dc23b81570a1930364648c0c96a318fc5a84cb392ba22fa613c8750d3a1a6c45f88cf02d6309a656c6030b1531f656587311635309e44b82f505c62bf645c8bcd15fa0a74608c0cd0f8d2bf615481c719591c4607184f7184d0bd617a828d06521d444f2873d103e2b2c15a82d305aa1cfc34b869501b6037c12d818f0942048c0f187110ded0946465887504a2225c4648afd179a2fe46564251852e22f434e869b117e233c63e8251118a1a7445f869b119e05ac63e8cb7052e20d465c88d1182232ca65cc27d18be22e2625c0bf112d304630f8623080e0bdc0b588c1106a231c1a88c4b0e7e20ac41188290e82275453a87bf05a62c442ad851d050e09cc2da8c1098970d4430f82f71182231c15481a10abe312c3e84cb785c6318445c8897005a02fc5e687c6996b09f445c4cb3880e0d4421e87910f2e275440f876f0f721cfc1c5851d050e09cc658c4fb1501094646688bd117e190415588c1118e0e146238c6511a6234439f86090a7a208c4138a750f1e15fc2c0837703a21d9c3b282c3058e1c540ac831d04a207840c8818b0efa1574650841d195f176c3bc4c7d852e190420d8c7d09ee20a43d1845501ae0b1c44b8c61032600b4656c0bf0f8d30360078019002e1f1a39fc2f7176d00a639f802918192fce0b58bf306513036606891099570bcc34a4c0d84f23032605c48d1815303663088f5116e071c0db8c0c98df101c6374ca981ae0bcc5134ca7815e28ea61ac2f3065900a60148c34994b1824349478b881e1e2c3894ca38a3a))) (q (q (ReplayFast.packedGroup 6 0xb9c68f89050c9e1ffc4f2828d12ee254442d877b1a1e0c0c15a81d30d61343e327880113ea19dc40586c90ffe27941468c3109820bfe25c82ff1a4604423bdc81f06061c86303869485a30b9c2ec8d270c9e1ffc400881f14ea33cc16886b0898b1dec26246b18ffe207c65e880b0d921cf44f2897710b633ec687897712a2216c57d811101ae011c02686b10da6241439086af052e089414a80ab01ba0b5c4c882f315850b4629f86070dba0b4434a4d278c9619cc3514d2382c63432056c655100227d469480ad15ca19e433d85d1097e12ec32a87ff103e348c32a880b0d92321c40089d50ffe207c39e89e5160e2bec0888cc30dcb011c562877f0d5a1b943ae835d087a27f4311841f05fe03b40a2830182820b5217fc04d008e267418082ff1479345e4578d15817e033400d4d07809a0432680c655100227d433b84bb100e1e9c67f89d5158a34a468040d990121efc689880113aa202c3648c311a0e058c68a40ad815a036468b8d269a53130c2ef86769a4f19543ff881f1a47330c1428d230ca9349609e813905ad348e40586c9190e34861388cfb1989347e14b8d1d8552346e0e681c9037634663e280bf1131345e32a880113ea12fc0b181690cee177c2e88d1590121efc689880113aa342440586c9190e327c6864d1387de0fcc28b4d0d84e228f206cc5570caa20044ea880b0d921ffc40f80d90bbe174433a8d0c9a230a743f44d0d9a1210ec682841d0eba330c3564d09867a0ce421c4d07958a327c68340d98caa20044fa89d50cee12fc25d84c3158a195440387a719fe3402056c655100e1e9c40089f513aa1ffc40f80d9015a34242ef85d10cea342c43289810caa1ffc40f8d0d197a331c687c285198934360b1816904e21452684c86512b6260433b84bf0976130c65e8cc7198a027c5e240ad8caa201c3d3880113ea176433b84bf0976130c67f80ac9a072bb441e40ad8caa200453a89d510161b2440487ff190e2b141388285198a04ec09c8af7021a011c102855d1942158c310861f015a220206cc6551002275440586c901b2340c2ef85d10cea3424685c41d087534264ad89811a0f1ab43ae8d05960e0444220804706b9340e06c895b1302195440089f50cee12fc25d84c31a0319543ff881f197a202c3648cdb100e1e9c583811119f601343c18bc481b3195440387a7100227d42ec86770976130c06c8cff87de0fd430e40d98caa200440586c919b6275456280d899e7150467946a58c9619cc3524cf98b9a19d465acb0b0ae1036632a880114ea202c36487ff160e0444023804d04e208142ae8ca10ac6187c51e80d911012bfe325867315fd1d7e2a585970ad91bfe6438ac5147914564c0895b10ca28f2014c029050222f432a851511ae1bfc45f87ff103e32f44608835118e1a2c34786670cd230341e483dd0bf222e43af86970d2a13c43038535119e09fc61946ff8d1e1a2c3338669181a17e465a4515919621d446b86ff117e1a7c46786551002275464f880b0d92145467c8169009e044267cc4070caa1ffc40f8cbf197a20243b8880114ea279441a88c70da633fc44b8cf911760c0c56580e3176e041c540839099ff19543ff881f197e32f441a88c70da6101c40487bf100229d44608a6b0a3a12f461988970c0e33e434a83031175145632a880b0d9214542dbc1690132044228ac8c50caa20044ea8c9f0ffe207c65f8cbd14ea202c36489e5106a231c3698515112e33e445d828d06062b2c07185b7176e1a5c06b88cd0832234c2788ac18c862b0267cc8c1118e0a5c15480bf019a06843e38c250376234228accbd0d761c3c088810b0d961454001828d06060ad45db81e28dff21d419186551002275440586c90ffe207c41a88c70c9632f417b8cfb0d521a5c28784c701321bfa5ecc6050afd145635d86cb0dc2000400f89fd01d90a065ec8029050224ac1418514933b0ad45b582b68a2b22544cd865510161b243ff881f0a2a0c1c64e8cbf198e1a5c4d3810f09e214040298533134a11d44ba4515931a21bc32a87ff103e32f44ce82df0f621b4c4a1880113aa145467c875f85e60cc228ac6550ffe207c65e898d133a250c4008a7513aa202c36489650a2a1d7a67ec1670d75301606687f697b300a4140889513362f644a18655100227543ff881f125626344378271050a301467d82df0da61ec461a8cf899f7202c36487ff103e335265cc301056d30966508cb90bb61dda602c64b0d47143c35140d981b22bea5ecc0290502192c57fc3230d491e0e3c1840e8667180c2e54017931e006400780170fed0a06014828111120ccc4bc8bd910910cce48f833315fd2f960e38c0495ff212434686670cd222ac4bc80bf019a2bfc4024333866626542fa884886670ccc424c27911d10cce32788070f4e20243df880114ea1ffc40f873d13ca17344bb895110b608e42fc85f1197a0a0c49b869f132632fc199849d050a1b4c36d8721109232842ae85630efe18842a083d1080a089428b861d0a3e1a4461282d2909325dc4a881a1035a2f9c6308904866725e4424428185020ccc4438be504f221da446c6690cce221c007888c86670a04014833317c233de13c88da90432e8c22943338caa1ffc40f8cc310161b2466a8c87197a267436d87b50da620044ea8cf719f20bcc17b8333104133e65628cc30d2e) (ReplayFast.packedGroup 6 0x2f1a6b2c19b0469358e1a8853d06ea2da44fe87910f2e279c3b7857f0c2a0e2a6b0c1bd15cd357e01680d49abb0a5c1614aaf853e2aba6adc3770eca1de26acc5810afe07644ff83769aaf053407e4d558f1e1cda3bac02f06dd175e18b82c3058a07d43ba435d8bae0d726a9c4210846274a6a8c2a105460d0206ec0e101ba27726a7c28f05221aba534ca69178d35362e685e10bb2236c4928d4b98be072431b829d053615c401789169a9323dc6a3c0e3140928be3498a2f0c39195e42088430cae196c3508923097e351448c80531a0a101c4928595124e0e043048a4b09e22e8c27b8463196218e42f08c5f11b535162d0859b124a249c2ec853d0cee204440b89e70f9a300e601855c96f714cc29c84f107fe114c5bd83909a871bac3dd4ceb85d233aa6a0cc61036e33a25f2cbe518c134fe4ed88190cf134f627b86929a7719e4519861c990b1e6c40f8453190a1a4a69cc441193e0d2c51e4c7b8bce31ea69bc8170f2a343a69ac63d0b1e1624133c26703ed34ce31f84770cb9281621e8a050219301e1a886f98ab6187c21c45b5980e23b2055c2d501560b4c16a85b502461be43bf4b5f8b422d7a0acc63f08da118c07e865b02b20cc2698c7a30e712d4e3208b529497292c28b4a478392291c62f4d2f839a1f12632c63f18c91a9645980cd0d4934b644d80cd0fd134ae06687c09a4f03e42178a968dcb12fc37286769a4b1dbc3cb4d23881a05a45204d058bb2014c1a88d049a1f106c5b04a1786060a3455c8a17169532c62038677102e206440d876d0f4e1efc57a861d0a2e09c414286091961324e25f8677102e1e543e68c929a0b12fc203867707261db440b4c7198c200b40db8c70992731840d0855d0c3e2d82601c60903fe160258ac5d906a219e440b89f98f2a1f344c2cb150ab51f8e25f89f88ebb0a341818aef142e2eda1ccc535073214ca392c1bb19d110c6218829d0c751c064fa867a8dcb205c3ca84408d632eec32846ad93aa27f2352c8b3017e1f8a056c5e10cf1000e056833500050d7629f8c7a8007313c0568003066a3132168cbbb0d2d04ee09d81470a31000e05683350006324a149c0cd180504e614985410ef9000e01482d100061a9206cc295083e1df2001c5df0bc217642e885cd0646195440089d510161b243ff89e70e7a2b1409c80d908761104311841d06920d74142800286bb23944c08985039215c2001c4410eee0ecc35687010e4a1d74682817300f21ac4692835d0006089209cc655100227542ef85d90ba20c8c40586c90ffe207c39e89e50cea12fc25d8cc3050a2b1464387770dca343c380843d02e6188c09e813905a9343e56287770e02321c3728d0f008e05cc690c13b0219343e5628c870eee1ab437287010eba05cc358835c9a0314fc2ad4cfb851a037c65c46b195ee04ec58346a58caa201c3d38cff100227d433b84bf0646202c3648c870d490b4601482d10d611b96088810b160e1b924c2c3f507e214ec2a5857f13091eb605f80cd0f59339e3bc85410d690bfe41888a114790b4632a880113ea275414185d90bc224f446e82d10cf60bfc44f42d18506211449689330bbe174425f84bb05a11ac60148655100227d433c82e50cee12fc42289330d4b34041428d20815b02b443d891f00521ac43524be3897e2e2a358c6b117c6195440089f50cf617842ec89250bbe174432a880b0d921ffc40f891b122a210425d8d1f11ee32d41428ce58eee33bc65d8a3c996b331c06f810a8d632f8c32a880113aa17642f086b112492f8e32a880113ea19e432a880113ea19dc32a8be3124a1ffc40f84bb098609e4191891b122a21041758d1f0e921d1447b86b90c0e1a541428cee97c720044fa8677100229d467983231236245425d84c304f20bac3a487230d7214fc303827104461b7257fc7790eca28f428083768d63236c44e81c90d6233a2352c6a500511c9e322855303e6162a08fc2a9053a0a6c5f140ad805202b4444811f0ca91c5653a89d506b206b458b411f900227d453a87ff103e1cf4442887f1a52047c33c867b0bc217642e884bb111e21cc3bf87271a3e21e46718cbd19ce0a340c4822505a5047e40089d505ce21dc439811f0b9a19d42ec888f039232d42a78ce2823f2bfc43982e719ca047a0f2c28d0ef5047e442887f100227d4694867709761dfc39387ff103e32f411287150eee20b408f86bd03ca201c3d38885105a21fc67d41e58ffe207c65e880113aa202c38e873d13ca0c1c64e8697176e2b2c0a181e505ae188c21e8023003e081a08fc80113ea34a433b84bb0ffe207c65e877f0e4e1ddc40387a70e7a0014112811f19f72f1405086d2823f0a54183811f05ad2bfe439880114ea1ffc40f860719ce1a52168c28505a1254618186948ef70c0c16b46b18a9e33e217fc1c9017e033467c854f0fcd0b463bb87af0efe1c1c32a8cfb1002275440586c90ffe207c37f8173060a2c1c57d81110d2e011c281841b13fa037444040ad80522bfc05682d10caa20044fa86790bc217644ca85d10bbe19ec40586c90ffe207c4f2897712a2216c68f890505fe131424f8a3e85ff0a3414282fe85a30b9c47482d1132a347c0e48905051a193c3ff880913ca207c3b886b10b9a2b2c18180e30d2a2edc15a89910c06265c0e88bab0a961d7c1b9857112d60d24029838e8d63)) (q (ReplayFast.packedGroup 6 0x27de33c82f913ed376629e895d0f9a205c6ebcceb0cf1375615587cb1256168449285d90a7a169c45e88411236300e4ae87c9103e182436b4ad58f9624ac2ba839715aa169c2d08493117a2494528853d0bb21a845d186090d26208c4138a750f1e300a56acdd50aea0e5c490891906ea1f2c4958ad50922122c491891f097e2e8c6cb4b5393aa2d8256ac37514a2046c35080451246101c304839115aa34f21cbc47f0c8224744218b5316660e041cb811b1bab05ec44e4dd39afa11626e8c46908c6056c6e7c0af01f9373630c8694976b1cd44128ab89667119423481190c7205745da46d183d23642367cc6b166615aa035c6d10d9e01aa6e5c4070a39372631b82c49b8f28dc21c49ff923211ec4908487123e124c43d88411236371c567837901c227fa5adc28b16b5371e23d84871242247c6e2c41b08a5370e1c5857f13ce1da2657c5cf195d35066a0889c9b83109c2254dbf8fd636f640f8bb69b7713dc6198a811b730d341c54db78b3a366a177c6d30e8a0bba6dac87b1b63031c44e4dad8fb220945db4da981ae11925fec40d17f9369e30f857e9b4b038c6c9cb4b0c4611526c4c61f0ac12cce018836c8f972ccc45e87cb122609f46bdc8db037a35ce08f889c9a6718244934c9186ea15fa5f0c63d0b3a197a5a0c63d090e2d025bfcbe111b52cce3e58c4e92bb318c2ae47cb8d3a35ec4ae8d7311b61f2c493859d1b491f2e34e895d1ae6236c6d287cb12421a744ae8d890b9a35ec69989230b46169c49289190a7a101c1ba86090fab2b1c3ea857e92bb1f2c4908d33124635ec48f841b12ba22f42d185a70b3a24945bf891892bb1a744ae89251af634cc34e87cb1922364c48c859b124e14f4490891f166623dc0ed827911b62f8425a86090b021f5c6cac9d517412cce4928d7b1a661a743e58c911b2624642cd89270a7a07f448f89211666318414b84b5005a2e843cb89db1b5217343448d95101e03526c9c1fd070a16ac24b863d0cc1324634e8c91124a25764ae889c992336b445e8da709262464245891f0f9635ec34e8d331246101c6d887970f2a276c3dd8d931922177446d8be1096a36ce5d185169b2706ac46d8bcd1b2536c66d3848b123e124c48c83510f9627f44904daf8aea16aa6d6c7cb1242369c245891f0836124c48c8d7b1a66248c2d1859d124a2dfe4938351080e2e8c5bf4da78f9624846bd869d1a66248c528866111ee18f44938da7117a168c2d38925123214f430483751b57368c2bf4da78f9624846bd8d331246076c6d389250b4224641ba86091b4616126d4cb290ab9369e29e81db0f96248469989230c1216046d1c7d9161b209469e47cb8d3a18fc3e58b0d10f51f2e6bd869d1a66248c3e588bd0b46169c2ce89251232249c52184070a7a247c1a8889d1b2a17342ad87cd0fde2b1a6cac91d0d1e1a2426884e31b2936666b48317065d35a60be833492bb2574345868f0cd235e24aec91d09a2138c6bc8bdf0cce1a223e5c63f0d3a1984521847b123e246444e8d7b0d3a047c0d08d6912ba1a3c0af85cd0ad22c1c49286e906a21f2a6b4c1a11af61a7448e84b509a2138c5ef86670d1217342b48d6912492fb65f682b89b2f106c21d8d4908a535ee34e8c8b11ee34cc52b8b350cbe1a2c31e863f096a249c4908ba3088a247c20d843b0f221e6c5e3845310f60dd424989189a9327543ce4d338d3634cc6a48a570cbe12346cc4d498d3635246d188db1b2e24945a889211b52247c6d3848d123235ec5b489270b3a22f40d58c910fa21a2c36384b51b3d35ee34d8d7a9b4f1a6c6a48da311b619846cc85a71b4b09e445e4da3923a2f8426c84cb1b4e1a226ccc63d124e365c4928da9123e1a6c5a8892112322da46bdc5cd1b31352648e86690cce2f7c34d84d90d1e35ec49285cd1a662f8446d86271b52247c59a8b510cc22484246891906a22da4493859d117a06ac58e87d10d8e27f2699c69b1b4634cc6d2891e9a67352469989270d3618f432f4d339b56123448c8da30d3617346a48d3312422da46bd89249b57352434d865d1226189c6d1868b123a13642658bdf0be209f446d4d499b461734489869b16a224846d4891f1af624946a4892716d2367448c4da194f610e26a4c69b1af624945a88921083618f42cd859d0cc2246445e849106a221ec6d08053166635225b4c53d16d136a66d1869b1b4b120c26a8da499232c742ae8c911231369e2f88bde9b4b1a2c48e86310cd2199c22583e317bd368e34d8d989b43137444e4d9f883610d44e04d9d8b4e366e14188bc9b332474344868f0cd2199c26c8bde9b2f1a6c6bd4d958cce2f7a6c9c0c9017a245a6c8cce91139363e48f8d8d8186034c48b4d8b890619826b9cd8917c217c46b94d898d121a3c3338d729b0f032c48f4d8583b6182415c8d550b01360e4db8b5c969b0a6c5a64d73923a133c6b94d818ada15cc31484470cc535fe48f80d1113935f63d187dc9af724746bd86690cce35e45ef84d90d1d35ee3458689099635e23dec76f0f7935e648e85ed0be62f7a6bbc54b0b1d35d606b84f1125d35ce26f8bde9ae305941944d6f93ca330457682b9056a1adc0a286e301d533ae1728cea9adb169c3314c71913e31c446e4d6b8c7e11cc5034d6986a22c4453d85629acb097c6b24bbd854a2ef26b3c2a7024e0b72698cb4b1a62) (q (ReplayFast.packedGroup 6 0x7a45b0479f92460dd402c88f703b6210448a891b0ede1e3c2c185850a860dd42038af50c16014427984f98f3e145a279c4f909e628f20f4c41b12460dd402c88f71082245448d87910f2e1e6c4f3876f08ae2e14073840715120e2a02cc0591916190433087cb12562a4c0f48919091a121c2d0859b08f6248c48f8925124e248425f853d17421e5c4ed895c83d3270402c8c8b070a2b5449285ab152636c432080590cc231840d08b4f123e0d4458e8a7b03d12d3e14b80590c82210c52180c3169e363256acc6103763642549c7cb180624aa4e0c05917c2249c64585a71232270449287cb12561764549891f164e1f4436383510c8207a43304a9380b219045498a43108636340618b4c952719044f94a2d952604424e0c6410f9f168c32f46d1870a17642ab8435097e37844e041e98f9624ac4fe8441124212fc23b892280b3016445e86d10f9d016602c892301831a84627405983d2016428780c1089a1f2c49584c10bbe1014516881b0f7e36ca516c7cb0cee24aa0f4c1e912321f2c49584b901821084279850f15aa304c69e882313aa2d84516891e982719043e5892b0c12185449386770b3620446e4866295ab143c28b8a4b0f6e1824654892683d31f2c49584b9018213cc20385170f6e1ee440f89f50cee185c69e405980b222f428787cb03d21a9a4a7c5a7194d19d62e886788caf253c33c41e983d21f3a02cc50f0182113402c887b0c821f2c4958915123613dc609891318ca19d430486070ef21d9456a891f0cae12fc6cb866306f20e1424b4ad598ca19d456a87ce8ceb030427b87cb12561a4c411882913aa1efc687891f145a246420385170cea28ba516c641145a329e243866298cb030427b87cb1256016443d8841122a246c632816902c628c433c8811103e1a4c642c60d0c0e28f2632c7cb1256030402c887b1082245448d8c65146219e2632c4f71022207440d881f0d921efc349810b0a3a183430380e117f9304e3e58c12980717846a04a2d8f9624ac2d0859b124a28b44934213804a00b410947cf8c820a5c3e782c695f3101c5634ad58c12249c0f98d8c94631f2c6a6892a83d31f2c49586a1124603040f481ef124e182469e882313aa343c6c747cf80b2030422682970c82210c65343978b3a1642067c419087503064908641072e030448f80cf123211ec56a8662819f016443d839712261a8449187cb125629044928841122a246c3e780ce81f734941c940cf880e12fc33b88171032206c3ca87a70f7e1874691851f0c1a181c0b18d3881831f2c4958921072e244c35089230c82210c239866315aa246420380c10b4616744928927070217643048a07158e13c451840c192420e5c48986a112461904239866315aa246420384270f96016443d8843117a014c0608595124e0e043048a0701f613c42528693089620a41a487710725030645e89191242109c4958843108224942d585d9196212d4225889d019e03041b78d51122e0ee41dd85530ce218ea56ac7cb12561904155884112363194380859b124a22f449385d90a7a300a520c5d906a21b923e7c5cd0bc2352c46d470188f635b2290c6a112461f2c495881b0f7e348c40b876d097e248442089151236195c331847b1232101c0298517072632c41a585d104e230ca1cbc3970e0214844914701872e1f2c4958ceb00b221ec556816b0f9624ac23d84731232247c20384bf14821c043dc452188ee2ab21cbc7cb125633ac1cb82f3050622f42ce85a3124e24945db85d90a41161e4fa8678872f36743208843072e0e042c38d5c872f19041cb8d5c8a432ac433c43978cb61f2c49583230d4e36741cb80f9123233ac32087cf123e281c2138521089600bc48b81e91b351f3e3e5892b050622f42ce85a3124e24942ec86790a131f3c59343978646190428440598c82016435084911226198c6ce8af900b21a8448986410922198c6ce89190f9624ac6758397124e2b5449285a31b352cce5db8a2b0b092b562ec8b4516ee19e21cbc0590d42244c32084911b6e198a02cc6410f9624ac4918059092611fc32d848b1232248448f84bf08362e8c203851714961edc3dc860913aa249c6cf854b19090b261ba839080b319043318ad500b21f2c353405981ee190448e884316660e5c2c382c705920a8c150832b062e245c02c811a95ab190433189230f9624ac56a89270b36165448c8925080e17645d18deb102719dc409851695ab2484320866312461f2c4958dd919d6244c6ea8ad5123135066a088da8f3f1e7c2294dd98c82198c49187cb1256376448c840706ea361c25f841b1bb937ae25f8d869bbb19ec408881710361e6c3b687bf08ae0e4428f80d7008a37726ecc7cb125637542d089250bb237625a1c60916852be649080f70a132be423484650c72142416282c704ca0c7257cc64110860e042c38af8968b18245a24de98bb224926eac59b1baa249a516c53d0bb218244ae8a2d0d2532a62cd8ca89b93248c40f879b0b3618f423d848712422e8c48f841b1572115464282f301ae3722654c923103e1e6c556847b090e24845d1891f08362ae465484549bcf106c6f2c5d91bc712fc5b08de18f2a205c33b4ddf8f9624ac6558923097e35fa655c6a119560cba6eec15f02352b562878ad50c12035c07b892117460dd469e8a1108b1376e2d0848d0cc5) (ReplayFast.packedGroup 6 0x2772377c7390e6a1bbc3d187bf104a043c22a8d3d02d210843038c8517fa130428b42018402043255bc15b01f91c5e490846b124e0a0c48980210f9624ac42089cf12461b4448c80530e2e11cc48f84bf146232c238bc02108d6249c49086d112320a0c48989cf12461f2c4958821124a34146bf46d18c7a311a290c0590506244c23589270e2e24844e789231462188401081050f9624ac4208521123e109c2398b4f10420dcc1be89251232014c6588407096a0e341a4844a8a430a0c489846b124e188c38b8921139e248c3688a310c7a00843e5892b097e148433b46d18c7a1f2c4958a391832290c49289190da2247a4e7c6a116a11c5e141891300b223dc311846b124e18f401080e30e2e1a846058a390cc22464492848300a6247c392c35114091c5e02c88f70042038c22686231082245448d8ba308aa300c3d286c9021a011c0268d4f19dd11ae3e5892b0e4a11ac2468923090e247c23d8921113a1c5c6f389248e4b1c9423585a1124a14f43e5892b00b223dc0ed82831226182455b47258506244c33189cf0cc911ae02c88f70042076c48c8d4112421f2c495846b08e611dc48f89231a0a249444e87178e4a047a235c05911ee00840ed89191a822484029857510860e0465587170f22081c142827904e2068446d8d491a8a11aa6a4c63f01ae11a431c84191a96069462f892488d7016447b846b1b0932ae235805911ee076c4f38bed8c121602235c05911ee00842ba8843070224640ed8d41124218842358577195635244ea85450c3e0a141388d4b00b223dc31081db0042014c5f64d4b8c7e008402c88f7122a246c06b8b5d146a247c1a9843c9a93076c39988230572035c50d846499571514310805911ee00840ed8d411242014c3e5892b122a246c2398477123e248c2038cab0e661c643b587b905722bbc10383931a46094c0118b5c99571f2c495861f16a511ae02c88f703b632ac2354d4585160aa2655c9190fb220943ee87710042014c14189130722101c30c8cab1245350607183751a82115c311861f057235542c14d418f4a1e8439d878f057218842c14d3385360a7448b4d2581c60ae40ed8379171a35245d049b9883626e222dc0e31696188c22d4ca982d6313a640c419087131962138dd0989f12fc28c4c139a9e1b4a601c05911ee0084071844d12462e8c55c882b10521cec3d18d9296fb188c22b4b7b8d2e292428c4b4f884e11cc31f8dd09667038c1ba8b8c95eb1b240864ad5904629d42ad4533897628f2084c04d0211008601089130a66366a555c59b1641008629988bd0042246402c88f70f9624ac55585a10b36249449381db0c1214f455bcd450b021f644128dde955721ec0108919164221ec0108919155614cc45e89cf8c7a249c02c88f703b6182431f89210d42248c69e88270f1e160429e89250c5a317c67b453390f6008448c87cb1256169c2998923139e2c8431e863f124e24845188ab18cee2044304881f1a791c0631f8700939f14cc4918ad510f514ce010891910f62adc02c88f70d42244c17c87cb125633ac2d38b210c5218f457a892707b319e4060cab1176d008643d8021018222f21c6c55b19020e2a060c05911ee1f2c49580c10a66273c33c881107b2207c48982f90d2a0e34331863d176e249a4e7c0c10f9624ac4e786630c522bd62e685e10bb2236c49281bd0ad9273e3e589cf125514ce3e5892b19d6244c1ec8a310f9624ac299867687b3204440c89e70f4e0f62299c7cb125633ac48984b515aa248c35081830a72199429983ff071a13c45174ad58f9637ac49549cf8b4637a228dc1d10342083a081c5a30cc5030628d848b123e1f2c4958491124612fc08187910f2a207c40b87bb0d2619dc30a80c08a3711fc490848b123e106c3e5892b09222d8449143d98a36198433183d90b3a249a28dc63d0c7e249c490837507b229345a1892487b31a84491840714622b1a1c6c59d1a65040e23f8491174503962ce86628183248c3e5892b08fe122c5d1891f097e145a010c87b0206030449189210c7e11fc33187cb125637ac4e78ad5124a07f41c2805911ee210448a891b080e17642d5867f0aea0a0c14282711022205c40c881b1226207c3b687cd0f4e1efc30e8607004230cc28d402199e627941a683d90ac6156c010820503fe18846b7838d057203945404ad5924a07f41c287cb1256210448a891b19d6244c2d584070bb215d433b8811102e206440d881f0eda1f343d387bf0c3a0a1413886070a3613ec6198a81069a0e3410285628a371a5c28d8a9385e62a260af832c939f1f2c4958103124211fc06089231bd618fc3318595124e101c51889c18cee28cc56340c18182040c490895d88fe18fc330410383fa0e1402c8843089a0dfc08189270c7a25744e789c1018219824e0c103124e01641c281fd108611341bf895d124a361c49187cb138224aa4e7c9250f9624ac248848b1246247c4e0c41b0da1257631e85950a9620842c78d35091600340c98962904318f42ca86628207040c627479f8c122cca0f4c35116f9040e6c3895d06ea016447b81db089a106c0f489230d42060c3cf84b516f614cc44e8045150a02ec0ad81028f3f106c1ba86090b0a273c3eb41e988360dd422687cb1256143c25f81e908720d2c3cf87a11041257624889230916247c20d87cb1256))))) (q (q (q (ReplayFast.packedGroup 6 0xe0602183808457008449441b9837208aa5ecc41d083e1af45ec4e27833607e25ecc7670efe0ddc5ec4c13809a011c609462596961cec3124e2580ca29b2711c7f50f91369e0648a6c9aa70dd43e487d10f36369c3b884570c0a0e2c2018d52951b18a42d08a8c9c4302940334e1f8be21a226a5c15515d135060ed8d4082a7186c0a948e186220b840ca8234825704ac153801500160f144708d4b05c1369e1ba879b13ce369c22b4e1d8c5215b270dc1ef0c8a385270cc5f5049d385e1a8843c9ab70c3c14f82c294cf191c05a40638c8a018a1cac46d072a119a031c1ef0b3e018c5334ae389ee13d46ad42518b4a2b8a031c6370c5207bc2cf8062801f0dac2b882510a9a133c26f800e9c2b16646bb4e138bda1a226ddc4070bb219dc40988171032206c27d876d0f4e1efc30e851f0c0e18340b48dba9c23176426084b9190a28ba51dcdef14751b3e2a5858918ba0eec2de86ce86ff010c1bf40fb81f610e26dec2f31b79383e271868e9c1b1a746cc49278c12249a4afc5a3149a1f3c0e18629004a15bc2b6844712bd009601282169c17154c0f5858a9c130d444c245218c7e14825a6c0151699381e21780f908d929be3208a6f0cc51026204816d0a3d381620483929c0714f41a88b331be6157a700c02f06d937fe45880cd1b5537f606987e09bf7214445280bf019a2d343e04df98c0a087c2dd4df794e202fc06687b29beb0d4420380fb162137ce3d187d09ba70dd40718dd30afd19f633e88170f2a1f3437c4df18186034c3f94def807e01041634ded81a222c207fc1ef058d02d605a80fe80c73514161821500c60c5a519ca330ced2e561be8bc9172a118a6f5ca711b2129662468a589bd312fc27b88170f76209433b85170c2a34f26f3cae719d537562d38dd49bbf03443f04ddd852622aa538c29b14e1376606687e69bab123402c4dc986062ae26e3c0c30fd12f964558be511d136de01681b3183136ce1a489fc9b571f6c05f88b09b3f19ac5184d9d913602fc6c98d9b853634b26c9c89b017e0aa40d98d2c9b23338c4394d8f896a1a2a601c1b30382300a54ac2e91529363649c8d8784fa23aa6bfc27d11d124fe49f827d11e135ce49e827d11dd2a3e2ec8a8f19cd35be2ec8d3f19cd35561818bb69aa3112c06183409a9b17246a5c261046935263f380bf113d351601e804104293496187832e99f3106c4564ce98d1604d419a4ce78bb22b6a658ccef19ea1b4a655c5f50ae52e962ec8ba4988f279c5e54c198fca02fc4564c03900a2f7605f88aa96ef2ddc33b4ba5965a19da5d1c937173b034444f4b2d8c1220444f38acc965718246d18acc9643034444d415397fa186437e40ff82a603fa57ac58b072a164a53ec02502350d961508342816f0a8c1618269058e02dc53e83650c212a7e1518b2c94fb15443084a6f83de16741cb858b08c218dc1634a698a9607140da83430b1d045e2ce866303de2e7414b82c714d2045c2308814822f07bc14b82c7007e16743318a3b1642045c1bf8a9f0b1e07040d9862f199529a614b81ef13c128c614c82dc942b22a45ee49ff9b8e145a072c63d01c90b0653e82c0924f0dd427b8dab0c3e315a492c98b0bda17cc5e945918c86167c1be85909247194440089f513aa12fc33b8cf917c5210620c8a1509651f4e335866f002d0f961f583e48f9706ec53742018522080415c47398c4211ae23586528e6f101c28b47178a7e339a377c5cd1655175e32285d688d7271c2ae409b8136025c28e40219ae6008423588bc8a4311cc331446b8366364208fc11f036633a2211c6a102fe0cd202cc6a10cc90086010871708d6249c377859b1232014c02c88f701c62bd423589270dde166c48c85210816100c3e5892b0b2a2494010871700b223dc0718841122a246c3d287d3103a20ac39b84230bb2156c680861f0cee115424f8ce48e6f1f4c3d287cb125611ac49386ef0b2a24942ec80210e2e016447b80e30846156c30f850108a9108e23589270dde165449287cb1256176440e87a50b36246429083ff0506244c21189230d42008438b805911ee038c1c3835108b2247c2788483140214ba290c2831226108c49186a108d6249c3778595124a166c48c80210e2e014c02c88f701c618f4290876f07260d446c5891e8a431bb408644238f9624ac23589270dde165449285d900421c5c2cd891900b223dc07185211082245448d8407050a1ce40b184230e6e206415c81d70da613dc51786770c0e12e426087768847008448d884100b223dc29087170dde11ac493859b1232165449287cb1256176439c816301c6014c2038285122a1dbc4ed839319e60d5413886d30d5e108c4ff86e7021927fe07188438f3613dc22a473981c6014c203810f0dce1bb437589e50f4e1eec5a5861d0d22372a377c05911ee008438b80e3089a148423589270c7a0a0c48987cb1256210c331865f0d422e8c4918a310dde0ae40e889ff12321ce42438169123e12fc53449ff870a101c1bf8ba5145d1ce602c88f700420a0c489846b124e18f432f86a10e2e300c18583091082246c35d87650dde248c33185210f9624ac48c8487123e12fc69246ef80b223dc0108283122611ac493863d0cbe1a8438b8c0306160c24491844d1746198c07187cb1256210448a891b0e721bbc3d18053009a27fa4eec1d703a6) (ReplayFast.packedGroup 6 0xa64048808f05c2066c6e783f887f70a641de808f077e02f40638ae7025a39b41f6c8e105b90ace1df83bd076a239c5ef8299131e19ac04782f305ba13bc1fd8087077e0ef41da88e717be0a644c7866b05e60b740828a1d012207f416d819b12060c2418580fd13160fdc4bf865510161b243ff879b10aa0fb40ed82b3130e04241fc86bb12fa1d9427b845915ee0de21fdc087077e0ef41da88e717be0a644c7866b05e60b740828a1d012207f416d819b120603f44c5865510161b243ff89e713ca023c73880e312fa0fe44c38887130639a43358ae919ad0fe61fc83fb07fa2db2473c0fd1316021c48183f712fe19543ff881f13ca0a341818e6f157225f2443c1db17950fde1418935131e0ef41df83f707f60ed47334087877a0efc1da8e55077a0efc1da8a15131e0a0c49a8c61005a068407e898b010e247432a87ff103e32f44008a7513aa202c364894b10aa0fb41fb83fb1c9e034405f897f12f21ecc65f8c3103761b4c64f8c251305021e1418935010e263a42cc2c314ce0b0211ac4f7159d021e187866b053e0b6c16e88590122023c04383bf18c206540588234906712d45d045ab896a2742277c887018e02f409640fd8846394c4738833120603f434e898f0b5607f414b809118c200b464484ef0f9607e472c4c8983420fe41fe8983039e35bc0c981991911239e419890301fa1a744c7864b03fa31840168e5311ce398417381cf0456064c7214e539066240c630829701fa1a744c786a112fe317c73689830186176472e48338b5607f41fc809107fa0aac419898704f2239c7298637053639ea729c3bd077e0ed472948339cd20ef41df83b51066394e72f82a899d302fc50a483385321d7448e45ab81fa18b431e86410c7e261c481897d0c12076c2d589350d4225fc69e88270f1e2b3473189828b571904481863d130e189c316864b10b20244047808706460c7c3ae822b0552228c16d802d016220cc4df40fd81fa108e141893481fb0ef41df83b501fa108c50a40fd9ca6221c2d589030c96023c043897f01fa25f4674897901a2061c19a40fd9ca616ac1fc83bd011e0efc1fd83b50c7e285405f80fd08da18e41548de99cda39a2674c3bd077e0ed427b8a17178e08ac50a8a0f1bd2263c3e98ce89657076c5954e6984f2239a2d5ce6914a2322c0fe83bd077e0ed40828a15052e19041fc83fd017e318406687b303261f2c0cc8a3b0b2611ec2d54de186a217646f084389cf707dc2c9419b833607da277c59509dd397e72f8a149cf3035c22c4e7785f22862587c647161d39d62f389cc846b08d40e388329cbf06dc0e38e5e9ce7076c15d4e33851a38ca738c94b07da0ae415d830906162ff4086444f889e160a737c3f907f60ff457782b5056e261c0e880d716d939b60db81c70f6539ae6af8c609cd3221c729c3bd077e0ed47294e679c9e28525e0c3511782194a732c2e7139939861de83bf076a285463087cb1cc1398e1de83bf076a1f2c1548a151cc300b472fc0bf0f653976649897893d314f41ba89e9164d396e3238a0689df0fe41fe863d09dd396616380af0f65395e14880db05712db63218b6c9cab221c729c0c7142939461468b3f1c65393e34f817f09ba14d251bca37162135a66b48a7f065d329e2908ca706fd3936246847706fd392e58e87cd0fde101c30e4e49828a042a723c99f1a8225ba722c1ad06b238e2552c2a51549390e3208d5a9773279c40f8b43194a0dcc5dc4e418496091c2e681a10ab92a1e4e38a869c7f26ac2ec89b2874b0e941ce859b070538f614188ce9c7717e42f880189c7317642b14e378d120f9c3454b6f80a22dba719c303056938a6142827114f1366e3358c950d1a17cc6394d93817e38cc6cd8d93019a22ec714827911b138d63268bbb15712e465c8864c9b3702fc6cd4e339b360aa2718c0cd1a220aa2431c23310c538be25f84409a230a6c6884e2d8d2e0974349410982d20422118c66d062208c416d4e2b93ea19da431c66d10c538a605f81b70fd1381e337812905b91bd62e086f49a7313443454cff85be1b8c0764ba785f2242a50cca190f3105c65d3817099cb02fc5388c04998306dc0e387f68e63043c39882ba995b07446564c858c6a15aa212ccc108492bfe19d8afe8d9f18f43674add86762b72537c59d14dd04ae008812a822f191408b4bad8082010c2c64601897e19ec408881f1a7a1e6c20d84f708a6205c3ca843910361efc5d68ab904ba2b3c0a283f5006e146428b809f0d761d9430483788bfb17f41dd8600884b0fcc21248818672220236bccc30dad195e14386569867330c6724bc599fe2f120a9c3ef02a5304e6848d38898f0fcc2634b958c862e5257fc3f315fd2ff601a8c1288030fcc20040b78c8a02da5d7c3f519092d361f78bfc89e70fcc27949dd8072277206ec03701b92b8e1f98bae929b1d3c4a64a7987e630ca1d1ca7907452b761f98ae285ff229c17f428183fa0a024a9c83512a509461288adc94d31664534480f80262d32005c00b101d06e62f781b8825719bc0954b258c8e2c921cbc63d072d326e2a58c9a981718f46054a8180762a0254fc647153d34ce3238e06852703441494ce3818e338a584c63f16112fd64738bf497bf24745ef4bd393162f4a3e9c66d0fa524a614c8d328ffb010c3fe47f980861fe21c1c0430705)) (q (ReplayFast.packedGroup 6 0x338a052caa310ed019e536837100ce02941cd4f2184b2160278fc5f918513c762f9868c9957168c6554f1b89c613446144f198cd61a2a786c6951e1a1a5a04dc09b021d084602282109e2f011c0884f15883e1fd2789c5a715593c461ab84409e1f12f4202851e99473b7427d8ca29e1b13ec5d74f0b89c613447294f098a9a15b2783c4e31e0b17e43464ee78bea3b9a781c4f50d2d3b0e1e88ec29dcb16742a98ee49e0301444ee4e158a9a3852159c2b30a393bfe2cc856e9dfb1a9c5214ea19d4222b2406c80d0c7e1c046b58a350206056c28583b9099e1dd63ba8dc08dc712d47714165897e19ec40d87bf02ca205c3ca82f91022207c4f28ecb02da1b8c3118b609df729c43f44d898f9a1e546c484389d2b29c474a4ef9817a1fda77bc0bd06013bd606388989de70ba45f1480d8ffa2032778c8a50e0222b2777c0c70fc11b8e15a86e3056d1a66304869882cb13ec0b24eed9b9a147a0b6c16d1dd7028428f4ec994e23a5a73fca711cfd3a4e7498ec89db702f43f046e39dd210ec76d86950dc6096c16f4ee987ea0fcc34c4ee78d521a3a772c1eb0b1d38c6718889a9dc713dc39b4d759aea1a5a0aac2db02aa0b82770c3e30bfd3b7e47a82e511b53b662ca854b0c7a099c62e85ed18d539ee76c80151cf53b765d786949db7106c20f80ea9db319ac14c8e7b055206640ca863b05b60b84216815582aa04b276bc1b70fc13b561bf89669b53076c2c28a0306e636a2566c1db15993b4e0ed8e328fd302f406487e89da329b401883a09d7706b475d4ecf818e226a1b5c4cf06d539ee14c8e7a9d9b165c2a58aa89d93031c44b80c71d913b2e01b803905753b2613c8899017a03245e687e092cf18f42ca896687f30fe41bc4ec79a522eba762c35714ba3b0e1ea856284cf163c2c4819304cd3b062b48688944b0a645124d358be233a407e87c092cf152c69a858f001a064c4b34cdf813a337a75fc60303a2163275ecd4f05693aee1ac855e9d732a046dc4eb791de0d444714eb5839a06ec3e34eb385f20bdc47b4a878ca60d445434eb1871e3abe3b788069d5b27545894eab903e32925ddc64d17763292098c13105c13aa634586890dea38ea753ca1f0c9929fe1ba84f714fe193218ec03f008202240458bf911c20c7253fca7f0ffd3a9625888f09cf315342e54a7f8f3639e453f4ea38832114a750c8b3124e2292258c8eb124e238a219c4b10865337e050851c964b13d466f43658c720d945924a7f903e29fa74fc1b303821f9a74ec1b30382201274dc1b303821f9274cc0c711653a5e05e80c910093a5605e80c90fc93a4e0638e9194e239f253fc79b13ce114c30f869714fe160a747cb91159d0b4616886509d1b031c44f4da18a7a0d446d0855e9d17031c4554e89818e1712743c0c7116d3a163078c129c4f097c713433d86760cf44aa84f708a53a0e11a88ea9d0300dc01d84589cff02f406487e69cfb02f406487e09cf719ac05e80c9199539c61728be29ae30bf46b84e6f89ee3712622c3f1188939b601b803b171a217a734c6a90d1505960b285189ccf031c45a4e63817a03243f84e618cd61a2272fc601116d1b3e4668601119503162ca86ce817702ec06287e4860306cc0e087f081570c0405541f38aa607ca6ccc0151b31383606180d31995094631b81ef04a2383226fc4df1ca53976017856e9ca703f400c8e5282ef06040bb80929cb317e44464e559c7622d2553c1bf154d394e67487f2956f225c55b88b89aef16546bb4e4f8bea15c20f9c1f30b1d09462cc82508ffb16742d383808b17164c3fe858a9c7713442718bd29c2b17b42b8424785ae0864123436b89be0daa706c1ef06ca38526fbc42f0c750d9615183649bd303f467480190fc90dae67480fd0032006a1b4c36b06d2373e1e38ce900320d026ccc1f3147535a600c87c0991300fc021846897f300fc02082c097bf264c26e88aa956f13442f88c0c954305140874a7f83a20bcc1604a69956e118a043c0871ad1018e043806294cf021c71d400f810e003a4e0c0871c19263e0438d988baf021c2eb498b810e2fe200cc08700310c5e04383168233021c08c4987810e29fa40ac0871029024e043809292fb16644be4983805e112a4bfc44b15421dd24beca69041d098e131861092f316742cd88c486570cac16243e580560f941b6494b8cce387a49ac9b3134e11dc4d2491d8cd61a32481c99f0bea23aa473c519079a1472470c29f058d232614b8a9c8f432ccc3d287a10e761e3c5a586210afd1fb659387ed0c3922a63168a9c90ab1a7434447b38d361982385c01f0d951bee3878c8289df181c37d4423953a0ff64e285fe87f7035c16043f98d7a1d9a043c8a91bee021a1fbc5d917850efe2e88c32877b101c25f89c0876b07447194007800e1c2c0d84087810e2322034c06904190ace04b839283ef0dd4229409188fe1192043c423012237a404340fd819a2852043cae7010e03f44c5864f100227d40fe83bd077e0ed450a82b31306176433b84b501a225e45e181f712fd0ace04883b5077a0efc50a80cd0f961eca0fbc17f018e000a048c3bd077e0ed4674408f8bc20ba433c408781fa262c0fe83bd01220efc1da898f050624d404383f712fe19543ff881f11ce2f7c33582b307f62edc55c898712fa023c50e83f903ee064c573408f87f6) (ReplayFast.packedGroup 6 0xc8c21a801d01da305a137c03719fd0596174826f19d503b6191843504ea192c749816505e60bdc17c822b053203b443c86411e5103b6191843504ea192c0b282f704560bf417c84bf02d603b428f80a1195213dc25f816b19920bf417c85d505d219ec40e88170d921e5466d8c2b1295175665484f702d6192c17b822b05f20bcc25f82830baa22e447587010f26238a2eac2991ac20aa446688bb005a06dc31f82c501f21f1a13dc63f08f62dd2076c299097e1edc3e187b9103e1b244ea89f519863424615867b0cee0ba4154802d1a36327c5d08b1b0882238407683d30baa1afa0b6c0b11461059625f8323086a09d4749827b105a1b7444286f70c0219ec4458811103a205c40d8701103e27643ca87bf02ca220c34a816d1ae221e4301825514de3a14448427b864610d413a864b0fc61c44172827b0455254e6b08a711a3123864778aa51b551d5e27b8bd48e63284434b46dd9d261b7443a46f78dee21ca36ec01d1d26225443986dd10f2059437bc2e90ac233aa36ec2970552338c0db8bf0864b1bdc47942759d26007413a86dd04fa0bdc192816b19a21d5c39888f31ac208aa3abc2f711ea24ac45b8aa50ea702fc6024325864a21da36ec27d0db91d0644a8ef311251b763a9816b0dba12fc3f182e50eaa19443a046f78dee22d23aac7ff1012207c3df8eec8dbb05ac668896513663cbc32884bd096e1ffc36e88088ea7225430cc89310ee39c4192c87b064a21ca13ac01d0c321d4c13a88d71de623523a9c2f70506088445e4741916a23cc37b822a8e6312fc0b582fb05fa19445e18801101227543df8d09164a147c2e88b4c8dd7158443946199d26007437586188e230ba43f146f7954a3072375c16b19a20a0c46b88d5118212fc3288bc316f61ffc40485df09ea1b7640f87bf1945186644a88931ce22f8c439887b05d2158643b8325954a338a00ec01d115e0c942a3ca711a290c9600e8e3c848f138c78e413394e2345a00ec27d0039015e6ce88ba803b007402b82f305f20bdc01082990cd60b6c6cf80b1026623645de8d2c82671904630831d005a06546654057850e3a4c793801d00ae12dc25e84b5064a011602287510ea61d5440f89d50dd63ba465f8695197a181c37f404582d619cc3cc82730506151c0998a711b3a1cc41238f0d10561b2439d81111c6601140e8820d005a06f468c4247914202fc066833682670b3401488351176225c45c88c1118e04cc1468c7d01be036c05f80cd1e1a0b7c3e3882b0dee06dc3a08123048d151e1778cb6864b008413dc299050609be1108a711ac209ec1544221912e22e455280bf1821015e0b58057013215840b6405780ae20e44188bcd017e03343a7405782d62dec27d84f507e608843db87c30f72207c36489d50d2a044422082550d761b3419c801f05062ebc1a58056844309bc010816b16f613dc278851f04420bbc6ce8c7d01ae101c5388ef1019a02fc1a18c090fca11ec23242ef94e2318471d827b805a3462110c26f004209ec0b5828311763bb463e882b1046036c36489d50442044400f844084f705ac13d8799050632da110c51f16f613ec27a83f304e60a0c78786190c361b6c4a988c11dda1dfc2a3882304421b7213dc7570f7e0c92137c16b04f60bbc13780a1013228b22b0cd4302210bbe41c8d61050620d213dc4fb16f509be14c866b059a0bbc1378a711ac20aa446c802d0e221f1447580b1016618fc6cf82e11a9a2892137c16b0ac209bc3db87c30f72279440f86c913aa3ba40888441067209ea137c16b1992147c192879904de09cc3c98dcd1056208c36489d502221c2c220427b803e2dec34a84f504aa3b7435d86d306961b3413d805685df0a64335864118c20c7401682ef14e2271466580af016202cc47082e1144a17246b242ef82d62ecc3db87c30f72207c4ec86c913aa3ba43cc811108820ce400f8b7b0d2a13d4177825515461b2a5d9cc6102d6332459283250f320bbc45c88c1039223447878f2a85df0b34137c67304de0bba192c51f164a1d443a98755103e275437583248e6300dc01a80390e61158614188ba864b336c2208cd906723c3213dcd4f133900762b082f705f20bcc793816b19a22ecc5f48c83097a12d417d82fd05ee0bcc0b586511016202436487290f7e3324192827b04ea044400e8e6900d701ac44e4e698cd60a6416d868d04321734120406b823e22f200ec01d00d52fa6793856105ee0be41798be91907243c11582970cd622d43548ea897d305ac6688be89767158417b8bb3096a1aa45bfc68b0cd62dfa5d9cf2702d633442b082f705f20bcc641890f045623cc5d9866b1caa39a271dc2971389320e0b58be98ca220243df851f014205ac32888090f7e146427b8cc910022754615880b0d920bf417c894b99061b8479645618ac222d42b08f2702d6194466887ff1012207c3df8f2f164a12f44508ca28ac33c9c3548561129609f4479494b97d2252c71d45618d5205ac3288cd10ffe2004404881f14ea1efc5928f2f096a12f4347827d0b9a328c19f88df1dce1582797c65110121efc0b5851f0ffe207c6e64f2d81da2c6a2b0c3390ac2256a668c86b19a2336a795c27319460a1c51e882314ea3282651c28719453ca651382c3055202bc0c9802d0fe53c9e7498f2585063c8e6f5887495470d2c76e4a6d94e2))) (q (q (ReplayFast.packedGroup 6 0x224617c8eb31ac209f446c4865934a217c4bd8955120e070c17c8de7176e20ac41189d913ea14ca3e1cafd119214223d0cafd0a12168c00e87a10f4b18fc23b86628f432bf428485a3003a1e843d28375115221e40e182f9173e1e7a3d2c8a911151e8657e8509003a1904551888b052e1f0c1ba8c790f3d14263d285090f4226a2284c01d0a121a6c5f08afc8f87190417982f700420a7c3e182c48f4318243d2801d0a121a6c57e8b5114b2267c4b783751422223c432890b174e1e82432c3231c7635ca3d2c01d0a122bf43d288650d362f8452c897090cb007457e8865003a1a6c57e8be116a22684448890d01c624d40108acb1d5a1cca49ac69b17c23344459489197c20c8c71d893e90cb1a6c5f08e9911211e962848935003a1a6c5a88afd003a21943d28953083614f452c89b111fd28ae2df855493630be4312828b138a34d24a9ca5912d91e964328afd003a254c6ce80e31666380c3d281a10e762b9c565802092a71a6c13e88eb138a2f346728633053a1a2434587e50be22dea432c01d15fa1cfc4328e3b1a69219657e89530c8221924a9ce3b1b0d24d600e85090d362d4400e8afd0a1229644a98a2d003a2bf449a89b105f228aa52cc5a714b128b62ba8a2d110526c677d887892a73a5444549358d362c1471d8d1690cb106c589879106ea1e6c5c18b188e7f123478946fb8c12176433c8d6f1a762044143827307de279c40f8bcb0d2a00e40c582f90df519f638781e08a13142457e801d12a6008433e89ad19d61cfc4d4863d01ca39347728dfe8e7f26044ad886506461cfc41588231ae627644fa8c110a66242a33ec02105ee2bf4325801d0a1e2c6c33e89b10c7a16744f180e51222393449a828d083632b45a5467d80420bdc57e801d0bb233ac4f78811102e279440f87cd0d2a1a5c3018c170cfa06f458a8bb30b4e1234605820f1e260744719890c976725c4452863d0b3a382c654467d84fa0c8c49f88391816039447184770cfa363258dc0210e7e208c4fa85d513df17646eb49539ac2254c13e889892a709f406689528a132bf400e850900422bf400e89ef1636223c4d4849101c92c6e4f78afd003a2c6c24880e51d312c6e17b801d0a1e2254416888517661bdc0b849ef95fa007421a873f104627d469f89ef1766123458d4d3f9422223a4f7c73f104627d45d989ef0e7e208c4fa8bb314ea2c9c2ec8e869767225437b86f08a1310d46b08509091a2c6c68b4509853235840fe8bb31a2e031c07288b30a1234d613e88e28a1322dc45885091131345e13e88769767124444a88831766223a515cbb714562d1268ac24315cd05562ff85c105320b84058815499b719ac66d4d098be62fd267fcce901fa35a238cc6c10e31299e4718a671a6933f633386691429339626c85f90d1d336e7608ae699b33b5423b8a4e99a3137478c4cb792f6315e20d83f107ea0fcc62b4b058c822c12656c6250e6a14ec4128b970b1132ae20d8d46995302fc6954ca3819a1f92641c16119f91d4e3a988b695fb0a0c44b827d15f931f61698c1d831e078a60bc339067e156a608cc61038e06dc6d540c58c7a20846ed8e4d018905c6408881d103e276434a86970652183409f828702e1302614c8164980b3b3c43c4bf18f6a140a299cd2905f209cc194867b0cea0a1c0b085328f070134029878297df2bf444b4be98f961a925eac29918bd1bee37d81e0956b0a0c55a4bb382ca2c523e1c2c301ae07443e14b7b899603f25bace6711252d6e1b8839c9677190c5f74b25817a1b7233ec3510bb213f4280867d050e130c5d74b1b8b4e35b403287f91b4d22a624888a9020528b624880c9086a0e0c51685a71c492a562018ae28a132a542f385089633279c29e8c3f16b61fd2551c6410922040a524c3510bb234fc71c4a378d622eda518c1a116321b72516c0bd14e21f02508c0c711610cee19d833f0afd278e2ce80e51c9a20524a5c4bb0cf523865128ae7016600b41a247c38c121f0a3f1c0c90fed1f0e1ba8b8d1afa1612180c30111a91eb644b81c10fc11d5e0e18eb48eab191459d46dd8dba06f40d981c10f891b7645c81c7036e1f1a109c3b50425007600e86dd0266233a3a0c9e5103e38cc65686948dbb00740fe8e3c808b16e42508c36803b1b7400e874102d633443aa86511002275456280448eab0074388c28305c7235413ac8b514e23072022c16b10121efc59287ff103e1d5425e8ca2803b1b7400e81a11d261c4401082831e4605ac1548c610c5a18e414e829b1c621d5c63e80d7008a03343e383430fca11b438084f10f821a5c5248dca808b3a4c13a86dd0e2200841418f23003a068435f8c611c621d5c154829b053a05ac21a88971de2035401782f505c6278c6558dff0f5a12d414384b7097a01123d6ca370f251d0600e81a11d260aa414d8d908e2303b400e46dd803a06840768c611d65186646c827b913602fc5528d2c84eb00740d0827b04e910263d688a684f712fc6f38b8b04f61f8a13ac2750ce63a4c3a0861884eb00740d0864b04ea09ec6f387e284f70bdc573822a84eb12fc339801d06463a4c416887f0dee180433d888b102209ec40f888301da008417b8697097e19ec408881f05ee13d440d87bf0812205c3ca844106963c32076c1a115cd00761918435003a03b413a86bf91ae175667288b684eb) (ReplayFast.packedGroup 6 0x1e7c11582f706521d444f28e33119224123cfc1c315cd0b960628165023e1e7c11582f705ca14244b5899317e6232a3cfc50911962f545f540c582ca276411582f7132a168c284896b121a074406287a5132e1e7c4c842fb85f623a24ecc9950a1235846bf4995850625c600e88ca92b707445e54915807600d41c848f7903e27946ba8aca8f7b330447a45558186034c3fb41658aaa05943d9c0d1116d15562aa8ded02c91cfe5be8b4a8aab1554172822b05063022385c9831aa11bee06880c301a61cfa37bc51d0f7a0e42324c0c31bf915560b2811f05061bdc2aa8105169e0e0423980e50d4d155637b828302ca047c37d86490aaa233c46688bb09ee39da324c6a7090603943244555823e1c2c19c855502651c2e17c8b208def0a0c0b286fb0c92045c353c0d1112d192606888b28b930344457455589ee286219cc0d1115909ce154829b0525059616581fd023e142442d8977133626542ec8165120a0be413e88e9037a35846f3822b163627bc4fb881104e625c20b2c509133607f419182970d4e059437b899685fb038c4f289bf1d7e0aea17dc8ab154a0a4a165c5090506232a018c0310681049634d84d514b204943d9416780963c02092c62b0c4e25fa08fc11f019623dc745811f91ee2afa05cc1a70a82157200ec9d90172049408f801c82c3338448a411f85ee047c44e41258172276414188bd05ee007205cc9d90172007206ec339067e157c4ad401d9e4e194440586c9190e3c9c328880b050e1ffc40f880113aa1b2400e850f008a19cc0b040b981720114335829913b23c9c328880114ea275440586c9003a0a0c17982f905fa0bec6cf82db05961d5441f8901113623ec30c84dd1c0e359c092823916e61a346cd8ad70dea242c6b28d2d130a38240b38189045e0d6447f80930b22025406e8906859719ac14c82db118e225c45d84dd1c0e191434682210b9a1bd411c8c0d1aca091c16588d101ae059e57d810d130a38240b3870a81ff191407f40b9808a2764793801d0506041421a80b9145a29c451b86a4817319ac14c864b05e60be451680b9033a09f430c419d9586191c1548a7117f203e40168cca817319ac14c82db1b3e02d405c89e31136192426e8e07144a366c2e4819d0aa9278e335829905b6367c4f182a914e22fe401680b1078528b613e822093c738ec6b282c092e3320c4f2873d0e1e25c24ecc2830a120b8a4dfc81f0d2910ce5c6810f00a601342c340b9817210ca4d8ce5d12c526be2ec8e088d4f278c3538be0935321cc4d0ce91112d25c61468c7d1c65254e40f8cba8287207c0a1869685eb166417a493f88362f623c1c3ef0f0524d62e98df88ff319143fc46eb8b3e1baa3c1c0350f0521560fe8a30901b0c24611480388e6203238bc33f0e2d00960e28024800707f400147f9854236623acc3e7156d1bae23e8b648caf152c77f458780763112128c62d04a10dae26a836a83e719140f945338cd6215212fc7f9194d066e12f819a898f0a5c68842f58a962a9a0b8c0c702e108a62ee8b3682e30a7c3358d9f05b602f45fc8ae7019206541e0812d011a03cc11489be82c31a5c66984c6811f353c15b40458b0e17540b8808f008a19443ff880b1002207c36489d513ea330c34b86951a52181c306828719a6333c37f404582e2023c13e858703fa14244b0886b131223cc0de865704560b94630890f051a0bd40b081670a66279439e80451c66063c16945338ea220442994045851a279439e881f15960b5416986970d2a32f406d80448caf09f428483248ac32edc29e8ad4811f161c17b85610ca220044fa808f1af6161c2b08657053207f40b246578ca220044fa8d29011e1ffc40f8cc305fa2e2c25d8d610ca220044fa883911be195a2b0c2f905ee0bcc0fe85090456243c14c8755135e0c9417486fb153a26aa0b8c5870a121bac5ba81710eb224d43278561100524d61728db08eb309f40638d611131158630b89cc82e3007428785090dd62dd4416887f110a158443d82e502e219ec69487588ac321cc2848b750c9e20044fa808f0ac11bae2c382f705f224d4328880113ea023c6028db503fa1bac5928c60926b0be42848893121e219677b8c608eb312ec3ac83290cae1ac466345878b0e2192263c6950d2e183426345878a122ad414188351182235432887ff1016200440f89d913aa27d40478d29044222f417b82e50d2e333c2c3427b84f6236247bc5091126142473348a99d0e225213dc27b11ed179626185e50ced219614188d68f43191c579473f9dae226237bc2830df5161e194869502c2059c5d745098b0e142400e8435018a2fa22c3cafd0a1200742c386ad8d3629644af458795fa14242d1801d0f4a007457e85090f421cfc37b886511522bf428481c30b4600742c3893512ea376c314856f06922edc3568822926b038c20d8de7176e20ac411882913b21cec4fa87a3065209cc7658d290cf619d45e3845702ce12ec57f4587922223fc6f3858691531cfc17c88ff03862d9c6ed46f78e7e24d417c85a3038622a444a88830dee161e6ed8bb71c3a208c2e68586926b22a443c473f8b46190439f8aad154611dc6fd4891995222923d0cafd0a1200743d0863f08ee040a3e1c56d12c617dc2f780fc8f431e842848afd0f862194448890d03a21e7a486c5a30386083a3cfc3750f3d)) (q (ReplayFast.packedGroup 6 0x156a084c385107e038c27b811f11661154184830b0c460ae469e857d0c0621a42c38bad0212167c41b46998d32004c52c8651100227543ff881f001200440448043007e2c7c430846509e228d43f0829315a2142c21d84a5108128d641f82ab0086004c004803f002228d46e880cf10092c7e009800900222e8461146998026296409686510012004400d8699163e218234cc043007e119427887ff103e20fc04580890102302c6448ad1147e2e24621869890830224040808b107e28fc5c486271082310e17988a2963f202c36487ff0f3620fc009800900222c7c611c2930fc1302e0448043007e18ac08c4b1f978e038c58f417b823605ec3f04a59802600440048eee82cf051c40487710ffe207c41f80430082212c42b803317562eb42cc859710c220dc42884fd01ce11440b38a59072120fe41f8c0b0c8a1a94320886d007e010416082f3146d3046783868b1c3e13441e34c0b907e00242638dee9813377c52a4c058fce2fe6009800900221f84009801d05252fce0098009002200744024beb8d3e33425f4c08b01120204009800900221f9c00e8bd994aa2f460688013001200443f046998c861a643524bbf816204ba5dac4370ef92e4e03280f7172607b40bb43198cd6251c18c8176837f06fc727490992122ece5d78692972711f45c94ba78cd61a743454b91897219da5c1c16301be2bea4a9c30912a502b617380ac877f10341df4b7d84e2341c662413f81be202c36487ff0f362794085885f027e26d23c1c78302212d9e1548637136129ee53d8c1a96cb18fc23d866095d3187c21d431385322b9c1898ae905c20fb2478c5d91309234e2ec8bb08d4b2d9c35288d316ca23c2469c27911a52dee1ac86b4816b0a5c079866b1b3e0b6c05a8e2710b11a960d986a496e717646494b6785520a6c3524b65979a1a92580cb01128603445e189369603250c58085e111b92c0606889371286176449e81c9017e248c2a78dd884df2a040ed826e89df152c580421f843e13ba097c4af025d2d4e138828505bd03c621780f108d1060619a832f0302261a075c2b9056a05140754101815e04025a8c113015e355a592cb2511b92d1e1e3801901fa33a41a083450895182e30581d90b0923de18188f6964b17c478f4b2181c6106c3ff879b08ae2f1c40586c913ca0ae45a581db03ae052468385868e33014c38c8aea963731fc5894b1989ee106c5e38b530f392c565a3867695570a1468647878c7a2aaa3b0c7610f0d2c16336863a95ff1ffc400881f13ea1a5430b8678916713dc22c44df8d4216545278c8b09063362267c4cf09bd181630288b295fb17cc729408d852e19040468c7695e73a3443e4ad584660b6a081c47f0c7e040a182c30505a6095c34a4ac387720f142ff4abb88e6370253dca7b16250fe620d83f909fa1de44e9876501ce0de422b43f988362b3c22980e707f103a622a845301d2161a55bcbd10d112ad64f389e50c12076c5014217859623cc34e88dc804f009c10b4aa7839a06ec1a243b5876a250c46e82e712252a8e56f81bb039a0d0a550c1931475065e0c9819705850c9e1938ba894cf04f4550434f80920d3c1c94a598806102c76e4a318bde3c223fec4730a421ff463242a385462efa4f1c0d111d106760668d18816b0a7c16e819d016a278a4f6c65313da2d2a516c4190c7528ae0ee800687130e245c64a27896a38aa256c4ad0a192866621877893ef238c2fc8a6693df29c44708a2b0d110e5623683950701276625e8f10938f0694357408d811a07e24d3c0bf0dba0aa24cbc0bf19451aa628786a8932b194c4e38e08932738ec44b48ed81c63a3a467c8b709b6269a40ac3f31029217e09e8e488f3325ec3cc484d80e206f4127481587e237144bd480382d61b0c66447b3972237123d2c0cd17421f923ccc95510be28f233fc4c30bd619fa2a3c547119d1cc66b08a710e233464356c0cd1131079e3348ce8833f079c0cf42e18cda0b82284c353071d0ed676f82e915750d7e67480d4863b007418e4339817a29c40638171913a1eb4573412d802200243f940f397f2031c6cf8171017a29c4064884d13c603cc096431d9d16222217bc297161d077e15a82b703be07745ae42cb8e2203160628509090e0b2c0fe8a71018603446b6862d0f5a0aa208fc4f7023d04ce4c1844b06be373a046c641052e31dc046826518ea289a08fcbb50e623692062c11f018a0c7208fc2f7018b142416580c50d5a200c06282cb0a12047c3cc822b0d5a0ed40998d9d142e0ce21dac37f1c760ed42ce8814876b09f41da479983fa29c40688ae701861eb2356c6ad09060492284c2cb0a121d4645585c1819a02fc538880485c3170417046a7803a25aa2e4c5f102a9111e35388ca87b31e6c75142cb8f4a0b2a1dacea511d90c7600e8998818b031438842f781a222d2062c0c50a1205963d9899a818b059408f8323018a0f644c9879f045633ac18e8efd05ee17243cc8a190ea213dc4f28907076a243218ec1050646190477e831d101e168c55681c3088e034c06183470add22ce2a1857e87b303140b283d913250ca6071832887b3120c2d18aad038620846f380d11b021734459889b05f20f624c9c0c50f4b0a0c353473f81a22262194c9e50f361cfa172cd4111d503160628165023e0b942848993121a070c0b581d11bce) (q (ReplayFast.packedGroup 6 0xfc008841110ce16844288d4100a6218431f865d08e611dc402801b0a16101c236875d0c6a10645c4853310e212fc07d83490ae209e468d465d803e21b441f8d4110c218fc0448043007e273c08c45ab971214cc438410981160eec30883b9003e21b441f808900860104009803f0b1a1a940848851012204b46a0841110c2219c31f85ab0cba1a8408c45ab803e21b441f8d4110c218fc02980890086004c004803f002211dc00d850b080e11b431a8c850ada0d240d083930ee605aa048c01f10da0224021803d0026002401f8011150a006c285892701222182084c08b0776184402180410b1a1a940848867082320fc0ed8bcb0fae29d43ef873b003e21b40458089010200247198b890a6621c467381a112520aa2084c83f01160eec30880430082163435281db0c12007c436803d0026002400883610ad60e7c1d0853b082211ec24985810036218409687df0fba1f64364873b0f4620940844525802600243f043c789a2138c1e342ad8976342a00fc081011602245ec843517e6007a0b3c043008200fc5b6401f908e004c41f801f055a21842d5812d0ca220243b8880113aa202c36487ff103e1cf44f286990a4a0bcc34b8cb5003e2184021803f09e2119423a88510ca220044ea850f10ae212c3ff881f107e1a5440586c913ca00cc66687af0f621ed4383816702e60b7c088825b00923af20b3c7af003e2184021803f09e2119423a88510c0620044ea8ccf107e20243b8880b0d921ffc4f2884b10ae00cc027810d0222027c1c9834b06a60d443bb8d4f10ce183c15a816710d11a6600f850f10ae212c41f8861008600cc01f828d19f62b2c7198a3f0606254466680db09e2333c12d87af0f62119437982df08ea048c42882d7009e16e40888777013e303a292c01f0012004400987e1055a218404580890102010c020803f171224a45f588710a4a119423a88510d321e94434864308da18d4318859305b6171c30847a58ca220044ea8ccf107e201c3d389f50ffe207c00f850f1096215c0198bb70c1234a40a48309199a1ebc3d8877705be1744205861c8a4b194440089d5003e002400880130fc205fc15688610ffe207c27886930d3221441988475008600f401f8525073a18241a48869087a106454b46998ca21ffc40f880113aa1a4c30182ad10c2010c020860910d22eac43385d9132916ae01e803f08f2060c08d42ad8026004400482ad0af300743f343bf8026002400883998fc2004c67142ad803e19443ff89e500120044009880113aa1f8441f80c7025a038c2d583bf10e229d45658929055a26bc4338a9d15ee20da156c651100227d400f87ff13ca002400880130fc220fc063812d01c616ac1df88711a521e6c5e384fd0836115c40586c90af20e6415643bf907e004c00480110d3e3c641df42ad907e038c04580430082212c42b8699137e0ab443483790b1a1d8c30885b10eed0e6641f879b178e127c27880090022004c3f0817f10a2106c07184570646143c42b803307321a7c43884c30a021a644df8309055a21a42cf883716fa10ca156c9e713ca280c156857b0fe91a6642588570c0e182450c45798ca2004c0048011100227543f0844d0f49144e3a482ea8933275441943bf9596245a00fc0090022004c3f080c7003d041e04c8206803f20fc0838291051e188c24c8861002604b432888090f7e20044ea880b0d921ffc40f86990012004400d83bf1c5a1a5c18582af01362534045808901020434024801f10a210f42388a54877f0224040808b002600240088c0900260024008801b107e041c1478623025a1a643258435093620fc328880b100229d44ea86c90ffe212c42b8a35087620dc2898f1712a63082083c0130012004400d865117a2201408388090f7e15e443884bf189e147c25f883f0ca21ffc40f884b00662ec427a84fb079e0efa2bcc0130012004441f865110022f4432586990936126443087ff103e27940208909122e38cc4a88a3f0c0613c45448635083218ac57a877d0af21a92544c03f15821824352490980260024008801b025a20fc3288bd1100a192c34c849b020e126443088070f4e20243df87ff103e27944258033053219ac5688a89096a12f425b891d15ae2bac28e840d1212037c18582b695d7010442580330a22187456386071c5221a42c888369513004c0048011003619445e888050c961a6424d8107093220243df85190a3e103478784f10ca220044ea8a750ffe279c425803309ea13ec5d7838510c2215c019803f15112b463288801070a218440487bf14ea27543ff89e710ae00cc01f85cd123a12d428c851f09f613c42068615151328d421d88370832187c5608d590d4905ae0298aea820f004c34c80090022192c3f0810701a2126a083c013025a05ac083883f0012004400d816302d212644308651100229d44ea880b0e3a1ffc4f389e50d3201044258857070a11c44028c9f146a20dc5448ad110d22bc44338715034a26741298b5c95a320fc425885700662bbc0ed82530db61b4c3b383770b06187c2a18c26951320fc020884b10ae081c0ed8b6b10d21c545788866946b010401e8011041a08540e1859f10ce2154352416b907e19443ff89e5056e004c0048011003604b4179816b1512211a24cc0130d320024008864b089a377c24c409b82d2026a420cb370046) (ReplayFast.packedGroup 6 0xe72019c44d0026004400481050f8e007c2d5838502f6125c208401f8b5620fc04580890102004c0048011003e11dc241848d09221f9452a87c10fe6038c20d80330f8e05ec02987250fb500ce2d580130022002400f84910fe6020404580890906295400e87e70d42123423b80330fc9007e00f80130012004424580670b560244009800900223754350805907721f042d185970fca1f6c1b78167024a362c3fb8b71168a176425a8b7680cf004c00880090b5600fc01e8be9150a1fcc3e3883f00ce1f0435284df1a820ee43f246a58b562fa403386a1082319943308daf0b35019e2d58be90d4200fc01e8a850012004c00887c70122010c35287db082216343af80668d4b16ac5f486a116bd104641f81db003e104444385cd0fbe1f5c39d8a751c6608ac14c82a903422b6a2d5c01f10d915d643385ab0d4902d62ba80b48f0f1e1c35244df89be1a92277c4ef0d4902362ba808c92532a8c35243958aea0e52486c57513dd1d063a086a485fb0bf4352490996761a92438ce0b0d4921a65fb86a481ff03fc35247558eaa1a92072c0e50d49218670d86a485eb0bd435246578cae1a9242bced90d4921462ba8ea084cf099c352484b9d9a1a923fcc7f90d49211e51086a484a3094435241f383e61a92375c6eb0d49162e2c586a4907725e4352483792fa1a92031c0630d4920ce56086a4905f2e54352482194de1a922c8c5910d4902de05b86a4822f045c35247a597921a923b9cc5d0d491b4636886a48ebf2d043524397872e1a92393cbe10d491c1e41086a48baf175c35246ed9a4e1a92374cc9b0d491a663af86a48c8b31ac35246438e4e1a9231ecc6d0d4916ce2d986a48c272eac352400b8aea002a2fecadf0d4916b657886a48b532a5c352459f949e1a920f8c1f10d4907d60fa86a483d707ac352437d86fa1a922a9c5530d4907be0f786a48b2b1654352459d8c861a922cdc63d0d4916662cc86a48b2f167435245938b3e1a922c7c6450d4916362cd86a48b13165c35241fb8aea07ea0fcc57503f115462c986a48a97163435245398b1e1a92292c5890d490f6e2ba8612877f154435243bb8a961a921c1c57507050e062ba85a8846f15d41c0412d8aea16b2084ca390d49024611b8109003e21b4009800900220244248848308ee04b44028861003a211c35083bb006620da1ddc0130212007c4368491025a00440048483100a11dc430841b107e038c11b885100a605ec39288668123007c00980090022024424543b9803e273c43640918022042404883df07ce007c43686a10a7205fc2924237821202441ef83e3003e21b4021803d091a0e72084c09107be0f8c00f886d107e010c01e80130012004400d810910a20e741cf847b0b4e166c2d08861106e1a9459588668213004c0048011003602441f183e70776007c436808b011202041dc8a551576218411b85f902120f6c41b423780260024008801b080e0efc41f801f10da020404580890772295404883e707c62aec43080e307d617341dd804300821a6443385fd124e21a431e83db106e014c08686e90dda29d43d3861d0c06164c29d8e411a2a08da34cc5ab124e1a922d5c01f10da010c020863d1aed0ee604880130012004400d83bf077216ac43885f91076007c436801d108e1a7443384070b9a09e441b8be10d4a197630487ec8b57219c020803d0ce634142fe8a65106d0ee6048801f10da01042fb883b121a09e441b417b870a007c436883f0556010c0fe8d4112ce21a2048c01f00260024008848b00260024008817b0036024441b801f10da20fc04580890102010c01e83b910c2197442885a70746121c2498805025a2c6450b85aa8cbb05ec1dc8861012220dc00980090022006c1dd83db803e21b4045804300821844493839710d10ee600f886d0c7e024441b8013001200440bd83bb0772022c0448043008200f401f86110a1604641cb8d6b08f61a9440288510c120f6c32d821487b7004c004801102f6006c2038091106e007c43687cf10ce1fb43f085d91c1e21c20bdc01f10da05ec16589cf108d05ee0488837003e004c004801110c205ec1ed848b85961f9a1edc01f10da120c26983b901121a84330850d16e20f6c297417b803e21b40098009002220140b3848d092204b400e88470d4200ce41f80e310a2007c4368041007a212c42b803317c2257c53286a510ce20ec70183510bba06bc0d38d53164d059e00980110012201400f886d17f2211c6ea805910a216742d186a51ac6219a048c013002200240488c04823f0074611410984f220ea048c3bb0772007c436808b0c22042404888690c7a166c2ca885110ce059c08f86a10cc1059e00f886d012221a42cd885100261654433817b025a014c41f863d0012004432d811f139e362c430880501c60d4420d8a04823f20fc009886902f604b400f886d01160224040884b10ae00cc00480110036142c203816710c213dc50b811f17120c2c29988711b760a14708417b803e21b4044803d0026002401f8011150a006c285840702ce218427b817b091620141a8841b13fe12d425f8b0310e105ee0098009002200fc01e817a812320fc00f886d0112010c01e8013001200fc008860903b619744178a850122006c28588510b42124c43384651796368c430465d803e21b441f808b0112020402180130012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdfc2ce827d100624ca13ec3af00ee01f41d383ad00f609f428a480387e60fd422d89890d631ac4349445b8d3a165432f43d987b2231c22d891b17aa200a22dc3d9118e116c14b8c5f100709e4472445b87e6240442b8a3f0d6226221ecc3bb153a1664538862d053a009418b877284fb0a0c13e88c705ea2392099c9af12660f6409985930506231a1ecc9af126627041f983f10b3a163c4bd8901115e0be44e7882b105225dc39d87a308b624ba099c9cb12f627bc4bb89c1135e24cc1f983f101a6030c065811f110a0a6c2a988030ca204cc3ff83d90c75272e4d78933138227bc4bb89cb06fa109c06580d3018621740f9811e93df26bc00e8932939f0fcc1f887b29397122424088031109270648689af8a6e26242cd858d0e35263e099898789aa1a2a29bc5370c9924be06588848a6f24bc3ff43b987721c9a137c3f104dd0c9e09e8326867307f419c40f188fa03c2099c4810265143e26a8bde892b143c24a449b8a1e126a0c3c50f030d13ae28784ea89cf143c27344e58a1e139224bc50f092d105628784148a17143c28544e98a1e13a21e3c537078d14c629883c68a6b14d41e3452f8a5e0f1a0c2c185078d05e60bc83c68a0b14141e344cd899a0f1a265c4cb078d14a629483c68307060c1e3446f88de0f1a296c52d078d11e623c83c688eb11d41e3448f891e0f1a295c52b078d104e20983c68a47148c1e345278a4e0f1a283c507078d134e26983c689b7136c1e344d989b20f1a26bc4d7078d137626e83c6890b12141e344d589aa0f1a248c491078d1a8635083c688ef11dc1e3448389060f1a0bfc17f078d1a6e34d83c68d3f1a7c1e3448189020f1a374c5f30dd104ce31886670cd204ca4bec59d06fa14e24bcc0530722259e7578652891b12341e341e9883607a24a6c4bf1a261edc497c81f198513e61f983f107de11fc24884f8925323f44c044f992f60f1c25f841b09f12436165893291fb0fd41f883ef0a7a0d446e148f787e60fc41f7805307221da4470c79b13ce114c30f857e915f0be4774457f87e20fd42bf474186061d02436c85f19e9219e34a869306122b8a1cbc1db1ca102de05b83968cfb14f43028c3f0afe1de412d867c90bb16741be8dd0849b08b42f7824c8ec3163c6ad405980b22c821adc3cb06b61d84207483f8c061542417c9cb0159204e2d283668e4b164c417467f8ca220044fa87ff0e7a279414682e706062b2c33c894b0cfe02aa386c53d1c462b6a385c49314c11b062a783468d4b0eec31d45d7818624a22e1c1ab1835108e34e85a7166a1c6c3448e370c5a108a2dac15d066116ae154802d0d3a277c0e78e6b0326290c51d40f186fa03c21b5ca5f0ca504ce1b581328543154c15045799c662b2c0f180db0e190a862c782a10c7515d604582dc8a8f07442a844df88162a02245c3610b4215aa234c0e31595105e5cc82c2878f22bc2a382790b6908be1ba8b8d1be62c9a0cfc2a5045e067a004c00917250c6600483188787002455343c1801223da018c0090061060600481808773002448643b780121c2a1d1c00911c10e7e0048e7a82ef00240bb439d80123832043c009010d0e6600489c086df00244c7436d8012175a1b2c00919950d3e00488fc868300241a0434780120d1a1a2c00907810c860048a82862f00241e1417b80120d12092c00910b9046600483b681270024497409180120c5a045c009130d02260048092810312fc5c7405983562f02021c36501ee29f2020c3bb0b2a15ba01fc37719b900ce27d8cc70a31007e32d87728037100c1a7401394d211a2008c61f1629002601f80330b56004c008800914b22fe43f3801f003601642d387c1080e168c3ed8041107e0aac04580890102010c32d8609124e1f945a78a550fda17342ec87f71cc20c84197403f8026002400880330b5601642d387c10082007c00d8089008600fc49381190fc901666a28032808300cc2d5808b008601042cb859b072e00f629c85c30c2100ce5e88009002600443e38091011602240408a55006600f43e0836d00b2004c00880090af1016600f85ab0112010c0098009007e004434e87f700b21fcc09287e508fe046631f8118824b004c0048011003e006c25f841b124e37842ba40598026002400885ab0d3a1fdc00f801b097e20fc2038089008600fc6828b190fb615d43f286090c7e292c08c84f10cb611b464285cd14662be201ec0810116022452a80130012004400f801b0b5620fc5f987e70d3a1fdc01e847b09261f9458c87f2807b024400f8081082e16ac021803d00120e8c2d08b5a8067004c00880090732002400980110f8e00cc3f28059024a059e13c87c4824b004c0048011003e006c2d58b090f82101c048836d0c7e0204045808914aa010c01f81c918be18dc31986390ae2298c23685cd0fee13c425f881280b3004c00880090102022c0448a5501221f6c1b880590f8200240088013003e006c3f0835100a6101c68283930fee1dac36081a103560aa43e28633182101662d5847b00b100ce0098009002200cc3e0883f0102022c0448a55003e006c2d581250b42197c3138b190fc21fdc344868b0bda0f1a092c0130012004401987c101021f1c00f8091008600f43ed8371024a105c1cf41258b5600440048013003e006c41f80679656163202cc01f01220204021803d082e) (ReplayFast.packedGroup 6 0x24360bc8185011124067538acc91fb014c0b58a91035209ac47bc2770a45239605e80c90f962012470c1db051a05ac52282b4918f098404448af866a0cbc0c2808a8ad7123423b837e83af163c0eb40618996136408f404381ee060c08d804300c2024458744af895e142a245c1f51ab90fce14b858f0c75031632580c485c30a6433582e107da2b9a1b4c349145a10e2137c5e11761057635a86ba82a3180c2924031812e1eda000cb310386000432580c507e62cc41b486690cce189c31881cd037600c40ae88bf181a1a743308109046e05420aecb31039233b459881bb006207240e6800107e60da433486670c4e18c434e81090cc208dc13781518232059c05e80af092e11b4285815d02a20cb2018c00107e62cc433486670c5e1684245856b19d200c233ec69d0c4e136444684910cc1122e00083f30c5e122a03bc0770cf919fe03b867e87f301dc1fc48a780ee2d4a442c077195d220603b8aaa864f01dc193486780ee274a0efc07703bd1c5e03b8716861b01dc186486180ee2ea2429c077127d211e03b8bfc8e5701dc395481580ee314a401c077196102ae03b80aa8fcf01dc60947dd80ee360a3ddc0771ab11ede03b8cc48f3301dc4ce477f80ee33ba3bcc07714791dde03b8880898b01dc262476f80ee309237fc0770dfd0ece03b83b28d7301dc35c476d80ee1dda3a6c0770efd1b6e03b86da85bf01dc16f46d380ee1b4a03fc07700fd1bde03b8b6a8d9701dc3bc46bb80ee1aea2fec0771841175e03b8be68af701dc61b452380ee2d7228ac0770d9507e618a819303f110263a087fe86c321840f78a9f06fd075e0f7884680032cc40e1800118961d5a0b3c69f0811000659881c90cd633dc03b851502ce075c59881c9037607340d0827911be1f1405480bd10ee014c32987ff101620244f2871d0ee2081c0e8836111b20a3418182b719f62d2c142800113b90fd6562841b0f522b8a1b0c6270c6627820ebcb31037630b20b3c361166207240e185231662070c3358167117a23142c481d707ea22ea0b3cb310cd607240dd81cd0386059c2bd858904f2236c3ae88d882cf059c2c4857b84f2238a0b3c00b02cd145659881c306d2232c0e4884886c32cc40e481bb03860fcc1b486690cce19ac31786730ad600c467480bd07c20d84014815f017e229428a85239876235228ac64d10161b2444b8b0710e514360e88d5c8a131e443cb881f0ede2ae422b44f98d3a1f3a22bccbd197e101c1c5839300a22a021fac303146d0da61f986670cd20da43178571005a06ec33486670c5e0da42b883f5018604621facb2f0cd2199c60681c904dd0fce59786690cce17cc2fa8c0d04df09e45fa411f985233a400c80fd023d075e0058756800323ac00081d704de1d3428488e287e323bc75b88e300a631ba1f7c3d91a3e23bc34e8b7311e90f6605f80cd074e00745e687e6878f10d432a8003144e20021d7c79b13ca106c07187f508ae15ec15c43ad803a02fc0668a710fcd0e9e00e88dc8737101c4b3839283d3070c52d4133897e1784715407d9b26226a03dc413030a0f1a03bc523073625dc099898d0c9601dc4a683d880ef0fcc4b4839b12ee04cc4c683f107de175c4638077097e344c3db87bb0f361db440a839112ba014c44240778a1a0fcc4b485d7118e0ebc1d683a700fa01ec03b81e909f20fd2286c39b12ee18fc65b44f987e625a41d783ad074e01f403d80770cc213e423b879883d30fcc4b4839b12ee0ebc1d683a700fa01ec03b88fd03d2166c286879887eb042428a43f38c960e6c4bb8133131a0fcc1fa83ef0bfa0f6425f8a4a8bfb2d944bd839b18ae25da0f4c39b03d225da2ebc385073625dc393895f125113e61cd89770266263447b888509f219822bfc59b0b1a198a1ecc9890d4224321cdc0d1114d09f62c484810bae0d8c2fe83a10736070c0e680cb1c4104ce0998933075e0eb41d3807d00f601dc00e827c826704cc34f83d90a4614de31f850d88ee1982204c4d90d1d04ce0998a71081104ce099850d07e62eea286c8c707b20fc44c482cb12661a744ae8b65110a25a45ed8769103e04cc1f98ca487b314dc4bd81330a1a0f6440189890b4e1bda29bc133115e0f644638daf0a6e0a0c499453792f604cc45789810a7a15fc3ee87a30a6e25dc4018989090e1f644128949075e0e9c03b885307ea1a745288867120122be1ec8803131214344bd81330b421bde493896887b304cc4bd850d07b21edc401898907e60fbc16589330a2e1a7459a8d8e8a6f0fcc1f88dc48a1b1434291c537131114364bd850d12661a7c29188850b6b060c19a452392661a7c09983af075a0e9c03e807b00ee148c246848312d225dc47b88fd118e257c28a452392661a7c1f983f10cc2189c34584b509aa365c4bb450d85961bdc09944ad8a1a1a2c25681510b69143626585230b6a1432401c13312f61bde59e83d987e60fc447041e987e60fc41f781e884fb25dc06882fe826714dc09983f307ea0fbc4c482cb12661a7415486330d121734517413384fa04cc4b483f307e20fbc0d0853713120b2c2cd89330d3a1c9c33088c707b2200c4bb89f3110a014c37b885782be0cd2401c3f507e20fbc1a88e4b07161734581876b096a2ffa1ecc3f307e20fbc241847712ee07a44bd427d82660ebc03b807d074e0eb403d851507b2)) (q (ReplayFast.packedGroup 6 0x46c05d89a3015212144cc8c61010a358c0e189aa815302ec1c280a8817702ec248405f98c2082402f8091058102ee3208a8b010a0e144288927017505ce23f8e62821f294c4fd897281d30194247811a8153032c24a408583de0214106805f015102160f7858f0152021414b80bd036607043d08317068e18442c540a9852e0db204bc42b02f501362a981eb12f9006e00d88b70ca2013417c801d11562bfc174805993ba2262026c18910e6038c32887ff13ca2b2c44e829910161b2440f88310482013444c805911622a7444b8097115602a44528053021e331c07440a9912e2ad413e4097831221cc07186510ffe2794565889d053201644588a9d112e013444c818910e619443ff879b178e140440586c901c620c44508241012e254c42380a881d3014c13580a984ee1edc0874097831221cc32887ff0f362f1c280880b0d922794071883104822d2c1d78309086609dc3db4059809a22640c4887301c619443ff89e51596006c45b889d100229d43cd88a1048211342f38bb1012e06ac63d835d0e723b0c30f845509fa0164262409790e60aac44b8a7115ce1eb408080a9018602c40598467115501360c4887301c619443ff89e51596006c45b889d100227d453a880b0d921e6c41888a1048208e404b867917620bac3a387490e961c1402688b101d2358444b404d8532202c36480e3153a225c086810b027e01340b940e981c633cc07481ad04021ad2074c55d1d86187c29f86b909fa115204bc0e30ffe2794565889d0532202c364879b0bb2177c4588a9d021a025c44b804d00a6108427e8953156a03a200dc18910e6038c32887ff13ca2b2c44e880113aa0904335801b113e1a7c34584b51742143a00dc18910e6038c32887ff13ca20243b8879b1062228417c8329137e0aec4da857d04b6140427e82870da62ebc2c3801b011d062618e8189048211660c184538d3e0cd20c4c8b703120c7644f810501960c720c4c241030630d4328880113ea032c4558d2913aa1ffc40f879b0d2a2edc30388311142032405e89fd0fc206243e588b11626113e1ac83f887af0d445e086ef14b9090627b83d704821eca1ebce89157e038c32882410ffe1e6c45943d5819a06ec3f942af9602227a120c4f70ca21ffc40f86931c6a20243df8801048227bc27b879b055e279c4f283090616161c229857d089d090603f864b0d461b0c32688090f7e38d417c82f304820cbc44f424189ee372c0af807f1c6a0be417982410662250a120c4bf01a21d4203fc64d10121efc03f8a191c6a0c2418582f913de09020e2c1c51025027e04f851883171ae43d5818a848313dc3ff879b1d02113419e88090f7e207c1208587170a34f4176cbaf10c2239a120c4f70ffe1e6c74088090f7e27ca0c5c4c90a2d026e430851c80ff286471a8309061613dc07186510ffe202c404879b0d921efc22c809b0b0e2bdc27b80e30ca21ffc3cd845913ca38d415782b91432207c22a8d3d06120c2c74088090f7e202c364809b00fe1c4c3bf87450b0e1084226833d0e5219cc18182f903c630740c586c3175e0f541eb82ed04821caa2bbc0cb11c90abe31182af08a9113e22782b888a7207c3cd84f70c3e15dc229444f889e1df22bbc5771a79286627b8bba86730ce46f546c38d863b8a502c0cb01a61fcc538887493ff2b9c495409f813e145a4f9c8611b9527be27b8cde93c3030c069811893bb2f3432449d38c9a1ffc40f8ab9115a1a5c27a86950c0632fc40487711062228451b81ef197a181c76e8a81169a16446dc88a487f7270432687ff13ce1e6c4e986470b1e22b45e584f703a20fec56749d393a614345e549d3912e273e0f78d5c93831a7c499c933065d14b6166800288cf119c328880113aa0ab44fa87ff103e279400e889f114234a404b88ad065e0bcc4e58623051e14b421e44678ca220044ea82ad13ea1ffc40f89e5003a227c4508d291382227404b89cf1396310c23349cf803a194440089d5055a27d46948097115a202c36488310c460a3c21e852d06160c241578031821600c4086452d8ca220044fa8d290ffe207c41888a1146e1a5c34a84f10c0e20cc43383531149025e40586c90ffe207c41888a101c604fc085810d012e1edc5d7852786121a52233c8a1115a272c179832d0a4e14b423349cb8d2e1a5415b8607028e1ae45eb49c1851a33ec1818a3f12a22d2c4e08502939319444e484c309760c0c32887ff1002279440f89d5169633ec34b8951199a270630389af8d721ec23b0c1ef0ec1267614e8df6807f038c06f86bb0a461d9401f446b8a7a06ac2ee846a915f353c04782b501b6074c35744ed8d4222ba0bcc4e902f206140458089044e0fa416c84ab09d926360d68c2e840b19344c6880114ea27541028ca1193e27645c18880931b202c38e828510021c54364898d034a09c44bb498d840e09c414281d312ed262631c829d002523c653a89d511e11be64ea8a750df126063048ca50c3a25ee27883ff0a5d25de291810c92d300047094937859624da4b3c0010d11257617386788d0f1364343494d9b7e2b1a4a4c5a7091a199249fcec9111120160578e9c8ea320143a888ca92670244424c185066920164028848925f17fc1e284e692530dfc292491b83921a621f2c3bb0d320f942b848c7829e231a402cbcd17ba20140e382731155) (ReplayFast.packedGroup 6 0x31841ef82c6858301ec47180670b1e191c53f88ea80f70cc4630807b05820f7e0c9871080f7035c1ef88eb00f60a1c20d80670c9e210c3ff43df86620fc4630433180f60bcc19888eb1572209451183ce8663019c03d82f318c228dc14f830f11b6019c048809505e6068414388df10720df432887ff1002207c53a86950d2e32fc27884f51a660c04477825505a31dbc369407b98c2019c14f8ef5066211d41ff82f300f61a7c47a8a3707be1bb425a830111a623ba03dc29f07fe0244198847500f613c403382f305a10ffe630833107e3191c0cb82a3005a1f12198c33110020f3a198c8eb1dea31840d08287053e275453a802d174212d41ef83ef06621a7c47a8d1b1a3223bc67387f887df0a7c0bf889887bf019c1438435053e0bcc18a830f121a000c45c8a3701510f4e17980910d2e1a5404a84fd0a023b1a0a6c14d011103de14380d701ee3a0a1e7c64d00cd02a60f785930151056e213847102b50ebe1e983cf07250e76240846f0b5e24a21c3c0a10e550e0e34f898686db1d544ad82c286bb14f43048b430ab60e1c30e431d884e18ac14b80cb101e0e72150c2a107390c060dd8d2e809b164c026408593aa0a5c15480bd010a2c4c4774177852e1e8406480bd18a21f120adc37d0b52056c5034173877e2c12033c06702ee23d444c8173097e278a0b9c06711ea05dc10488ef0bb222640b988d9042a237c41c86771022207440b881b103e1b243ca87cd0f7e1ab468c829b01a20aa447481a113b2342c6918ca110da30ca172c4870afd056e0ad850a82e705cc479873f11d205dc1f78898857b0254048417382e6238c47982bd11de1684584866511d6121c18088e8857b0af40b988e316ca23ca15ec2bd117205cc471817711e623ac17288e9090e1d7c5288b2b11b10b9647582e5063a2362172c8f305ca226218ec06711ea05dc58c82148603019c47a8177042a23cc58c8c8e857b05cc47182cb11ba23cc2d38665090e11ec47488eb1132019c47a8177042a0dbc58c88d882e7019c47a817711e60e140b988b9057a23bc52088e9148612c439342bd91e605cc45c838502ee04243e7863f096105ce0b98385050e3adc104c7cb0e2105ce10a805302ee101c03388f507261dac4ea8e2f050d019e0b98899057a05dc10a80bf033a22e403380d1019a23a43e2829b055206841f8419d94e20672033c673041223cc5b288eb060223640bb82bd11de019c595859a80cf19cc10488f316ca23ac18088d902ee0af447780670e350c0647982e5817e0854082864118c20a5c5508710857b19cc1048899035b0004344868b09a20afa0bbc8f3053e1a840d6810905ca23cc180848311d211dc47582bd11ea0a7c35081ad02ee22e410a811b11c6014c2cd81051d6e1a2c65584dd11b20a5c2d542e591e60c04241847705ca0a7c35082bd11ea06b40bb8215020a18cc00086670cd21a0c5fa83df055212b401689df0a6a05fc06a430191e60a7c35081ad023605dc2cf841085cb0a7c15e88f506020b920d6c8f3057a23d414f8323035a2adc15e88f5053e06b4180c6670cd2059c5fa41ad8b9a23cc0d6847711d6120c474848d11c60c045b488ee860323cc18088d9053e1a84647856918c10c062e688f3035a120c474848d11c611dc475829f0d4208540718d41045e22e44af88ee835b23cc14f86a1042a237c41c8a5111b206b4313863f11d6038c17285cd060223bc29e831d11d208bc47189491172221c0ed87df0fae361439d87151a9e0a143bf82ba863b0af447a88f3053e1a844c34301853e23cc15e88f50d4206b431382e5057e132c34542e5857a23d4479829f06462ada0d6c29f035a23ca15fc5ed1a110af6479829f0d420af433282bf11c6169c2d0858d117223bc3508a51042e236215fc8f3053e1a8415e8665042a0afc45c85a30b2e23bc2ec853d0cc2294431f88d911d618245a283750faa374c3eb83ff09e227d4500852e857f07f41c282bd11e60a7c35082150822294429b810905ca236215ec8f3053e1a8410a8477091a23ac47182bd02120afc45c8d411a3e236215fc8f3091a0a7c350895f057b23bc15e88b911e611dc475848311d21234471829f0d42358c39342bd91e61234471848311d23adc23b88eb053e1a8410a810503fa014c65588d9191e36bc3fc8710853f0e9c143c73f11d109f65d3853307ce24ba10bc1db0bb2221c5d289e70fb212d43f588251301085677a88768413085c47a41ed89aa25fa0bbc72711e505ce16588dc823712344344115965a1bc2089c29f1ab6216445140c1818202b207fc58f03de164c6ae80a9970e0242042c0c9039206ec3e2405f852e03fa004c05f017a00240428c6101522a640fe875710aa1f6a077ce5f115902a60e08c6080bf06cc630400990ca002402f8c61017a270a053c69d0cc101d625f8a8e80131904630808500ca00242d3894f0e16124c1c18ed080bf01d407b864703da017c545817702e6046a03acc6103fa02a4077830100ea02142488927014d02ee29e8c54814f02a40778e9b18c101d605480a7022601d2053c115015101d603a8091065901d605d80c70152318401680ef070a06f40d98119082a01d40534201862e0d1408c84eb168d02ee054832d057a0afc10a8c61005a02a40778385010a02ec0d6c6a10cc102ee3f881b5070102a60f6817700be))) (q (q (ReplayFast.packedGroup 6 0x97479041ad88de0f020cec241111503de30483770ece03dc56380a10db60c2c5db40f78ba6178c56e869281572644120890480cf0a1c210889900ce0e9c46e869f042a10d40ce406780ce08244774067842a1cfc03388e880f719b41528ad480cf019c03d88d90ca2201c3d3880113aa202c1d380f70ffe033c40f80ab05e21d2446f8839193e276435c86070b9e229c34a8309070d055631783bf0d1238dc2ff411d8b8e098a055c42100ce1cfc474807b11b2237c41c821502aa19443ff880b100e207c36487a7023a12f425b80ab0b6e033c5d78bb30a221872067c16306161002055c73f042a0554474811d096e12f4067807b11b2019c32887ff0e7a279446f85cd123a236c146830301562b2a08ec0cf04321cfc474807b11b2019c10a81550ca220243df880113aa1ffc40f873d13ca0e9c46e810511be20e4615824711b6247417085cd023a28740ab84a3035a05a477541ad80ce01ec46c824111d6194440089d50ffe279c46f8839132a2764220843b1706238c1ac84190c3e2ebc419858103ba214a067c2190e7e23a403d88d900ce08540aa81ad0ca220243df880113aa1ffc40f873d13ca237c41c84b51856091c46d889909a20a643408685096a019c03d88d9048223ac32887ff13ce138c5fa82bf019e2b344d340cf8ca220044ea859d077e033c51242bf8c0618242ce83bf0b9608cc1d14247851a0c0c65e8cfb1c660b541698951147e12842dc818f169a147c0b4857a84331cfc03d88d900ce085432887ff103e1cf447780011132091c15f868d096a13445fa854d0602236c146830305a6254410c833286031534000806702aa01ec46c824111d623a4328880113aa1ffc14c8a9d11720f1c2ce899d06d20c0470a43c793ce18245748a08857f1cfc10a815500ce01ec46c83a711ba06b4120889911de000447586510ffe207c39e8685057e10b41e388db02520b821e3c28d06060b5464c8a3e835b1cfc10a8899033b055403388e9035a23bc1e384b509a2138c5fa864d100227540ce8b1111c50676033807b11b20e9c46e81ad11de199c34485bf0b7a17341c2819d082a0cbc1798484833b06b44778467033a22e220ac07b11b2038c475806711be20e43d28593040a22e21e3c1ad11de0554033807b11b21a2c5bf86510c62189c18183c70ffe090451b88e313ca207c4758493147e0df45ab415580ce23a420a88ef08fe17340aa88e308cb194c40083f193aa26520aac3a711ba11fc2e6841511de1a7c03d88d900ce23a41c284810ca61ffc40f83f101ae038c475847506fa11942d48ac309e218c43458e3709ba28fc0aa88da87e30e9c46e80670ca61ffc4f2869f07e2124e03d88d915962dfa242c6530ffe279415b828b16521ce2240c07b11b2019c1d388dd11be20e429e84670ca61ffc400832f13ca29d41798adb0ab6068401182a905160adc15a80db145511fe1d388dd0d3e059c34786890996199c5fa4415874e237434f841512cd119e033807b11b2194c405871d0ffe279c3cd89e51002237c41c8715159a06940718bc70d2239ca22ac69f09aa199c34541a583b62b346208e5706ee1d8c45786af1a9e09740d282b9020e00fa21ec42710b910ce34f898e885712e45c5415b8b3a056a210c8f501ee0a1a20ac2bf09960212200c0df028613ec0a543ff89ba1a2a1d3c3a711310fc626e8898874f034419183a711d10f3e34f868e82af055c25743c791d20d44033807b11b2237c41c86530ffe200440489e5103e29d43b88cfb078e038c51f8e3304b625421e3c07b159623621d6c70f0d75096e12d8ad308020e4c1c5804f0afa2a02049ca1d012505462e685670aca054430e413f930e1a3c31886671dc2112a07bc06701ee2f0c1e383ad079e0c8c03380f700f6236446f88391132031c43b865107be2ec440088db05d6130c25d89d505321d1c3a48a9d0d7223bc29f88f1027e2ed21f7c8f110010f7e14689c8870f0e1c30e43cf81ee273403343ad878e0eb444c43c780ce01ec46c88b901ee237c41c864f0ffe202c40089e50d9227d471584bf11323bd443b83a7003a05fc1e382cd079e19d417587490e86229c06f885f021a0adc023828f05221aaa1e7c0f700ce193c4008e2b0986275415688df07661d2c166801d00ce0bac4e643319d4e282214fc2911e2904fe311828f05222dec21e40f7842a019c2e880f714e60ab207bc3311172019c03d88d90ca220243df87ff103e237c07b86b90f621db441c85d9053e28dc652830906161dfc09f8d230a050cc6033807b11b2194440586c90ffe207c46f80f70d721ec436587650eda20e42ec895311de04fc198869502ee30c43bf433191d607f403d80670c1218541bd85b312f2238a09fc65110161b2400e824101c604fc01842c1851e1dfc3cc429f91de17340f4c1e909dd03de0338a7301ed05de34986950616140a07bc4c318b10216000868a80f7021403380f700f6238c63081a1050e0a7c326880114ea05dc45c89c103d223d41a88e3882ef019c16082f3053e0c3c143864d0ffe207c34a80f7062a243421a8003096a0cd434f88f50c2e2ec2042c06700f6238c143817711d61934042880085830a7c19683ef01ef0b0406b806700f6238c19888b90c9a1ffc3cd80f715ee21da198c2c101ae318414381fd079e1b743ff80f90f363a0a160c2970582) (ReplayFast.packedGroup 6 0xb7e43a817905be3c9443e8401861e19ac5de8c61016a0e8c0e3816d05a50b7e55e888904a219344008a75111e3284792887d13aa1ffc40f882d10fe21ec14b8c61005a327c4ec83fd197a32fc5e687790fe602540578091058905be16f8a790e0605bc6e543f995021b6c6dc874c84a30fe4792887d126609421fec17910e90946128887887af2a6460d425187f20944444898709aa223434785f90186019c13c8a0484a30ff444983f90806223c327880114ea1ffc40f89e504a2222c1eb84010d163c64347862f0c4e21ec2e68e3312a22c7459b81d10c06220c1be855087af10040d083f916621a2a128c3fd11260fe4201888f0c9e20044ea87ff083609444fe89d10ab212d478c887b051a1fd2128c41b07fa224c1fc8403111e193c4008a750ffe1e6c416887f19423b141eb82511e321a3c43d85cd02722cdc227856284a30fe4201888f07fa224c1eb864f100229d47628ca10ffe1e6c416887f096a136452e888d06b2282c12843f98d3e1012128cb370aba15041fc40a9815209421fec3fd080b3c9443e43fd8d360ff4201888e87fb1a6c1fe840500ce2c0c72c868a880b0ff42028483111211dc445848d11061a6c34586330552068453d43fd880a120c444848d11060d4423b888b08361a6c25a83fd0cfa10e470f8a0b0f2e019c4ed85c3164e1c9c43a44058d3610044ac4403810a25a41fe440189ba21ca1fec4cb09b2394a1fdc5cd0bc2346c2b843ef839a16241b343e9979a019a1efccd700cd0f1e4d685a311ad0ebe12a861c8397279c7558609080e103420284f709f61eec2a18a7915ba182a015c1cb0ae200ac70c43a786f62a043b18051075e1db21d2c81f09f60c2c09d8143198e052a1ccc4fb16de1b6a1c6c4cd05610dc6238843c86d30b2c49e43618836038c54d8b4a866f038c5b14333899613645e943019236019a170c01901fa33a41a14097812e0eda169c553068d0afe00e899084c3076c623424b89ee18245e38a0f161908064b584bf12e900860108179017e2f34695417984f2019a043c64b059624c441487bf10ae313a010c64b059624c432d88c50b46021c0418020826b000453140a38bb22ac2039cbcd00e61a8405180c3026a071c08c834501a213aa09ac0c3086a09cc10040a3979a0b4a039c4b5066a0b843a88b9b026a13a40bc82bf0a6e0614486852b0a520084330832f0c5a166c17982610552317c1f481a1037a071c051837100e60e9412585cd0602222c43c888f08360a34386430186660c0403e4333919a2314468841b1b410c0676988e10e6636544b642e181a20cd419780c3179a034c22289e104020c5c33081850c5a231c0398c5f0bf6092a100c0d3088a0802169c4e9017e033408c834509c90afe3508a510a520cd2158c2b109b2233a158c01709ba285212dcb4d0c3909662a1893484a309443aa41d783ae163c0f78251082d08be15689af1999087e209853083ab15140ea8bec81c303845d941b386c207bc41b41b18b7a14920c8c4bf0ced00461a885d9002237820c6c1db13ca279c5048a030a8a148a0a7c0531452137c1c94115902e1fbc41286770c3a1a4c25a897a81d306340d840c18b9a398205dc7650d75020e03b80cd017e29c41a387db06860c5c04180bb0fee03042cb859b0ee503062ec80cd066e1d3c29e860901d2257417380c11022206469d811504b20c1c40f821f048e2d32074c0671c760a4c69684bf12a238ac41140bb819a29c405f8119062e1f6c34e80bb0d161a3c31983fc81770e646c9869d0e4e0cbc1798083176e209c3c78bcb03ba1e9c4118a7513aa2094146853d017e29c406683370e9e07f425a84e10b8203643c0841b0fca1c043e08ad915f202ec2ee800681071a840bf833480ef0b340fe88a1116203a445a8083116e17640a786a1129214dc39388a5115a14f41ba8187115627a41a88b2708361f241c6822f1bc21fd44f3840309760ac40c88076829f0b340748083116e22d40a7818794e219220a7c8b10bb222ac25f8a410cee34dc7784083916a22c434e8a710e4e19243a880830d1e1a243198b3519fa18244e282a90b4e136403381a1114a1774725408383fa2684439869d0e4e22c42e68083129214dc4e088a5115a226c071822e8107173434e87271162020c3458633166a182415485a70342392c452408394e219241f3868309ce2b0c34e8e370d1607f44d08e3b065e387c19a814f010628540c384ca835b14f41a8835710a50626241866081d322c40d688b703fa03a444d899315ca0b9c03340e98bb222840748873139a0b9c03389dd11562f0c1ef40e98b8a17641668bc3017a03243f081b301d2229407ac64d06a20fba074c18305560194074825b01ea0624456425b841a2ce419641ad916219443ff881f04b61a7c15f889b003622b4181828d176e254430186510ffe20044f289d5056a07442c888a5035a22ac23285cd0d1e0b4c22941ad884e06b2169c4b50a1e14a41a88c810781096e15f889b03fa26a400d88ad06060a3445088310ca228dc3ff880b100220244f2881f019e29d43b88acb056a28fc4a880db03a2180c3038591114a096c1a88355069a109215fc1fd14e231843d689c1018622ac1fd82f3012202544e942a5861e02d43b0428788de281a131c88908de222a123c4f50d25086611f823d15b5085625b84388413)) (q (ReplayFast.packedGroup 6 0x194c198880113aa187c55e8b611111026650d8da880ab18240ed800f0ca61ffc4f389e5137a0cc42a180551406051417988070f4e207c316815704a220b443f8397048e0c2443d88a305b602642e6825a8133055c34684ab1ca608b40bc40558ffe207c128882d10fe0f243498309050a29e2007c15704a20b1c43c809900aa029c00785f31c6e0f8434e8893033a047429d863707762a74092411d8ae226740dd81cd0fe5003e04c8055014e0b1c43c815704a2394c2f6854d12d21a74449819d133a0474213863b05361fcc0e6800e823b026402a825109ce047414d8ce2823b026402a80a71ca6047443d82c710f20c0c4b4869d1126094451b84e702ae15340ce899d0c762a741ea85b30886385208ec15701320154053854d04a20b1c43c89690d3a224c0ce899d144a10641e184271c2a22241a4836a80ab02640ab868d00aa223c2f68afc81330b1c43c815704a20c8c08e868b00aa1a744478893033a10b404c887b0532289454e86a50a76049643a86090661026612882c710f2224c0ce83c50606026451b83bb0b120df43b94099858e21e4181842d11261a342e68251105a21fc4418407129a0eec352843105361fcc06988890936193400987ff10120dcc40f87710f7e254465e8cbf07160e44303834b013205ba08ec4d110e5015616381570d161a740c5889300aa21ea053c88f058e029c092869d0239049614c81571c6e1a247298e1f06261bd208ec89300ab047402a40a7911e21ec0c5819b1126029c22281248337223c1d3887a83171a741d38892824b055c34581251e1629b470f83fc824b062c441865f04a222240cd8cdb0249062e32f858d0b42062c447419b858e21e443d830304a2055c34485cd1b1e101c4a6872708b621d444783510a1211020c5c557058e21e40ab86890b9a09440c58875077221ec18184148317222432f855703fa36bc5b2888b08360b1c43c81571b1e10ec130879082af189c0fc412595ce09f42998ba7038e17e4121812509cd04761c282511e4a21f408e818b03ae191c50c888a823b3c9443e8251033621e408e819d10ea16742c981f9074e193443d87ff13ca207c43c8f2510fa0a2414c815685130df42ce82f306220a2431a83bf0c22152c0e882bb01ae2d5434b4289972e1e920abc37d0b3a0b7416d8a1d02ae20cc31a87a50b8e1dca0cdc58f03ad04760fe8f2510fa0944416887f10f20674329859d06fa1ffc40081f9074e275443d837111120a2414c82dd05b628740ab819b106618d408e855085130bcc045809513b2207c7818f0c831721e40c58653143e221a0c5c25110f201fc191882d10fe193c07bc53d0c121ffc40389e7103e1e9c5a189b7048e0ddc07b87670eca1cbc442861d081a0a2202ac25110f20c8c43f8883080e19343ff8809100e279c40f87bf0f4e015444386090a7a2be412389b70b9a173c2ee85db0eda1cb4144809d0a3e12d448e405584a221e4441864d100e1e9c40487bf0ee21ffc40f840700fe0c8c416887f00aa254c0c584fb198e14720c5c40703160acc1d585cf17890ace203828507f1062e1d483b1050a05ba02ac25110f2193440387a710121efc3b8807f064619cc416887f05a20c2c184805507520ec427a8cdf02dd015620380550c0e1a440c582b305d9062e1a683510315015630e88850eca1b341bd838b07220d5404c805485a321e4128864d0ffe207c4048771080e01fc34b869509f61834168838b0726026454042d190ea0d441688888874f0944163887900fe20b443f830308261084441864d146e1ffc4048807103e1dc43d38a3f0d2a3c0c3038417197e32f42038457069a29e45e283a716dd108612882c710f20674238843d0eba105e168887488270b1c43c830304a20674325882d10fe222451b864d0ffe20244f2881f0ee228fc65e8cbf0d2a3c0c2788607169a104c20b8c011065105e444888309360d44624846288270c0c32687ff103e1a54301880113aa28dc0ce86350832104c70b88828827100c3d2859310e90b465388df083f3000444782d100ce0b1c43c866b10f60c0c44683c904a220b443f85dd0826224c0fc841504f221d220ac7270cbe25342d384071105104e32687ff103e32fc781827f1db90b4644685f905a221d4426887285a3104c16888828827094444685f90cd621ec000888f0cce18bc16388790826222c0ce8dc9112620a44138b030f461e3c26788871112163473783730ee5104e335887b058e18bc43c8403112607e43ae863c88070c0c3ae865306fa1ffc16fc9e5103e38cc34a81d1107d0b46163887905a2094444685f90cd621ec445819d1b92224c4148b030f7e1b8a168c385000207f416388790cd621ec31882d105be224c0fc841085bf194c1e087fe85a3000444685f90cd621ec163862f10f20b4459a88930eba102432942d1889a0e14447825103fa36bc2d78b0308e612d44448bff06a21dac4118456858f075c449840503f20dbc43941f98d3a10120ebc251105a21fc792887d157a22240fc82a510f6318c163864d0ffe200440f8a75197a32fc0eb888f139e0bcc0488f03012a0b42163c2510c9e201c3d387ff103e288c792887d03f20a9443d882d10fe32f465f8609194a091c177825904b6178c13f8a7883f3318c792887d05be000414b8c610f9607343f980af01660b1416381f90d49) (q (ReplayFast.packedGroup 6 0x54139cd1d1bfd085e01080bf053a085c13984bf0552068454786d105272c644564273803a02fc44f80150d3a1d4a10bc01d017e085c5e7426592621a744ba4217804202fc52088a4841b041415580cb004203541f4829306820d0c0bd83d90d3a1fdc58c84bf0fca18fc009865b08f608b43e080110fb5077e25f8a410bb21f0433b8787102e1f3456d41ad9a3605bc468416b86b206b208dc359162d04562d0836681971bec21a827300b101860658df0808f007444f402185ea018401085b5008d008617a80210cc2189c315806107d20e0c03983b6808f008403082f50cc218b4154802d0c4e0fa41068047022a1d4a023c1f90d1638dc0b584cb06bd00861f4848d004218b4154802d1426008431682a902de06842cd82f509061d44248848d008e14dc106826511161c64466402185ea197c17a8483092212341f485370236099401088a48237265c456404782360bd4023866114a2189c488868b1c6e07e42658c7282370bd41068115008f1244023807c822b1764330862d0b360aa430481a1022a1f34673404780c20bd429b82ef008d018606282f905ea03141068061128617644968af30c96046c4988217117e1c9c398860904562544181828d105615844a6873b01420d540ef421785ea031410680611286046c4988af31d1a085c2cd81890cc211dc1634217842e350449d411b9292123408d8217117d083617a80c50c9608341b48109049e08ac18888f90eba22fc4a4895e86230bd4062820d0c960da47468c8b14a2168423b848312620b1e1328938841b0fa417a8537041a2524246811b0cca198452885a10c5a242c4cf88d1055200b43ed80bd111e038c55a86e710ae042a106c2f50a6e0834163899f11a225bc1898047111e242c6a0859b03120c44330431389221042163c2f5041a14dc32581091a3634741278c610c5a08ac0c4866109220b1c13288ff0eba2312163c8cd0eba241a132c751018a00dc17a831117de08360b7832f066a24345bc8265041907e633382c683cf07e4581868b01aa06a40e781e686230fa46c8847703fa011c325805306220a64115833700f90c463a88d1d0552068418983110b350c4e15481a11a3a1d4418983119a82242c29e831086270bd419a82f50552068468e856b0ea205fc486832f04ca09a42a8853b11620c461a88b1a808f0fa417a82970c820cd4046804718ed018667880610cce073c55b42f58c960b2c17a42f998e223e217ac6a10c9600dc5ce8936829f0d440a741598596227a080c3e307ce112a04cc10116a2118422e845f02b1019e04c806684731004033407380e6019a09fc239027d055611c815485db3c14033424d849a019a16dcaa500cd0b4611c8312858f387c03342b98632019a144c84b00cd06fe0df8066850708e44ef427d84720ed2131ca3100cd09763e1806684ab0bd4033424f97aa019a0dcc1b900cd09265de8066848b08e41f6412b847204aa121c9c500cd08b65238066844f2aa40334207847233b20fcc98b00cd01b6036806683af091403341cf8be2019a0e4c5ef00cd071e11c85fe80df01bc03341bd8472073a038c07100cd06de2fb8066835317e403341a38492019a0cdc24f00cd06362fa8066831706dc0334179838e019a0b7c1bd00cd05ae34f83fe82af2e5c2a8404783ea243201fc1db0ca61ffc4f28e5710161c7436489e70f3600ac0ab816f040e041c12a8047007e39cc15c8d4f02d505be0ed8e570352068c357876302de26ec15d858301c60dda0b7c1a303b6395c0d486af04ba05ac47b82b882d71d8c310858306ee1a445e3415780a605ac47e8a91035239cc13b826b0d6a299c35d41458cd234e209ac13500cd04766d68bca8223089c03340bb841a083c032838080b71674078837d00ca164c026805b0641029e326880113aa327a01dc609005500de1ec889e805700ac27886b080572cfc01d802b006e11e47538da8813726944cf89391206000434f8688806f026c01b803b0056060c61a409b83b6193c3ff89e70b0a2cfc5018283127211443584037967e3a9c4de402b8c9e1ffc4f289e7137a0be413c805500ce072401580550c9e1ffc4f38a090a8614ec4f289bd03b6280c0a280370b0a0cec40387a7100227d4404803b020a029c22887bf04a60a1445387490136186c5a68b9105e1029e0fe864b04a60a1436d876706ee0e14203812d0c3a17342b64099817a03245e680a68057015401d80990c9e1ffc4f38055141214ec01d80bd0f961f8c04e87cb017a09e403381c90056029e1a08570813b17d40bc409997c615da02ac64f0ffe279c5668a11007719543ff89e703b6279450180550676029c01d86c50b0a202c364803701be26f4129809906ee05ac029809d0736008c0c640a783b6038c7538b3f140500ee01d8054813b0274583403b83b6193c3ff880b050627944f386c914060a1401d803701be014c08882710f6d00ee0ed828513ca279c2c28a0300760ddc06f8271017502663b38c310db5015662681db00aa2254480888f0ca60cc43ff88070c4227944f3881f0f4e2bbc15c8585028a029c08e888902ae220c1ba888b04c602620abc53b105a0e141b183fb176218741e680a104a6049620786db0f19047632987ff13ca188457781db057205142a1882d10fe047425d84c311010476329880113aa2ba2053c055112a) (ReplayFast.packedGroup 6 0x193462387fe80ff010445a8055004222dc418807f1a3e22c429e864d0ffe200440f8a7513ea0364593855b0cf219dc2f28359086e12ec3fa8777059e183c34a407f8082399445a40558b9a008445b85e10bb222c43e58d1d053a1f84016802f055218dc2b8402180fe227402a8001008222d44508831016a04d404289690d1238dc25a8a150b9a1274265864d0ffe20244038a2313ca1efc3d382590206226c010826d0c12096a081c8c900e502d603f889d008222d421a869f143222b451b82f30606226c32382f7054639aa03fc041116a01fc44b803b11360c3c05a407f8f3e0156458853d008222d4450883102061a7c304864d0ffe200440389e7103e29d43d3824700aa227403b889701b2072c0ea8ebb0d6a22145634055808222d445881030d3e193440387a710161b243ff8609114220c403f846b00aa03bc44d82b910e501fe4588103008222d434f864d0ffe279c5e581d110121dc419188a11062225c152889b00fe03dc1c28351150e101c1c081a104220e4a081c8b1008222d4081889700ee22743358651100229d40848a0b15b50426076889c8207010445a81030076226a081c041116a22c445088310ca61ffc40089e7103e2f2c0ea81d90206349444e41038e2a14f45db80d9060e1ad414286ba81df207c4f386091796072c12381d9158e0a1410185cf0bb62edc533877880e709e444b4041808204ec44b40418c9605640208077113a13b40208077113a01cc07788b70d3a060433582a50e4e282c11b88a5080e22c44288609169e1fb445540ef808201cc45288b1148202360c388aa80e701cc046859b022e0b9444d88ab0e022c8c1498872811b010445880730bb2169c1c28ef10c1234f4411882714ea1e3c56d851b179501ce2d38385008201dc44e88b714ae1c6c34e8181054a3bc4243859b10e6226c12588aa8083168c0e18073004e03bc02088ab116e13e4320863f0b36226c456885114ee092c43940278b461a844a487cf149a18a42418b49004e258a020c1c301de22ac020808d15ce2272077c5a30386148412f80ef10a22a344a740ef8b360eec3838109003e06c4322404180e619cc19181c303fa20c425f80ef0c0219ec0818ef11022205c40d8873103e1e543df87931a46058c0a28041069238ba0a2c3bd176e1784129872a827709e400640cb9e36227a063c1a503b62632057c42b047e2e4204fc1230de61b4a04cc4bf09ee180455c8519013e38b4193408d85ce0032043cae70506357a041c01d133500d62c78297063a0a82010c28d027632e200ac5710b9a2f0a008cd1b031a15c2006c3e9001a338c73e83e91b22003600a801107d20034010862d015e197a010c01507d209ca00ac0990042032c00680350ea200540088b65020a0fa432580c70b1a169c304808d018a06841548ae70c6608ac04181451046209c4ea878f1742021c5e541459a7a254448340c5818a2b6a08ac81f19660cba063c00d002a1c6c316859b055214f40d0855d018b0cbc6de87c881330084065800d006a1d440088b65020a0fa404c8c8b0cbe18b42cd82a90a7a06840b7855d00ea1f24488826111ad02662c685a70ea6023425f80a3174a021e48381db119900d62e683e90bb200d43a98015001a00445b2810507d21a243198b3504861634046807c806b17642e680cb0ea200541f48021006a13dc5e387530f3a126458140358bb2173400a800d00222d9432589a501821a241158633166a090c2c6875d119900461f48891001a0fa40658751004200d415486330022020e25a84bf0d161d4a008c64b002a00d4573822b055218cc00680870aae0084065875107d20044344868b1bea014c0418758802300443a94035810e032c3a8835101320fa4010864b034205e40b780c516222ffc3cb87b91046276c2af85630a760cfc29f80350bb21d4a01ac3a3045637d439b8cbd0bb600d40278a78818b008408280cb001a005404c8661092e0fa43a884b5097e1d4c5d381e70d1600a41b780bf02ea05143188b510686142c236409981960034043855700420414316863f0552125c0b78410810f021c31686410c7e166c1548d1d1216391c0d6408787d237fc01081050196003400a8661092e197c3a883e91a36347409a810918c218e414e87530c12026425f839509e232945258407010d02be2d08dfe802b032c00a4073818a227a00ac64b059600dc49b400d8196192c00682cb002a31c405e40158196003400a8be512090056006807d0d3a032c1f48073002a008414b864118c20bbc68e8179018e1fdc0578aaf065600a2063cb731bfd02f647c801d1209005608280150d3a02f200ac0c7002a22da05ec0c515e5005600680c9098e02f40658021055234741f481a11d2e077c3ed400d802a00341f48ce31db60fa46c84015801a03340648872801b192c00a820d02f22b9c1158217003a005410680cd113e04540108217002a08340668179001a1a7415482f5115a0b1c3a984bf0bb229046f286e51c562514427841d06ae1ee441183031a4600cc76e42f5883637943a942c78c7218b423d86d10ea612fc2ec86771772204208ac2ab002a083410b8115001a37fa08ac179055200bc0bc80410042033400681050c6e18b42b781150ae2196c11b85cd031a26243a98cf91bc5085e0658015041a03344554015819602fc4558217053a))))) (q (q (q (ReplayFast.packedGroup 6 0x34c6e3410380861d42041c083128503ce4c880e3120903c62838a0c81b307bc2c78a3a81ab0b0c16281f5029903464b888be819b1a9c49840c5857e24e2060c4dd000d02d6157894081670a3428187af0de61db409185b90ef501d632580b30086232c006864b00ea08ac066829b0f960aa446881a1016a235c17380c0816b1a7402188cb019a1f2c468829b0552068432580750456003405a8835118203142cd871b1076306c53d87c90fa2233440f86c70036276464f8e4b0c1a181c65f827f0ef1033606680d1017e1d5a068c0cd00820032066c2a9053a1f1c063c0cd000d03066b78a49118a1b442bf86cf091901d6573802d00ea1f1c05fc0bf000d01d657381a105323a4c02188cb18ce1f2c0cc8193032a234472188bb00ea030446b8f190cd604c2060c04311962b9c0d0819903261f2c4688e43117601d400680b5018a166c32f883b148229ec00d88cc80eb3a4c43a869d0d42235c03a8a41163220ec462897d119902d632585cd0bc2177446b88d100021a2434e80b3859622fa054c2411199028611d84fb02a502360f88538810f25d449389a480ef08240a4838680e71454086406780020f7a01fc47d0b3a00fa032c4d7000d01660bf800680ab1364176404381a2001a00dc6a10a6d001e00388ab00b2006c0394041805a06f2010c349100e1e9c40487711892054200dc08d000f008445b8041116a228441886510ffe200440f89f5008a227c033889d00ca001c45885d90036226c1f888a500aa060c2478043065a0f4c4564055804222dc02088b50ca22004022889f000e22c44fa85d90cee12ec25a8067113a01dc44b80650ffe207c65e8d29100e1e9c40586c9086a22844188873000633540af87831789006e01088b7008222d4328880113ea001c45885d90cee12ec033889d00ca34a43ff881f13ca228400d828d0606272a003c02100ce227403288b7008222d4328880113ea34a402a87ff103e27944508d1f1136006c1468303139612ec0038bb080cf01540108045008222d432888070f4e20044fa8a75116e22841668067049e22c2033cd290bb21bc41fb867705d612ec3a487890d72340430383510c3a02842074007804222dc02088b50ca220044fa8d2900aa20243b889d50ffe279400388a1106217342ec85d111620eec68f8d1b03d21a642b880671136225c452834910e633ec4ab8053087e1de4205839280cb008445b8041116a194440089f51a520154404877113aa1ffc4f28007032217342ec85d111620eec68f8d1b03d21a642b880671136225c452834910e633ec4ab8053087e381417f4055804222dc02088b50ca220044fa80ad113a007444f800700aa226c3b0807280ab010445a801b004222dc2f08bb10976194440089f51a5219e402a80ad113a0a6453a87ff103e27944508831047a09e413f8897153a22c43b787390efe272a02ac021116e010445a80478ca204cc400403f8b26019402680f1064100860038021113601fc00380211136163c01f8435003a227c3b0830f047203cc04340218152010445a8651100229d44ea87ff13ca00fc3358673000e10d414c80471e32030471b8021096a139c60384a7094a12a445282f3174210ec45686230b3a0df44eb4047808222d40238055015200fc00388a11062006c456859d073e081443940478d3e011a054c05503fa0aac02088b50ca220243df877110161ffc01f866b000e20c445883bb003622b42ce85b3114a2894054801d113e1a7c05984b504f20f7a059c953003a0e94535828501632a045ed8860815319ac78c89691c6e129c50a4055803a00fc003889f112e19ac1668041116a0a645738a710e6205c405980b1048a05cc00d859d115900fe00e889f113a00fc34f805500ee225c02088b5116210d405a862f0c4e33f40b381a903560f5c45280a91136006c20188ac816b00fc34f805500ee225c02088b5116219cc00384350d161a2426582b1039e0efc0d583d7114a02a444d801b115a167420140a98d3e31842da82831cd50156000808512d238dc2658a14807f001c01f889b0b1e015444b8077015206ca02ac007007e226c02a88b100ff0eec0008c6107e602cc1e14055808222d432687ff103e32fc65e880114ea202c38e889b1142318c053876f000e226c2c788310da6025408380910a1900fe02088b5000e228441882ab06060a3400d88ad0b3a00fc328880d0ffe20244f2881f0ee20ad415b8a3f193a3c0c4a8872103a2035c278860300aa22c415988a5106618d4201405583fa22b400388a1106216cc30988a506e60e6422b834b0e9900fe02088b5003622b42ce889700ee19441dd85990811008645b8f190d1238dc26582b112d21722003c047000e015401088b7008222d45e18183001730d451b400780aa008445b8041116a228441888730016226c00d86510ffe20045e18bb113ca207c4ea84c3007e001c458824f113a33ec4a88a3f0c1e08ba003c651100229d4405871d0ffe279c4f2853d166e2c9c2ad829f1082031c21b8007051e1fd201fc021116e010445a805510e6002c44d8651100227d433c88a110620b9c01f889d112e0a6454e80d91161002e21a829700fe227418780b501b222c454e8c61039a0354005816c81b3008445b8041116a39d4326880114ea08f467340b580fe22741878041116a347c08988b103a2) (ReplayFast.packedGroup 6 0x72c13b801b00661a84393811503f500ce021801b049200cc52087508067006c339827705620b2c0e580a3049217744b582010322204440b89e7103e1e5401988ff0c820a5c1b68d0f05e60c544b68bb701ca165c02f81ef1042118401e40338492177400d819110361efc40b87951022207c0518945109e09dc15880a101ca00cc01c88831a4630ac04c822b15ce06846c48b6113b2342c1ac8baf1866027c30f86fc813f086c10e815c813309242ee819110361efc6918811103e1cf4173809e8073041404c810e803709dc16581cb0562028c01c86a10036120c0c4862b0c4e07b410a401b84920ac413b82cb039600e4350872700361d4405b8d63025e269205bc039014604bc4ba403984ee0ac416581cb014600e4749818704161c9c07285970d3a11cc12f80b71221082e16581cb01460ac413b80390416093c52141878596072c74982ab030e082c393824f8d3a0852105c1f3124e29c408441f394e2030c06987c0807309dc15882cb0396028c3a8824f04ca00e45388c8d11fe31840048a510382082c0f98496849f09dc15882cb0396101c12787270d3a1752127c2490bba197201cc27705620b2c0e580a312ea2514132896b0e4e00e4115824f065d04be15882cb03961a8402c80c104b22e9c3458667038e0f74097416b8efe1a5a01cc2490606047401c816a8547156c0d7827f06b509a634b869509e2180c4844261854609a43338610847b106c1248b4b1a620d84312873309fa0de429f89d50ec61ea43b641dd8b261a7c12d823d0c621a220b5c2490a7a0a342ee8bb7023a1584411882703ba1df43c7816a81470b2c0e580a305620984159423d88ea21720fdc2490bba1f24408823c8147010c13c82bb03f6092416581cb0bba3a4c13b8a710e02364405180ff00fa0afc4c88a1704560b0e6018ae6857f12fc0c88811103a205c40d879b0f2a1efc7368c2b1a46343c15f82e7103e1cf4067809f95660c0c14684f5013d0afe1158db715cd028e12485dd0c12028c4c88d3d104629d44fa823d99ce08f433c40a38492177425f8191174a028c649803912aa028448342bb808607ec12485dd1332064440b87cd05c631ec30f8de2814320643d388170f9a204440f89e704921774304853d19ce32944db861d048e028215cc27911ad04be1f5812e84b71e9412d8c5b12f907ee15881fb056709e413b41fb8b4e29c43a982cb03961a7459a81fa856309e417142af84920ba473a41f3953e1f02030ca7100c1077e1be8113903e27941818a3f1596044c0ef415b83e630b2036c4bd0bd201b2009c4270b3a0df4238815b0256004a153c76d0efd08260bf822a819303241f48ef882171ce42ae8d030e2d01be085816900dd042e08585b70a45068e2c6865e815f1304057411b912a059432888010bba046c1f8897482370e144b286511016200436489d514ea046c13f81a7035e068a08dc5dd04fe2f042ae811b0a82068a0fdce370d12071c53881cf817e08220d2c65104fe202c364892d03fa068e136806f8a4601ba039c51512ed01be5c18072809f0d4420381a516b20e2c027837b15021d9444283ae80db0d5c37c40698336068c036806f03f601a20d4c1a9039d0a96345868902662c92097c0c1025d0a8e3448e370b7a071a0f3cbbf03cd0a864d2847508de25d40a7899a853700345ba4293806e1d420e7c1cf181909de03a88d484e7094444a426b806e040a0e5c1cb12810986350894884b716fc2de87a483af04a40f380070116075c16c425981821a3a12bc0c10d15093e3358f1905a23982014c0c100b200a2124c24911a237fc13c83e882971efc3b88217080e1e4c1a5851702d213cc05840af84d609dc05787788287207c4f2830b198e050c0a582bb0e4213fc0e98866806300c46638afa84971b6c76387b502ed07d6327880113ea34a44ea87ff103e2794234830319f628fc39081ac82db05b40fa424994e237fa097c0bf0a6a04bc003423f8c6e31a411dc29d182908be319868a842f014c1cd421594e21552093c06d00de022c12487f7054e049c2ba410188de040202dc47100b610f2108c6370c5a1d02106c4491c0103f614689ec803303f4170801919d20d1c2a84209818e0c5a101c01d020507d616b86b30d2d07c649e81cb01ea25020f4c35111e1079e036800683bf13c406b88328203109c0808774816f0a5c0f780b701b1076e0298d21160d03c60a280f1063d072e0e58a7103b3031c6a441d584f222fa0e5c8bf040e003209bc37306fa26e449c4007826e001a0dec4db000d01b6036800680df01bc003417d82fa001a038c071000d06c62718006825304a40034127824e001a058c0b10f6d06b6562822e8063321c01841ab89060e7209fc53d10810216042813e811f3b2c047401f8cb2007a06ac58f01a9069620e8214832b18b44c441878c7e1ff20a1c30b0285060e1dd83ee82ff003419241718cce05c20b3c4cb02cd05d614b875482e700743a841718bda39e20b6c25717f5059e34f8c3c82c70eb40f1414182821b7a0afc00d1331016e244805a82b3130c2f58676813f0c1404f82d482a7194417e87fe82a305d4003414d934a09044884145899a001a099c4d1000d04c6214866907e5048e1c68006822f18dc169802d0551044e315863505bd024e2828093096504362698ae08213030c06987e4820f)) (q (ReplayFast.packedGroup 6 0xb41918013109e2514441864d17622b9402c87ff1016200425d82e7007a207c36489f5123209b43b088ff006600c2009c3230012006c12485dd00b200f407f807d1762193425d87ff1016200440f86c914ea27d460b826d002600c4643803381c6037c13f824a8027006c004803305ce016401e864d100209b44ea87ff103e20b443d801311160cb4179808b0e421a5c04a83f48027006c32680ed002500f600481fb0073207c01acc35176d00ce004801b15ca0922016cbc30ea100a6014804300121d440b981f0805300b4749804300520024339801b04921d440b9864d12621ffc405880115ca207c3648a7504fa09b44788349006600d40ba805f03de0c6c02d8c74806b101405e803101ae038c49c8475013218d42d440338012006c124821915c900b6004801b055e22fa014c009003609242ee80199786040a004c279001200640508164803300a400483850036092432585dd0032059c34f864d100200b44ea8a7502aa00cc2d78e091196115426a8987181a1a3c0428627020227840d5837f011a1842019c69f0012006c12485dd14e20fc43a8845509aa1a3c4f081c680333a4c0148009070a006c124864b0bba194c20387ff101620044048807005a29d43b887a7182e09fc136861d0c06245400c85af006a00cc45d8c610c860102019c875122a279412080cf150200cc0248390806b177405c4019803609242ee80090ca620041f88a71080e201c3d3861d0c0600b40268061018600f408b8039026207bc2c7803513c2199c00c404d803609242ee80090ca620041f8802d127e00f401c8c61100a017a01ec2490bba101c00d8653100e1e9c30e860704da09fc4008a75182e20243df87710ffe207c016880b0482033c75c80a280671b4c35d86af0e1e078c72b402d900e1e9c4008a750ffe279c12485dd06b900a6101800901422e8a004c279001200b4019803d118a235c45d84330d3e34942da8028807b00cc0168009007a25d448880ff02ca092429e86090036177432687ff1002201c59b89e714ea1e9c0d38bcb0ab6187413681e106ae09fc3c5403d805a00cc00489c11b3900ce02688d7006608544cd4033809a25d446b89650012006c74982730c9a023c3ff85930f36018c4d280e311da00cc01e40638ffe0df40098113034227fa026c02d00121a7c00d804d118a230422c82730c9a023c3ff89e500da2334234806280db1a7c1be811300c722f402ec0c11e31013601680090d3e0aac00d8a7110920cbc04582f304c21164139864d0ffe27940b0808f02aa013448c80fd1c6625b40e8859d0aa202fc0638342809b1a7c0aa832f05e6006c32687ff13ca21240458a710556164c0ee803d1242084c60c403d86520dcc0a9402d840624c401688f9007a0a5c10188bf003619344008a75009a05d40f7858f18ee016e2c9897d0b220efc64b404d849217746318ada807b080c73f88be805b080c5d1801b1d26193c3ff879b001209cc10188bf126224b40478593026e00b449c88ed01c6054c019c501171a0c2413f8586805b164c00d82490c9e200453a89d50556177423a804d0b3a37444c2842f02f60d2402e83a08027200453a87ff103e09242ee85630aba0d2429d8098801309e4009801b049217740198009118a22ec63081a1050600b43e3819903263a4c3268b370ffe163c3fc881f032e0df41798156807329c40838904801309242ee801b14e2002401c8d9d052e31840d080bf166e036201cc01b14e209242ee8d9d18c206840e080bf166e018c3e0400980121fa2019c013040622fc47c8e7f080a2e8c124801b0c9a09fc3ff881f13ce1e6c4008203108a24b4053806d006624e427b80e1046900ce14b8203126224b4124844d0c8e0db417987210d961d941bb8b430b26017c0f780f91d3e083a009c01b049202dc00988d712ea046c00d8241134a192c3518039030200f449581a100f5004e00d82410556080c1248e9300b623144608835119a21d432787ff101603dc06786c906fa09fc08988bd0026232c01981a7035e09b4039405b9d2602dc00d824114e202ec02d81091321016e538805b10b6030c069874e80b70aac00d824900b606840d381af15ce0aa4316800f0ca21ffc40581610d9201ba02dc01b0492177459b8a710556006c12485dd0b3a003c32887ff101620044f2881f019e29d42ae827f0a7615041d180e51232016c48f40e59c6632f40b140bb9d26006c12082030492177432687ff101620043648a75182e039401980f7017606844b68ae70552164c108892081cb321c41640bb8492177400d864d100229d460b880b0d923a4c05b8241040600cc07b81a7035e1674007806f84da01ba05bc01b04820aac1018249125a211449888bf127239fc202865101ee016c3a88033034e06bc0d240a394f21a5c549851c8143006c12485dd08c9027e00d82490c9a201c3d3880114ea1774304853d166e0a8c30e40998b2611d41be804d0e4a0e84217805d02f5023e00d82490c9a201c3d3880114ea202c36487ff13ce27942ee86090a7a2cdc09f89b70c3a156c0d3827f0796103c3ee80730f0a0c2c047407b8036192c1248303023a074405d403f90c6352c03d403d803608a412440398dd600bc01f4033803609242ee864d100229d460b80a704fe01b43ff881f19421dbc61980791005006e13c82b10596) (q (ReplayFast.packedGroup 6 0x1ffc40f80090092008c53880570486031c05f89511ca218dc31683430c0618242a3402380520924011864d0ffe207c65f80350072201c3d388090ee220044ea88bb04823554466804f03be2312024c035001201ac01ec731044100d601480230c9600d421a817300120124496884512861aa401e805a809300e4014864d10161b240248c8700b9012602480290c9a200453a8c6301b9017602480290492008c3268039100e1e9c40586c90ffe0024077803d0b1e01746308239031605e405f891680bb00a4325803500461a8c692892a809300e4014864d10161b2464380290c9a20044ea8ac5009200f601482490046193440586c90ffe00e405388010e2a29d44ea881f197a32fc02e803d083e0a5414288c313b21bfa02ec2850da50126004827b004600a41248205007100f64e3876e807300e40048e93014a318201cc029004601f41208039049201241818a371d2600f41d3404980923a4c19c8874809301f40248023005219343ff881f197a1cf44f28035086a05cc0048241051a39444a88a3f06062b2c0e9860709ea05040f282d5044a0bc438f8742809300e4014864b086a05cc011800900921aa402dc9130cd60a92024c039005219343ff89e71d260122026c1d3051e03aa024c023049221e41208887001e00f62ce888a807300d4454402980120034014403580120034014802307ee0922014c009183d008e00480230086057c7498009001a008c014800902fd00a6011803d121e0b8c0148035004619cc02181730396016400482491c7e19dc40b87950f9a00e46038973009206f40a28bd30b6209243ca87cd19e639144358961185627e435e8357055a1d3201ac023007a243c1718029096a008c339804302e6072c02c8009049238fc01a87910f9200e40248e0912e500e61248ce703fe0cb4179811c806b002402181730046072c25a8059103e00e401a804980921fe46164049852e016402d84750122079c10f40358492008c0218173039607f4449805912e616bc02981e90ed628a41b9803502b500f6011800902fe008c115802912c2224c026875d00ba25cc02489a3007a1b9c3e4804302e6008c12480291c8a19cc71f8cf3051a20344358961112617f414285d70f6e1cd44128cd480bb0a34406875d060609240f487330ed633ec5a5814e809b008c1714049851a0c0c11e40298012008c02181730052072a01ec9e51da6077a014c00d13661a7c0fc83331871008e0218751005200f412480230c9e20044fa85e514ea288c02c804302e617645728bb1182e33cc25a84bb00923a4c29640498012144c00482490e461ae429f86070b7609c4111403d9d2601640118043007a0134140804901822592026c059128d012612480230c9e2004139871514ea27543ff881f00b2010c14084b50182048c615886f125616c465e804919e61be435786bd06ae0a143a686d3060e331c27f8c9d02421b52024c86f0492176c32787ff103e20044ea880b0d9233546858880807b193c3ff803d12ca01340b0403d84e60164024804d007a2442026c69f00b900f602f80090492193c40089d5007a2654026405f8012008c124864f10121dc402f804d007b008c32787ff12a600ec404877110161b2440f804302e600f4018402d80e200b201ec0090492035c06f80e3054226942d4842f018e00f202fc35100a6186c1c940498492008c327880104e61c544ea87ff103e1cf44f2804300120a0425a80c1185621bc488892b159638cc181828d19f625440e9816c806f38cc7658579031e28fc03084a103c9008e01180298012010c0b9803680473a4c02181730092092457280090bb2193c3ff8bb10976130c4008a7500460bac02f829707e2018c43a882d110600a407f40638492193c3ff881f197a17644008a75182e201c3d389f510161b2402181730012321c66a803100520e1c06b858f1d8e0af4162405f808605cc02482490bb2017c5d8406188d233ec5658a3f12a2036c059405f84922b9400485d90c9e1ffc25d84c3100229d401182eb059a017c03e40238492305c00487470e921c2435c853f1942340430386fd004603a202fc2490c9e20042ec800907e2017c43a882d10f6220c0b780291ca2164c5cf405f8492193c40080090bb20fc440586c9190e23c40148359086e017c45e891902de164c05f80c7041e07ac48b405f84921764327880114ea305c3ff881f13ca32f409c85788093002435f80c10091016e196818501a901364ba804d0d3e059c26c81f919fd01364ba816713ee0f3a024c69f02ce0f3c117824303510106422892d175e1b5a01ec23b0f7a0aa2019c2cb039500b63e981268053092432688070f4e1ffc40f89e70bb2002429e8609146e01dc652401b8112044416c401384ca25ca004c2790012006c1248013005203d422340298086004c004801b04921774417864d10020fc4161891e8027010c12485dd0036002401680291d26004c57282e7117a01644a380291d26004c12485dd0036002401688cb10ea2b9417388bd05322ec4261864d100212ec478835904da29d440586c90ffe207c4f28323117600c406d8b290215004e12485dd003600240168323002625ac444803301fe193c3ff880b103e1b24136803d01e600c201ec0590b2611d461a82688067004c12485dd00360024016809e802709242ee801b0012) (ReplayFast.packedGroup 6 0x6e40089d5020a037406b808b00de36cc01c400580fa003c0398005008605cc04f81d8800b040c00d80d7004609e402c804301ba3a4c0028003096a06f45d8820d01f90016749864f1002275419182cd018e02fc5628031105a001444140318c9e20044ea8ac50ffe254c40586c9103e321c01880e301020b6c3e040238c9e20044fa8d2913aa202c36487ff103e1e6c39e89e5118a008c41a88c11d2621d403c89fd01c60e244f5402391823a4c1108875117a0c0c0308cbd087e0d4c01b401b8206006c13c8023006b02fc05240239182006c33f8ae71179006e02c804301ba041405c805b00de17341f183491d26008c32788011762275425a80030036022c0594023844223046068875117a12743288bb10ffe130c4f2873d103e018200dc01b13fa37a2002c64f0ffe2794002804505d61d243a28035004602a435b80e7056e0a143bf40238c9e20044ea8022808b193c40089f51a5227543ff89e50cea252c3b683b30e9a008c01a86bd00f60a7a01ac28f03a60a143bf82b480470d4c4fe40058c9e20243b887ff103e279402882eb0e8e1d0c3b2875b06f600d40118005053e02141d8804480a3193c40089f51a521ffc4a988090ee2207c4f2880b139a19d44a586cb0eda1d343b287af06f605dc01a8615072201443bf816b0db6051c15b8291028502a614782910d6d00d61a98034810307d4327880b0d92014c5c0880113ea1ffc40f89e501020bac3a387450eca0dec08d897906a6102c16086b4810334a44e6867512961b2c35c87650f620dec0bb861512f101e632885e104fe2ec425d880113ea056440586c90ffe207c191808100f2037c0184081975e149c12540458c0e05da00dc1450035003e040800f00e6011413c88d48103003c04089b3001e243c46a82790151018e0318c2c8153010c4cc896101ba3a4c14d8b191346022c4b9849b0412101c02984bf0152064407e8349072603ec3b48419078102a625f8811102e206c4f287950f7e2b2c7198ad91a461bda045c0d901dd02060078274804b0d0c13340219cca020448f401980ee027c14e80250681003e021800f003200843a886a9003a075407f402180861d4406e80e50092038403780bd0482007449c859d01b224c4010864c80bf03d4065400f803201cc022800f04f22b22007c019001e01f2022c1070212022a007c0730646090402286510ffe202c3cd800f023a0cf402f80cf12a602a413c8066815319443ff879b1cda202425a8133036237a42d8814b12da029e13c8108801f0c8c03980450ca2201c3d388090ee220044ea880b0ffe167400780cf0152173408380d904fe029c20389150c3a0ebc13c86070db6230440a87e68153000406e859d133a01cc054808b00021a3425a865110022754220834900ae09e405240a784f22312045c0010d1a037400883e10419011612080430156222446586550ffe202c4048953019e1dc43df809d0086232c42d80010d1a02a425a896b008a1e4a039c0e500ee29c4024829d004a0d04061404582d202c200cc04300321d440398045128501ce021875117c601cc17480b480e7010c04587508033006402180ab0242053200cc59d00e600644888651014e225406480d912ea101c13c8114814f010c4cd8651100e1e9c404880b0ffe259443785cd0b3a0c8c06780d9014e25d420383af0c3a181c089811591ae012408a4113842e22041e8814a803301cc2e6801880e7049c039889501920ae4070c04901c101ce328891100e6044c08b82790092235a089c0d7022601dc054407381ba03bc082807312ea015c46b8349042d049e081812197861784045c0dd020a028200dc12903ae05f40a8808b0035036606e80d704b502a62ce80dd01ae0df413380d880e705bc070407180ba01c408f405f815222ea00bc05f00e6005a08ac0e501ba045208ec19d10f1046e32a80531d6100862038020822f25d406e8241080e26942ce827911ae039408ac0e1004201ba003c129000d03e62c780f880131b040044113847e0022086c10d001104460b88008804f009c00440218042002204dc79f001101fe03f8008802b005400440118022002201cc0390135043e01c83c6813b0274004410b844e0022084c2890011041e0c68008820b346c004410184aa002207fc135001103f61fd800880cf019c00440f98366002207bc183001103d64b480088003000400440f387ca0022077c301001103b6126800881d7071400440e98dd20022072c59900110386277800881bb0eec00440db96ce002206cc6990011035e2c4800881ab16b400440d38b2a0022061c657001102ee0df80088173098c00440b784ba0022059c9b1001102963ab8008814706e400440a19246002204fc7cb001102664928008804b0094004409592be0022048c22d0011023e6bc8008811b325400440899a3e0022042c0390db101ee01c854880ef2a74004407383920022038c5ed001101be2b7800880db06d4004406b839a0022031c1bb0011017e0db800880bb17cc004405b8ada002202bc5710011013e2b98008809b153c004404b8b460022024c1c3001100f62d280088073155c004403580960e3a014c58f02a205f4048848b0111002602180090ea1008e370804d0d69002601180350012318405f86dc8047008c01a80290c9a1ffc004803d02c1008e01a80290c9a)))) (q (q (ReplayFast.packedGroup 5 0x14304824715f2178c2e9827f054e2eda008c0170002004434e868901ea108c04e8074802300440118017121e003e00282e30eba08ac14c817f001e026448e8e5504620f6c0888233039d0046008801f808a00d2008c005002e010c014801f0ca21ffc400881f13aa00440168133036201f401d803d181a22f401f81ce805b0004346808d00ba027403e8c0d007a003c45e4011802e019c01084b51616004200fc005119600ec4824017802e0034014827900e9005e7498017006e00b400f8039008b09e40444039803e09e400f804300b20014327880113ea275401d8619120a34a400184b51762174401c401f806a00a400f88d6806b00d4630401f803e010c1c2807d005220d446586531002201c4fa87a7004b00142f08024803f022400f822100fa22f432980418ffe207c01ecd55000900e60028bbb146e05244e881ac804b28dc3048d290c3a0c24185827f0249005e00b8025006f008c171807d006309e4002817f0eba08aa012c025005b027c3a94029807a012400c80770c6e01ba012c4bf04de0022010c0bf009a031c1a34009817e041406380090141005e02189991336005c012891f05ce17840104025800a005c48f8089120a0e5c465801f807a006404840178136111c13c82fa801f0a641e2866f001d001600f800501a6322c55680dd18c2027c05f806b002d007e00f80050b36034c02180dd013e036c05f804900d6009200fc00501ee166c06980dd0346027c33180bf002f0c5c1a1801e800b001400b802380c6318200bc00500fe005a00ec00100be1a2a00bce93000a0aac0218173002e1d440418405003a034432887ff1016200440f86c913ea008c0668d2904d602b4137827f0976076c02040238086005c00e865110022754068820701ae010c3a880dd020a022c0378db30189007614b858f03de03e406a8c76802f0a5c2c78029013e02fc06381cf068a0d944a38670800f1a7c000816701321a22002c005000e235413c8005183d003e094824515cd001e13a8005801e0014003801700861d4400e88bf004609e400080dd0022015410680668047010c3a8801d014e22fa00bc00f000a001c02180bd0ea2007407280dd1cfe094432887ff13ca005c489874108d21674062401780920394080804301ba005c059401b80020174343401781ba03ac07480e500020304046868d023e04ac094834f068a0b74036819f0ff603c43158870800f1a7c0008256800b003c0218073000a020c749891111ae09e402c8043133609cc1918965020a193c3ff880113ca275400d8975000e12d40a2812315b2005c14280f30bae03b44954007850200b400380170335) (ReplayFast.packedGroup 4 0x201c40f87a70045005e0028609051619543ff880713ca279c40f87a715da0cec00b400d800a00ec46b809b0caa01044954009800a192c01d80110012003409680158042042a006c005020e04140088068801300140018011046e235c10a8087001201da005c005002208dc462896d00ee07cc004c49b0329000e749807d001600c4002800b0012004401d864f11fe20f443c87ff10121dc40148037120e0014082801103fa192c09680590042186401c80b7028a000a005c0090016004417182770d420252005c05900160012004c009002a07f413c8005002200340828021025a016c2e683bd0205005600880bf013e02941548043018e073c31b80db1bba1f1c08c8341068a012c00a8bd28013004447f801113e2004401f88c5001204ec4b94009800a004401f88c5109e2514327802b0ffe202c400860f019e27d400480af04dd00260088043001225aa01fc01114e22242014c00500a618244f3833b06ea0b2401482850c0a182c54a40398022001411b846f084e01940868983012e028c5a38505050e396c3138092806f00142f08a3717762ec4136827f0292127c36d8bf0806b00143048247080e2be448a826d0bc6174c13f8bb70ef229e409e8dca805b00141298a36805300143cd89e703ee187c6484023800a182401588c5002f)) (q (ReplayFast.packedGroup 3 0x14001800904ee002c04d822b009200f441387a715f21734006800114e201dc3448637053a1a7402b802f0fe100360028003001209dc0058af90b9a01244d9810f0032013a005c0110646004c04a89728013001400180110c96002447f88fb1222000400581fd0caa04b43ff8809100e207c3b887bf0f4e0274344869f006a0052005c0050006244447d801111fe22ec03b864d0c6e131c3ff8809100e00bc40f87710f7e1e9c51b80bb006a0bcc34f832e80130014001803b001219543ff881f007a0034000869f0036059c34480f5181a026c0474009800a00ec32580110482002c004801700ee20d446086550ffe) (q (ReplayFast.packedGroup 2 0x1aa463080c1017a1a3401e8071122604a46598d9e8013000c00280330c9a201c3d3880113ea1ffc40f879b108a182402380370d2a02b4358802d04fe14041868b330049001e001804302e60a4a001c01f1d2601f40048003000e002c09d800e801704ec4d940078012000c13b80490016009c00389b28017) (ReplayFast.packedGroup 1 0x3a4c00380010406000c0ea40018406000c00280490066001c325840500861d4432687ff103e00240418001003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h24 h28 h44 h52 h56 h58 h59 h61 h63 h64 h74 h90 h92 h94 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u88 := (R u24 Z1182 24)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,Z973,Z2022,(R Z2805 u120 120)⟩,⟨⟨(R u71 Z319 71),Z3947,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u24 Z1199 24),Z2260,Z3187⟩,⟨⟨Z543,Z4039,Z543,Z543⟩,Z1565,(R u63 Z2401 63),Z3470⟩,⟨⟨Z801,Z4120,Z801,Z801⟩,Z1814,(R (R Z2616 u52 52) u59 59),Z3675⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1041,(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z3966 u14 14),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,(R u121 Z1276 121),(R u37 Z2291 37),Z3309⟩,⟨⟨Z615,Z4057,Z615,Z615⟩,(R Z1605 u127 127),Z2464,Z3519⟩,⟨⟨Z864,Z4142,Z864,Z864⟩,Z1868,Z2687,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3907,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1101,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z3029 121)⟩,⟨⟨(R u74 Z473 74),Z3985,(R u74 Z473 74),(R u74 Z473 74)⟩,(R Z1388 u92 92),Z2343,Z3331⟩,⟨⟨(R u7 Z716 7),Z4076,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2497 57),Z3596⟩,⟨(R u90 Z904 90),(R u101 Z1898 101),(R u101 Z2736 101),Z3763⟩⟩,⟨⟨⟨Z185,Z3924,Z185,Z185⟩,(R u71 Z1169 71),Z2205,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z500,Z4004,Z500,Z500⟩,(R Z1498 u94 94),Z2374,Z3425⟩,⟨⟨Z764,Z4097,Z764,Z764⟩,Z1750,(R Z2566 u58 58),Z3635⟩,⟨Z938,(R u101 Z1936 101),(R u56 Z2768 56),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,Z999,Z2029,(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R u71 Z327 71),Z3951,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u24 Z1203 24),Z2264,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4043,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,(R u63 Z1571 63),Z2415,Z3491⟩,⟨⟨Z811,Z4126,Z811,Z811⟩,Z1822,Z2641,Z3692⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1054,(R u121 Z2096 121),(R u121 Z2936 121)⟩,⟨⟨Z387,(R Z3970 u14 14),Z387,Z387⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R u101 Z2310 101),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z635,Z4062,Z635,Z635⟩,(R (R Z1629 u28 28) u64 64),Z2474,Z3534⟩,⟨⟨Z876,Z4153,Z876,Z876⟩,(R u37 Z1875 37),(R Z2694 u120 120),Z3742⟩⟩,⟨⟨⟨Z156,Z3912,Z156,Z156⟩,(R (R Z1124 u88 88) u94 94),(R u74 Z2161 74),(R Z3050 u127 127)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z3989,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R Z1392 u92 92),(R Z2354 u14 14),Z3339⟩,⟨⟨(R u7 Z725 7),Z4081,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1712,Z2511,Z3602⟩,⟨(R u90 Z908 90),Z1905,(R u101 Z2745 101),Z3775⟩⟩,⟨⟨⟨Z189,Z3930,Z189,Z189⟩,(R u71 Z1175 71),Z2220,(R u121 Z3137 121)⟩,⟨⟨Z512,Z4008,Z512,Z512⟩,Z1515,Z2378,Z3433⟩,⟨⟨Z776,Z4103,Z776,Z776⟩,Z1755,Z2580,Z3652⟩,⟨Z945,(R u101 Z1940 101),Z2772,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1019 u88 88),Z2048,(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u71 Z332 71),Z3955,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1251 57),Z2268,(R u63 Z3231 63)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4048,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,Z1581,Z2437,Z3503⟩,⟨⟨(R u1 Z825 1),Z4132,(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R Z1843 u44 44) u52 52),Z2645,Z3707⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3897 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1064,(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z3974 u14 14),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1355,(R u101 Z2320 101),Z3320⟩,⟨⟨(R u74 Z685 74),Z4067,(R u74 Z685 74),(R u74 Z685 74)⟩,(R (R Z1655 u92 92) u94 94),Z2483,Z3572⟩,⟨⟨(R Z885 u26 26),Z4160,(R Z885 u26 26),(R Z885 u26 26)⟩,(R u37 Z1885 37),Z2700,Z3754⟩⟩,⟨⟨⟨Z160,Z3916,Z160,Z160⟩,Z1129,Z2188,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z3993,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1449,Z2365,Z3382⟩,⟨⟨(R u71 Z740 71),Z4085,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1726,(R u121 Z2525 121),Z3614⟩,⟨Z917,(R u37 Z1910 37),(R u56 Z2755 56),Z3782⟩⟩,⟨⟨⟨Z293,Z3936,Z293,Z293⟩,(R u56 (R u24 Z1189 24) 56),Z2251,(R Z3155 u127 127)⟩,⟨⟨Z523,Z4012,Z523,Z523⟩,(R (R Z1526 u14 14) u26 26),Z2382,Z3439⟩,⟨⟨(R Z780 u14 14),Z4109,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1763,(R Z2592 u122 122),Z3658⟩,⟨Z956,(R u37 (R u7 Z1971 7) 37),Z2788,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1023,Z2064,(R u56 (R u24 Z2869 24) 56)⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z3961 u14 14),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,(R u121 (R u90 Z1268 90) 121),Z2272,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u74 Z583 74),Z4053,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1590,(R (R Z2458 u44 44) u64 64),Z3509⟩,⟨⟨(R u65 Z847 65),Z4137,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1861,Z2677,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3901,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,(R (R Z2138 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z431 65),Z3980,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1365 u28 28) u59 59),Z2332,Z3324⟩,⟨⟨(R u7 Z707 7),Z4071,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2487,Z3578⟩,⟨Z897,(R u101 Z1891 101),(R u37 Z2716 37),Z3759⟩⟩,⟨⟨⟨Z178,Z3920,Z178,Z178⟩,(R u7 Z1146 7),(R (R Z2195 u44 44) u59 59),Z3084⟩,⟨⟨Z494,Z4000,Z494,Z494⟩,(R Z1494 u94 94),Z2369,Z3388⟩,⟨⟨(R u71 Z748 71),Z4090,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1732,Z2551,Z3619⟩,⟨Z924,Z1931,(R u56 Z2764 56),Z3787⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3943,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u56 (R u24 Z1195 24) 56),Z2256,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z535,Z4035,Z535,Z535⟩,(R u63 Z1560 63),Z2389,Z3449⟩,⟨⟨Z794,Z4115,Z794,Z794⟩,Z1788,Z2607,Z3665⟩,⟨Z966,(R u101 (R u71 Z1997 71) 101),Z2799,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u24 Z976 24),(R u56 Z2023 56),Z2806⟩,⟨⟨(R u71 Z320 71),Z3948,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u56 (R u24 Z1200 24) 56),Z2261,Z3192⟩,⟨⟨Z545,Z4040,Z545,Z545⟩,(R u63 Z1566 63),Z2404,Z3472⟩,⟨⟨Z803,Z4121,Z803,Z803⟩,Z1817,(R (R Z2618 u52 52) u59 59),Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1044 u5 5),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z365 71),(R Z3967 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1277 121),(R Z2299 u61 61),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4058,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1606,Z2465,Z3522⟩,⟨⟨Z865,Z4144,Z865,Z865⟩,Z1869,Z2688,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3908,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1109,(R u74 Z2152 74),(R u121 Z3039 121)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3986,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R Z1389 u92 92),Z2346,Z3333⟩,⟨⟨(R u7 Z720 7),Z4077,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2499 57),Z3598⟩,⟨(R u90 Z905 90),(R u101 Z1899 101),(R u101 Z2738 101),Z3764⟩⟩,⟨⟨⟨Z186,Z3926,Z186,Z186⟩,(R u71 Z1171 71),Z2217,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z503,Z4005,Z503,Z503⟩,Z1502,Z2375,Z3427⟩,⟨⟨Z765,Z4098,Z765,Z765⟩,Z1752,(R (R Z2567 u52 52) u58 58),Z3644⟩,⟨Z940,(R u101 Z1937 101),(R u56 Z2769 56),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1000,(R u56 Z2030 56),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z328 71),Z3952,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1235,Z2265,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4044,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,(R u63 Z1572 63),(R Z2432 u127 127),Z3495⟩,⟨⟨(R u1 Z814 1),Z4127,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1839 u44 44) u52 52),Z2642,Z3694⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1056,(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z398 1),(R Z3971 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1341,(R u101 Z2311 101),Z3317⟩,⟨⟨Z644,Z4063,Z644,Z644⟩,Z1642,Z2476,Z3545⟩,⟨⟨Z877,Z4155,Z877,Z877⟩,(R u37 Z1876 37),(R Z2696 u120 120),Z3746⟩⟩,⟨⟨⟨Z157,Z3913,Z157,Z157⟩,(R (R Z1126 u88 88) u94 94),(R Z2164 u122 122),Z3052⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z3990,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1393,Z2358,Z3351⟩,⟨⟨Z728,Z4082,Z728,Z728⟩,Z1723,(R u121 Z2516 121),Z3603⟩,⟨Z909,(R u37 Z1906 37),Z2748,Z3776⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3933,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u24 Z1183 24),Z2221,(R u121 Z3138 121)⟩,⟨⟨Z515,Z4009,Z515,Z515⟩,(R (R Z1521 u14 14) u26 26),Z2379,Z3434⟩,⟨⟨Z777,Z4105,Z777,Z777⟩,Z1758,(R Z2588 u122 122),Z3653⟩,⟨Z947,(R u101 Z1941 101),Z2773,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1020 u92 92),Z2055,(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3957,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1253 57),Z2269,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u74 Z573 74),Z4050,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1582,Z2439,Z3505⟩,⟨⟨(R u65 Z840 65),Z4133,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1844 u44 44) u52 52),Z2646,Z3708⟩⟩,⟨⟨⟨Z88,(R Z3898 u14 14),Z88,Z88⟩,Z1067,Z2112,(R u121 Z2941 121)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z3975 u14 14),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1358,Z2325,Z3321⟩,⟨⟨(R u74 Z689 74),Z4068,(R u74 Z689 74),(R u74 Z689 74)⟩,(R (R Z1656 u88 88) u94 94),Z2484,Z3574⟩,⟨⟨(R u90 Z892 90),Z4165,(R u90 Z892 90),(R u90 Z892 90)⟩,(R u37 (R Z1888 u5 5) 37),(R u37 Z2703 37),Z3756⟩⟩,⟨⟨⟨Z161,Z3917,Z161,Z161⟩,(R u24 (R u7 Z1137 7) 24),(R (R Z2191 u44 44) u59 59),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z3994,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R Z1469 u61 61),Z2366,Z3384⟩,⟨⟨(R u71 Z742 71),Z4086,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1727,(R u121 Z2529 121),Z3615⟩,⟨Z919,(R u37 Z1911 37),(R u56 Z2757 56),Z3783⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3939 u14 14),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u56 (R u24 Z1191 24) 56),Z2252,Z3158⟩,⟨⟨Z525,Z4014,Z525,Z525⟩,Z1553,Z2383,Z3443⟩,⟨⟨(R Z782 u14 14),Z4111,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1765,(R Z2593 u122 122),Z3660⟩,⟨Z958,(R u37 (R u7 Z1973 7) 37),Z2796,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1027,(R u57 Z2067 57),(R u56 (R u24 Z2875 24) 56)⟩,⟨⟨(R u7 Z341 7),(R Z3963 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 (R u90 Z1270 90) 121),Z2275,Z3302⟩,⟨⟨(R Z597 u92 92),Z4054,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1591,(R Z2459 u64 64),Z3512⟩,⟨⟨(R u65 Z849 65),Z4138,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1865,Z2681,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3902,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u24 Z1077 24),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u74 Z467 74),Z3982,(R u74 Z467 74),(R u74 Z467 74)⟩,(R (R Z1366 u28 28) u59 59),Z2335,Z3325⟩,⟨⟨(R u7 Z710 7),Z4072,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2488,Z3579⟩,⟨(R u90 Z899 90),(R u101 Z1892 101),(R Z2722 u61 61),Z3760⟩⟩,⟨⟨⟨Z182,Z3921,Z182,Z182⟩,(R u7 Z1148 7),(R Z2196 u59 59),Z3095⟩,⟨⟨Z496,Z4001,Z496,Z496⟩,(R Z1495 u94 94),Z2370,Z3390⟩,⟨⟨(R u71 Z749 71),Z4091,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1734,(R (R Z2562 u52 52) u58 58),Z3620⟩,⟨Z926,(R u101 Z1932 101),(R u56 Z2765 56),Z3789⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3944,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u24 Z1196 24),Z2257,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z538,Z4036,Z538,Z538⟩,(R u63 Z1562 63),(R u63 Z2392 63),Z3460⟩,⟨⟨Z796,Z4116,Z796,Z796⟩,Z1791,Z2610,Z3666⟩,⟨Z969,(R u101 (R u71 Z1999 71) 101),(R Z2800 u120 120),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u24 Z982 24),(R u56 Z2025 56),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z321 71),Z3949,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u56 (R u24 Z1201 24) 56),Z2262,Z3198⟩,⟨⟨Z546,Z4041,Z546,Z546⟩,(R u63 Z1568 63),Z2409,Z3473⟩,⟨⟨Z804,Z4122,Z804,Z804⟩,Z1818,(R (R Z2619 u52 52) u59 59),Z3690⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3883,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1046 u5 5),Z2086,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z367 71),(R Z3968 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1279 121),(R u101 Z2304 101),(R (R Z3312 u120 120) u127 127)⟩,⟨⟨Z628,Z4059,Z628,Z628⟩,(R u24 Z1608 24),Z2469,Z3524⟩,⟨⟨Z868,Z4145,Z868,Z868⟩,Z1870,Z2689,Z3724⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,Z1112,(R u74 Z2156 74),(R u121 Z3040 121)⟩,⟨⟨(R u74 Z477 74),Z3987,(R u74 Z477 74),(R u74 Z477 74)⟩,(R Z1390 u92 92),(R Z2351 u14 14),Z3335⟩,⟨⟨(R u7 Z722 7),Z4079,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2503 57),Z3599⟩,⟨Z906,(R u101 Z1901 101),(R u101 Z2740 101),Z3769⟩⟩,⟨⟨⟨Z187,Z3927,Z187,Z187⟩,(R u71 Z1172 71),Z2218,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z505,Z4006,Z505,Z505⟩,Z1504,Z2376,Z3430⟩,⟨⟨Z768,Z4099,Z768,Z768⟩,Z1753,Z2573,Z3645⟩,⟨Z943,(R u101 Z1938 101),Z2770,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1017 u88 88) u92 92),(R u56 Z2031 56),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u71 Z330 71),Z3953,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1248 57),Z2266,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4045,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1574,(R Z2434 u127 127),Z3500⟩,⟨⟨(R u1 Z817 1),Z4128,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1841 u52 52),Z2643,Z3696⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3895,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1058,(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨⟨(R Z410 u10 10),(R Z3972 u14 14),(R Z410 u10 10),(R Z410 u10 10)⟩,Z1352,(R u101 Z2316 101),Z3318⟩,⟨⟨(R Z647 u69 69),Z4065,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1653 u88 88) u92 92) u94 94),Z2480,Z3546⟩,⟨⟨Z880,Z4156,Z880,Z880⟩,(R u37 Z1879 37),(R Z2698 u120 120),Z3750⟩⟩,⟨⟨⟨Z158,Z3914,Z158,Z158⟩,(R Z1127 u94 94),Z2170,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z3991,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1447,Z2359,Z3353⟩,⟨⟨(R u71 Z736 71),Z4083,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1724,(R u121 Z2519 121),Z3610⟩,⟨(R u90 Z910 90),(R u37 Z1907 37),Z2753,Z3778⟩⟩,⟨⟨⟨Z287,Z3934,Z287,Z287⟩,(R u56 (R u24 Z1186 24) 56),Z2222,(R u121 Z3149 121)⟩,⟨⟨Z519,Z4010,Z519,Z519⟩,(R (R Z1523 u14 14) u26 26),Z2380,Z3436⟩,⟨⟨Z778,Z4106,Z778,Z778⟩,Z1760,(R Z2589 u122 122),Z3654⟩,⟨Z948,Z1958,Z2784,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1021 u88 88) u92 92),(R Z2058 u120 120),(R u56 Z2862 56)⟩,⟨⟨Z334,Z3958,Z334,Z334⟩,(R u57 Z1254 57),Z2270,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u74 Z574 74),Z4051,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1584,Z2450,Z3506⟩,⟨⟨(R u65 Z843 65),Z4134,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1852,Z2675,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3899,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1072 u69 69),Z2117,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z424 65),(R Z3977 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1363 u28 28) u59 59),Z2329,Z3322⟩,⟨⟨(R u74 Z691 74),Z4069,(R u74 Z691 74),(R u74 Z691 74)⟩,(R (R (R Z1658 u88 88) u92 92) u94 94),Z2485,Z3575⟩,⟨Z894,(R u101 Z1889 101),(R u37 Z2710 37),Z3757⟩⟩,⟨⟨⟨Z162,Z3918,Z162,Z162⟩,(R u24 (R u7 Z1139 7) 24),(R (R Z2193 u44 44) u59 59),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u74 Z488 74),Z3996,(R u74 Z488 74),(R u74 Z488 74)⟩,(R Z1470 u61 61),Z2367,Z3385⟩,⟨⟨(R u71 Z745 71),Z4087,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1728,Z2537,Z3616⟩,⟨Z921,(R u37 Z1913 37),Z2758,Z3784⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3940,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u24 Z1193 24),Z2254,Z3178⟩,⟨⟨Z526,Z4015,Z526,Z526⟩,Z1554,(R u63 Z2385 63),Z3445⟩,⟨⟨Z787,Z4112,Z787,Z787⟩,Z1773,Z2594,Z3661⟩,⟨Z961,(R u37 (R u7 Z1974 7) 37),Z2797,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1030,(R u57 Z2070 57),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z3964 u14 14),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,(R u121 (R u90 Z1271 90) 121),Z2276,Z3303⟩,⟨⟨Z599,Z4055,Z599,Z599⟩,(R Z1603 u127 127),(R (R Z2460 u44 44) u64 64),Z3515⟩,⟨⟨(R u65 Z856 65),Z4140,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1866,Z2682,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3905,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u24 Z1087 24),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u121 Z3027 121)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3983,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1384,Z2340,Z3327⟩,⟨⟨(R u7 Z713 7),Z4073,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3589⟩,⟨(R u90 Z901 90),(R u101 Z1895 101),(R u101 Z2729 101),Z3761⟩⟩,⟨⟨⟨Z183,Z3922,Z183,Z183⟩,(R u7 Z1149 7),Z2200,(R Z3099 u122 122)⟩,⟨⟨Z497,Z4002,Z497,Z497⟩,(R Z1496 u94 94),Z2371,Z3408⟩,⟨⟨(R u71 Z751 71),Z4092,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1735,(R (R Z2563 u52 52) u58 58),Z3632⟩,⟨Z932,(R u101 Z1933 101),(R u56 Z2766 56),Z3791⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3945,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u56 (R u24 Z1197 24) 56),Z2258,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z540,Z4037,Z540,Z540⟩,(R u63 Z1563 63),(R u63 Z2394 63),Z3467⟩,⟨⟨Z798,Z4117,Z798,Z798⟩,Z1799,Z2613,Z3668⟩,⟨Z970,(R u101 (R u71 Z2000 71) 101),(R Z2801 u120 120),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3862,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z994 u28 28) u52 52),(R u56 Z2028 56),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u71 Z322 71),Z3950,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u56 (R u24 Z1202 24) 56),Z2263,(R Z3205 u122 122)⟩,⟨⟨Z551,Z4042,Z551,Z551⟩,(R u63 Z1569 63),Z2412,Z3475⟩,⟨⟨Z806,Z4123,Z806,Z806⟩,Z1819,Z2630,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1051,(R u121 Z2093 121),(R u121 Z2935 121)⟩,⟨⟨(R Z386 u88 88),(R Z3969 u14 14),(R Z386 u88 88),(R Z386 u88 88)⟩,(R u121 Z1280 121),(R u101 Z2307 101),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z631,Z4060,Z631,Z631⟩,Z1609,Z2471,Z3525⟩,⟨⟨Z871,Z4151,Z871,Z871⟩,(R u37 Z1873 37),Z2693,Z3733⟩⟩,⟨⟨⟨Z155,Z3910,Z155,Z155⟩,(R (R Z1123 u88 88) u94 94),(R u74 Z2158 74),(R u121 Z3041 121)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z3988,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R Z1391 u92 92),(R Z2353 u14 14),Z3337⟩,⟨⟨(R u7 Z723 7),Z4080,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2506 57),Z3601⟩,⟨(R u90 Z907 90),(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101),Z3773⟩⟩,⟨⟨⟨Z188,Z3928,Z188,Z188⟩,(R u71 Z1174 71),Z2219,(R u121 Z3136 121)⟩,⟨⟨Z509,Z4007,Z509,Z509⟩,Z1509,Z2377,Z3432⟩,⟨⟨Z775,Z4100,Z775,Z775⟩,Z1754,Z2579,Z3651⟩,⟨Z944,(R u101 Z1939 101),Z2771,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1018 u88 88) u92 92),Z2033,(R u63 Z2817 63)⟩,⟨⟨(R u71 Z331 71),Z3954,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1250 57),Z2267,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4047,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1580,Z2435,Z3501⟩,⟨⟨(R u1 Z823 1),Z4129,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1842 u44 44) u52 52),Z2644,Z3703⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3896,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1060,(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z3973 u14 14),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1353,(R u101 Z2317 101),Z3319⟩,⟨⟨(R Z651 u69 69),Z4066,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1654 u88 88) u92 92) u94 94),Z2482,Z3551⟩,⟨⟨Z883,Z4159,Z883,Z883⟩,(R u37 Z1880 37),(R Z2699 u120 120),Z3752⟩⟩,⟨⟨⟨Z159,Z3915,Z159,Z159⟩,(R (R Z1128 u88 88) u94 94),Z2185,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u74 Z484 74),Z3992,(R u74 Z484 74),(R u74 Z484 74)⟩,Z1448,Z2361,Z3372⟩,⟨⟨(R u71 Z739 71),Z4084,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1725,(R u121 Z2523 121),Z3613⟩,⟨Z913,(R u37 Z1908 37),(R u56 Z2754 56),Z3780⟩⟩,⟨⟨⟨Z290,Z3935,Z290,Z290⟩,(R u24 Z1187 24),Z2250,(R u121 Z3150 121)⟩,⟨⟨Z522,Z4011,Z522,Z522⟩,(R (R Z1525 u14 14) u26 26),Z2381,Z3437⟩,⟨⟨(R Z779 u14 14),Z4108,(R Z779 u14 14),(R Z779 u14 14)⟩,Z1761,(R Z2591 u122 122),Z3656⟩,⟨Z952,(R u37 (R u7 Z1962 7) 37),Z2786,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1022 u88 88) u92 92),(R Z2061 u120 120),(R u56 (R u24 Z2863 24) 56)⟩,⟨⟨(R u7 Z339 7),(R Z3960 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 (R u90 Z1265 90) 121),Z2271,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z581,Z4052,Z581,Z581⟩,Z1585,(R (R Z2456 u44 44) u64 64),Z3508⟩,⟨⟨(R u65 Z845 65),Z4135,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1854,Z2676,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3900,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1075 u69 69),Z2122,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z428 65),(R Z3978 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1364 u28 28) u59 59),Z2330,Z3323⟩,⟨⟨(R Z702 u94 94),Z4070,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1659,Z2486,Z3577⟩,⟨(R u90 Z895 90),(R u101 Z1890 101),(R u37 Z2712 37),Z3758⟩⟩,⟨⟨⟨Z164,Z3919,Z164,Z164⟩,(R u7 Z1145 7),(R (R Z2194 u44 44) u59 59),Z3083⟩,⟨⟨Z493,Z3997,Z493,Z493⟩,(R Z1473 u61 61),Z2368,Z3386⟩,⟨⟨(R u71 Z746 71),Z4088,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1729,Z2541,Z3618⟩,⟨Z922,(R u37 Z1914 37),Z2760,Z3786⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3941,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u24 Z1194 24),Z2255,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z529,Z4034,Z529,Z529⟩,(R u63 Z1557 63),(R u63 Z2388 63),Z3446⟩,⟨⟨Z790,Z4114,Z790,Z790⟩,Z1787,Z2606,Z3663⟩,⟨Z964,(R u101 (R u71 Z1988 71) 101),Z2798,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1032,(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z343 7),(R Z3965 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1274 121),(R u37 Z2278 37),Z3306⟩,⟨⟨Z611,Z4056,Z611,Z611⟩,(R Z1604 u127 127),(R (R Z2461 u44 44) u64 64),Z3517⟩,⟨⟨Z859,Z4141,Z859,Z859⟩,Z1867,Z2683,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3906,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u24 Z1091 24),(R (R Z2142 u10 10) u58 58),(R u121 Z3028 121)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3984,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1386,Z2341,Z3328⟩,⟨⟨(R u7 Z714 7),Z4074,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2493 57),Z3591⟩,⟨Z903,(R u101 Z1896 101),(R u101 Z2732 101),Z3762⟩⟩,⟨⟨⟨Z184,Z3923,Z184,Z184⟩,(R u71 Z1167 71),Z2203,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z499,Z4003,Z499,Z499⟩,(R Z1497 u94 94),Z2372,Z3424⟩,⟨⟨Z758,Z4094,Z758,Z758⟩,Z1749,(R (R Z2565 u52 52) u58 58),Z3633⟩,⟨Z935,(R u101 Z1934 101),(R u56 Z2767 56),Z3792⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3946,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u56 (R u24 Z1198 24) 56),Z2259,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z541,Z4038,Z541,Z541⟩,Z1564,(R u63 Z2398 63),Z3469⟩,⟨⟨Z800,Z4119,Z800,Z800⟩,Z1813,(R (R Z2615 u52 52) u59 59),Z3670⟩,⟨(R u24 Z971 24),Z2011,(R Z2802 u120 120),Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
