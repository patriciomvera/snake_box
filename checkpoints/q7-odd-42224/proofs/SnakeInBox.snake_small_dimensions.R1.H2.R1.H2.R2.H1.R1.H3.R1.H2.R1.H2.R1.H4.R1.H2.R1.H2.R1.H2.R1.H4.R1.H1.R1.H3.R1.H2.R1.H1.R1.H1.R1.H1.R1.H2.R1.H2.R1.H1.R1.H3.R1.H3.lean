import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (lf 141841429446660) (lf 14228750533) (lf 1085498367919587504) (lf 141841429446660)) (node (lf 18143888236557) (lf 132505178546321) (lf 3211559) (lf 18143888236557)) (node (lf 1400875) (lf 105181121531399715726917660) (lf 139648446742556) (lf 1400875)) (node (lf 12886417576) (lf 132506789404841) (lf 126457259802696) (lf 12886417576))) (node (node (lf 110512261177481) (lf 8560262142083443769540) (lf 8389615675) (lf 110512261177481)) (node (lf 2214830097) (lf 118761551593620) (lf 3342673) (lf 2214830097)) (node (lf 6936768500368374268044) (lf 139103053652125) (lf 105564659515436) (lf 6936768500368374268044)) (node (lf 103916399599773) (lf 1941739) (lf 17047347326) (lf 103916399599773))) (node (node (lf 1302663) (lf 7315628109) (lf 139104060407996) (lf 1302663)) (node (lf 303139) (lf 136903762026697) (lf 3187075) (lf 303139)) (node (lf 1450033) (lf 53332690051105) (lf 116560715481146) (lf 1450033)) (node (lf 864796144299262110) (lf 132507057873069) (lf 16644833376) (lf 864796144299262110))) (node (node (lf 11879587985) (lf 1695943) (lf 3285391) (lf 11879587985)) (node (lf 95119098552483) (lf 53332555817045) (lf 17046757502) (lf 95119098552483)) (node (lf 106114751783085) (lf 1925351) (lf 131954281152576) (lf 106114751783085)) (node (lf 869298094524989600) (lf 132507192058031) (lf 869298094524989600) (lf 869298094524989600)))) (node (node (node (lf 2483101701) (lf 963883583378350214) (lf 1007699) (lf 2483101701)) (node (lf 88521223397517) (lf 8855446076609906966672) (lf 3350935) (lf 88521223397517)) (node (lf 10994736874783114616866) (lf 139103053766869) (lf 11274838056) (lf 10994736874783114616866)) (node (lf 3959767066) (lf 136905372803273) (lf 139651399532616) (lf 3959767066))) (node (node (lf 24740957921293) (lf 8560262142083443769480) (lf 8255135803) (lf 24740957921293)) (node (lf 4362346513) (lf 122060287959238) (lf 3211615) (lf 4362346513)) (node (lf 8707709976289488437388) (lf 1576312652513886286) (lf 14362705964) (lf 8707709976289488437388)) (node (lf 139101174472877) (lf 68727060930667) (lf 131955623329876) (lf 139101174472877))) (node (node (lf 1695919) (lf 14832771277) (lf 8523825262) (lf 1695919)) (node (lf 1400995) (lf 1794139) (lf 12483354682) (lf 1400995)) (node (lf 35737416605737) (lf 53332488618016) (lf 131953878499386) (lf 35737416605737)) (node (lf 4362469408) (lf 132507057627309) (lf 16644882534) (lf 4362469408))) (node (node (lf 1736853) (lf 62128917192781) (lf 3211529) (lf 1736853)) (node (lf 385065) (lf 51133398294557) (lf 105563585773596) (lf 385065)) (node (lf 132504104607919) (lf 884772) (lf 13422362691) (lf 132504104607919)) (node (lf 1613893) (lf 140203773452463) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1630343) (lf 44535120437257) (lf 16712007864) (lf 1630343)) (node (lf 8117414157133615939724) (lf 51132995625029) (lf 3260743) (lf 8117414157133615939724)) (node (lf 129205167055019) (lf 139103322218709) (lf 14362673192) (lf 129205167055019)) (node (lf 855787295844155546) (lf 1080992019110232232) (lf 1753295) (lf 855787295844155546))) (node (node (lf 9887797121270329483268) (lf 1925327) (lf 8389607516) (lf 9887797121270329483268)) (node (lf 123705863954589) (lf 123709622509781) (lf 3342687) (lf 123705863954589)) (node (lf 385067) (lf 140202833862871) (lf 16644407340) (lf 385067)) (node (lf 1135012671898730652) (lf 7584194637) (lf 15034138720) (lf 1135012671898730652))) (node (node (lf 3288473609) (lf 15906611405) (lf 17114710238) (lf 3288473609)) (node (lf 303139) (lf 6107586587) (lf 1695879) (lf 303139)) (node (lf 62126769446957) (lf 123710025179345) (lf 12885450816) (lf 62126769446957)) (node (lf 4362469408) (lf 62129856929895) (lf 138554572243056) (lf 4362469408))) (node (node (lf 50031738724379) (lf 101553901283135817486237712) (lf 3244303) (lf 50031738724379)) (node (lf 1324114368627277858) (lf 53332555767837) (lf 13892812828) (lf 1324114368627277858)) (node (lf 106114751766673) (lf 7248314404) (lf 15435874371) (lf 106114751766673)) (node (lf 46734143692805) (lf 1974385) (lf 46734143692805) (lf 46734143692805)))) (node (node (node (lf 2751602697) (lf 128106595147973) (lf 136904768684216) (lf 2751602697)) (node (lf 12819095707) (lf 50583239802948) (lf 3260747) (lf 12819095707)) (node (lf 59926672416781) (lf 139103322218653) (lf 16644374568) (lf 59926672416781)) (node (lf 103366643761306) (lf 7315742763) (lf 16107823216) (lf 103366643761306))) (node (node (lf 148439304618000) (lf 7315529805) (lf 16980476124) (lf 148439304618000)) (node (lf 123708011454621) (lf 136904298930391) (lf 3285391) (lf 123708011454621)) (node (lf 16040468655) (lf 140202699579551) (lf 12482797626) (lf 16040468655)) (node (lf 140200686117039) (lf 8389500973) (lf 16913186940) (lf 140200686117039))) (node (node (lf 10805715085) (lf 647239) (lf 3162371) (lf 10805715085)) (node (lf 2751766533) (lf 14832853147) (lf 15436144742) (lf 2751766533)) (node (lf 62126769446929) (lf 1013431976714764448) (lf 116561118134336) (lf 62126769446929)) (node (lf 869299194305118384) (lf 110620845065368920025317422) (lf 139654889193596) (lf 869299194305118384))) (node (node (lf 120407194837147) (lf 132506252353741) (lf 3195163) (lf 120407194837147)) (node (lf 828759099802157192) (lf 68725718556749) (lf 126454307012636) (lf 828759099802157192)) (node (lf 132504104607913) (lf 131407277777095) (lf 13422420040) (lf 132504104607913)) (node (lf 5704818693) (lf 62129655382064) (lf 5704818693) (lf 5704818693))))) (node (node (node (node (lf 1335431) (lf 1630279) (lf 1085498367919390896) (lf 1335431)) (node (lf 17594132414476) (lf 132506252353681) (lf 3195179) (lf 17594132414476)) (node (lf 32438747504683) (lf 123709890978005) (lf 94569274638376) (lf 32438747504683)) (node (lf 16644571321) (lf 136904835915977) (lf 131954818023496) (lf 16644571321))) (node (node (lf 92368641532038) (lf 7969930299079227113608) (lf 8523833435) (lf 92368641532038)) (node (lf 4362346525) (lf 990910679573102740) (lf 3227987) (lf 4362346525)) (node (lf 8707709976289488486564) (lf 8265136760400524181660) (lf 109962706092076) (lf 8707709976289488486564)) (node (lf 139100906021037) (lf 16040943787) (lf 14363033684) (lf 139100906021037))) (node (node (lf 1433735) (lf 7315496973) (lf 139104060407996) (lf 1433735)) (node (lf 2885984291) (lf 136904298930377) (lf 3219847) (lf 2885984291)) (node (lf 35737416622125) (lf 53332622934096) (lf 14362820666) (lf 35737416622125)) (node (lf 1144019871287591070) (lf 139104127639725) (lf 138553498501216) (lf 1144019871287591070))) (node (node (lf 14027071633) (lf 1827023) (lf 3293443) (lf 14027071633)) (node (lf 11544076450) (lf 68725987057755) (lf 92369446043676) (lf 11544076450)) (node (lf 132503030849709) (lf 1892515) (lf 16644571200) (lf 132503030849709)) (node (lf 565315) (lf 140203907735727) (lf 565315) (lf 565315)))) (node (node (node (lf 4630618117) (lf 1035941177416278150) (lf 999506) (lf 4630618117)) (node (lf 121506840682651) (lf 6107603027) (lf 3178821) (lf 121506840682651)) (node (lf 102816082665643) (lf 121510733455517) (lf 109962437656616) (lf 102816082665643)) (node (lf 8187764778) (lf 136905372803241) (lf 14227767375) (lf 8187764778))) (node (node (lf 24740957888517) (lf 12175328519692063703106) (lf 2072701) (lf 24740957888517)) (node (lf 6509830161) (lf 14899937495) (lf 3244383) (lf 6509830161)) (node (lf 3288719403) (lf 1576329145188302926) (lf 123156845821996) (lf 3288719403)) (node (lf 139101174472861) (lf 8389501035) (lf 16644735060) (lf 139101174472861))) (node (node (lf 927837191354318982) (lf 15906513101) (lf 8523825246) (lf 927837191354318982)) (node (lf 1351717) (lf 6376104027) (lf 12886007872) (lf 1351717)) (node (lf 26941055115281) (lf 123710025212121) (lf 16644522042) (lf 26941055115281)) (node (lf 532528) (lf 139104127393965) (lf 138553901154406) (lf 532528))) (node (node (lf 270345) (lf 53331750395921) (lf 3326221) (lf 270345)) (node (lf 843817) (lf 68725718605853) (lf 10469531676) (lf 843817)) (node (lf 106114751766697) (lf 7248314404) (lf 14227767363) (lf 106114751766697)) (node (lf 46734412161093) (lf 9372026984762366017742) (lf 46734412161093) (lf 46734412161093)))) (node (node (node (lf 1122313) (lf 40136872591368) (lf 16711876792) (lf 1122313)) (node (lf 8117414157133615890572) (lf 50583239802948) (lf 3342663) (lf 8117414157133615890572)) (node (lf 1417261) (lf 123709890928797) (lf 123156577386536) (lf 1417261)) (node (lf 104466222637226) (lf 1117020816129196200) (lf 15033172047) (lf 104466222637226))) (node (node (lf 95118293082253) (lf 1925339) (lf 68727664902236) (lf 95118293082253)) (node (lf 123708011454623) (lf 119311441764553) (lf 3342701) (lf 123708011454623)) (node (lf 7449468971) (lf 123710025162911) (lf 138550008840236) (lf 7449468971)) (node (lf 106115691405487) (lf 7584194605) (lf 15436791910) (lf 106115691405487))) (node (node (lf 5435957257) (lf 14832738445) (lf 17114710206) (lf 5435957257)) (node (lf 3020234789) (lf 8255135771) (lf 14228185172) (lf 3020234789)) (node (lf 35737416572945) (lf 123710025179297) (lf 109964048269376) (lf 35737416572945)) (node (lf 106115691421881) (lf 69826572574827) (lf 139654083887216) (lf 106115691421881))) (node (node (lf 155037179543579) (lf 101553901350691461298487312) (lf 3260687) (lf 155037179543579)) (node (lf 1384489) (lf 68725987057741) (lf 116558702215196) (lf 1384489)) (node (lf 132504104607917) (lf 1892455) (lf 16107044931) (lf 132504104607917)) (node (lf 4899512325) (lf 62129856946257) (lf 4899512325) (lf 4899512325)))) (node (node (node (lf 4899086345) (lf 128107132035271) (lf 8523849851) (lf 4899086345)) (node (lf 14966579355) (lf 6174711876) (lf 3293515) (lf 14966579355)) (node (lf 486415151055323172) (lf 139103053717709) (lf 138549740404776) (lf 486415151055323172)) (node (lf 106115557187757) (lf 7449960491) (lf 2031695) (lf 106115557187757))) (node (node (lf 1187975) (lf 5436448781) (lf 16980476092) (lf 1187975)) (node (lf 123708011454609) (lf 136903762043081) (lf 3309935) (lf 123708011454609)) (node (lf 16040452267) (lf 8265145767599913156766) (lf 109963645616186) (lf 16040452267)) (node (lf 140200686117023) (lf 7315497005) (lf 17047404670) (lf 140200686117023))) (node (node (lf 10805715081) (lf 778319) (lf 3195139) (lf 10805715081)) (node (lf 368677) (lf 14967070875) (lf 16107233392) (lf 368677)) (node (lf 91880723694654925561987088) (lf 1013431976714698912) (lf 14362869824) (lf 91880723694654925561987088)) (node (lf 869299194305118368) (lf 132507192090855) (lf 869299194305118368) (lf 869299194305118368))) (node (node (lf 120409073885339) (lf 123709085556881) (lf 3244315) (lf 120409073885339)) (node (lf 1044936280432255140) (lf 51132995575837) (lf 131951865233436) (lf 1044936280432255140)) (node (lf 132503030800529) (lf 130857454854342) (lf 116561655005256) (lf 132503030800529)) (node (lf 97926090784102505085681668) (lf 132507192107217) (lf 97926090784102505085681668) (lf 97926090784102505085681668))))) (node (node (node (node (lf 1327238) (lf 1468216364308684866) (lf 1085498367650955440) (lf 1327238)) (node (lf 50579682598938) (lf 8265082710607389065360) (lf 3309867) (lf 50579682598938)) (node (lf 32438613270563) (lf 139103322218715) (lf 102265856147496) (lf 32438613270563)) (node (lf 16644513960) (lf 136904835915945) (lf 16644636744) (lf 16644513960))) (node (node (lf 109960827576454) (lf 8560226109437932765320) (lf 8523833403) (lf 109960827576454)) (node (lf 6509830173) (lf 122610110881991) (lf 3277139) (lf 6509830173)) (node (lf 8707709976289488486540) (lf 1826911) (lf 13892943916) (lf 8707709976289488486540)) (node (lf 139100906021021) (lf 1941613) (lf 123159530176596) (lf 139100906021021))) (node (node (lf 1433759) (lf 3984911095072614285324) (lf 2089087) (lf 1433759)) (node (lf 352291) (lf 1008925627905638600) (lf 11275395112) (lf 352291)) (node (lf 35737416622121) (lf 53332622934048) (lf 123157785346106) (lf 35737416622121)) (node (lf 1144019321196232862) (lf 139104396091597) (lf 139653010145376) (lf 1144019321196232862))) (node (node (lf 14027202705) (lf 1958095) (lf 3326211) (lf 14027202705)) (node (lf 335907) (lf 53332555816989) (lf 94568469331996) (lf 335907)) (node (lf 106114751783081) (lf 1925283) (lf 138551351017536) (lf 106114751783081)) (node (lf 581699) (lf 140203773485287) (lf 581699) (lf 581699)))) (node (node (node (lf 306264566675865605) (lf 1035945575865442438) (lf 136904835801273) (lf 306264566675865605)) (node (lf 121506572230805) (lf 1522266157712302146) (lf 3227973) (lf 121506572230805)) (node (lf 102815948431523) (lf 139103053766813) (lf 13892911144) (lf 102815948431523)) (node (lf 8187764762) (lf 132506789159081) (lf 14228774996) (lf 8187764762))) (node (node (lf 42333143932933) (lf 1695949) (lf 68727664902236) (lf 42333143932933)) (node (lf 6510092321) (lf 14497276102) (lf 3277151) (lf 6510092321)) (node (lf 401455) (lf 123710025195735) (lf 126455380754476) (lf 401455)) (node (lf 139100905906333) (lf 7315742765) (lf 138552693194836) (lf 139100905906333))) (node (node (lf 1187857) (lf 14832738501) (lf 8523726942) (lf 1187857)) (node (lf 2751766563) (lf 6241869851) (lf 13422878792) (lf 2751766563)) (node (lf 62125695672361) (lf 123710025212113) (lf 138550948364346) (lf 62125695672361)) (node (lf 532512) (lf 1080994218401956012) (lf 139653412798566) (lf 532512))) (node (node (lf 262152) (lf 62128917192777) (lf 3162383) (lf 262152)) (node (lf 843811) (lf 53332555767885) (lf 109961632350236) (lf 843811)) (node (lf 97318390276241) (lf 557092) (lf 1753155) (lf 97318390276241)) (node (lf 5167980613) (lf 8855513644349823500462) (lf 5167980613) (lf 5167980613)))) (node (node (node (lf 2751537157) (lf 43985364631560) (lf 136904768684216) (lf 2751537157)) (node (lf 12819112095) (lf 6174711890) (lf 3195211) (lf 12819112095)) (node (lf 26941055131661) (lf 139103322218701) (lf 126455112319016) (lf 26941055131661)) (node (lf 104466222637210) (lf 1925227) (lf 15435874383) (lf 104466222637210))) (node (node (lf 112711552966797) (lf 128657491869900) (lf 8389492828) (lf 112711552966797)) (node (lf 106113677893777) (lf 136903762043093) (lf 3211631) (lf 106113677893777)) (node (lf 909359) (lf 140202833862815) (lf 139649520484396) (lf 909359)) (node (lf 106115691405471) (lf 68727060930637) (lf 16107880560) (lf 106115691405471))) (node (node (lf 3288604689) (lf 15906480269) (lf 17114579134) (lf 3288604689)) (node (lf 3020234789) (lf 4501428942933745877018) (lf 1753223) (lf 3020234789)) (node (lf 62126769446953) (lf 123710025113761) (lf 12885549120) (lf 62126769446953)) (node (lf 106115691389089) (lf 69826572574823) (lf 16913465468) (lf 106115691389089))) (node (node (lf 155037179789339) (lf 123709085556937) (lf 3293455) (lf 155037179789339)) (node (lf 26391030824968) (lf 53332555702301) (lf 14362574876) (lf 26391030824968)) (node (lf 132503030833297) (lf 7449927751) (lf 2031683) (lf 132503030833297)) (node (lf 5704884293) (lf 62129789829200) (lf 5704884293) (lf 5704884293)))) (node (node (node (lf 4899282953) (lf 128107668971721) (lf 8389615723) (lf 4899282953)) (node (lf 14966841503) (lf 120960776315076) (lf 3342667) (lf 14966841503)) (node (lf 486415151055273996) (lf 121510330736797) (lf 139649252048936) (lf 486415151055273996)) (node (lf 106115557187741) (lf 549499634927362090) (lf 2031823) (lf 106115557187741))) (node (node (lf 1302673) (lf 6241755205) (lf 16980345020) (lf 1302673)) (node (lf 864779649745649808) (lf 123709622493385) (lf 3342703) (lf 864779649745649808)) (node (lf 16040583343) (lf 9371950412022486253726) (lf 12482895930) (lf 16040583343)) (node (lf 140200551866543) (lf 110016824881924623630434348) (lf 126458870415456) (lf 140200551866543))) (node (node (lf 11879456905) (lf 909391) (lf 3227907) (lf 11879456905)) (node (lf 3020201989) (lf 122060556427418) (lf 2031751) (lf 3020201989)) (node (lf 91882494582086001678942224) (lf 1013431976446263456) (lf 123158187999296) (lf 91882494582086001678942224)) (node (lf 869299194305052832) (lf 140203907735787) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 119857371906203) (lf 132506252353737) (lf 3277083) (lf 119857371906203)) (node (lf 1044936279962452104) (lf 68725718556701) (lf 16644276252) (lf 1044936279962452104)) (node (lf 132504104607889) (lf 136905372803303) (lf 14362935368) (lf 132504104607889)) (node (lf 117111747322053) (lf 132507057856721) (lf 117111747322053) (lf 117111747322053))))) (node (node (node (node (lf 872488965) (lf 127008023060679) (lf 1085497268139327664) (lf 872488965)) (node (lf 50579682598924) (lf 8855378520966094717072) (lf 3178801) (lf 50579682598924)) (node (lf 58827831877675) (lf 123709890977949) (lf 105564391079976) (lf 58827831877675)) (node (lf 1531963) (lf 128108608430249) (lf 138551887888456) (lf 1531963))) (node (node (lf 1155085) (lf 8560262138234951729288) (lf 8255266875) (lf 1155085)) (node (lf 53330676293661) (lf 122060287959238) (lf 3277149) (lf 53330676293661)) (node (lf 8707709974640019669132) (lf 69825498701915) (lf 116559775957036) (lf 8707709974640019669132)) (node (lf 106115557073053) (lf 7584194667) (lf 126458065109076) (lf 106115557073053))) (node (node (lf 1695903) (lf 14027432133) (lf 69827176546398) (lf 1695903)) (node (lf 1351843) (lf 1117012018962530504) (lf 11543830572) (lf 1351843)) (node (lf 62126769446959) (lf 53332622835744) (lf 126456320278586) (lf 62126769446959)) (node (lf 1581121) (lf 139104396091565) (lf 131956831289446) (lf 1581121))) (node (node (lf 1278101) (lf 1712209) (lf 3350935) (lf 1278101)) (node (lf 6912548899) (lf 68725718605909) (lf 102265050841116) (lf 6912548899)) (node (lf 132503030849705) (lf 884804) (lf 139650862661696) (lf 132503030849705)) (node (lf 680003) (lf 140203773485231) (lf 680003) (lf 680003)))) (node (node (node (lf 1122439) (lf 1646665) (lf 16712007896) (lf 1122439)) (node (lf 103914654638229) (lf 1744981) (lf 3227975) (lf 103914654638229)) (node (lf 129205167038635) (lf 123709890928845) (lf 116559507521576) (lf 129205167038635)) (node (lf 67074169061402) (lf 136904835670185) (lf 1753167) (lf 67074169061402))) (node (node (lf 42334217805837) (lf 1925325) (lf 8389607532) (lf 42334217805837)) (node (lf 106113677910173) (lf 14899929286) (lf 3318163) (lf 106113677910173)) (node (lf 7449485359) (lf 140202833862875) (lf 131952938975276) (lf 7449485359)) (node (lf 864795044787617948) (lf 8389533805) (lf 139652204838996) (lf 864795044787617948))) (node (node (lf 1140957193) (lf 15906480325) (lf 69827176546398) (lf 1140957193)) (node (lf 3020202019) (lf 6376087579) (lf 1105999) (lf 3020202019)) (node (lf 35737416605713) (lf 123710025212065) (lf 139650460008506) (lf 35737416605713)) (node (lf 4362469408) (lf 1957999) (lf 16644964464) (lf 4362469408))) (node (node (lf 1269787) (lf 62128917192721) (lf 3211535) (lf 1269787)) (node (lf 843823) (lf 68725987057749) (lf 10469629980) (lf 843823)) (node (lf 132503030833321) (lf 7248314404) (lf 15033172035) (lf 132503030833321)) (node (lf 5704851525) (lf 9372022478413690945710) (lf 5704851525) (lf 5704851525)))) (node (node (node (lf 4899020805) (lf 43985364615176) (lf 136904768684216) (lf 4899020805)) (node (lf 14966595743) (lf 5704925252) (lf 3244363) (lf 14966595743)) (node (lf 59926672416811) (lf 123709890863261) (lf 131952670539816) (lf 59926672416811)) (node (lf 855787295844155546) (lf 7449976939) (lf 16107044943) (lf 855787295844155546))) (node (node (lf 112160656195725) (lf 5436448837) (lf 139104127525053) (lf 112160656195725)) (node (lf 123705863938193) (lf 123709622509769) (lf 3260783) (lf 123705863938193)) (node (lf 12819243183) (lf 140202699612375) (lf 105565599039546) (lf 12819243183)) (node (lf 140200686117051) (lf 8389501005) (lf 2031830) (lf 140200686117051))) (node (node (lf 5436219409) (lf 663631) (lf 140203706269886) (lf 5436219409)) (node (lf 335909) (lf 14967087323) (lf 15033491552) (lf 335909)) (node (lf 62125695639569) (lf 1013431976714764496) (lf 13893107776) (lf 62125695639569)) (node (lf 106115557171361) (lf 69826572574767) (lf 17047683198) (lf 106115557171361))) (node (node (lf 102815008792731) (lf 132505178579145) (lf 3326223) (lf 102815008792731)) (node (lf 128105521160357) (lf 68725987057693) (lf 123155772080156) (lf 128105521160357)) (node (lf 106114751733905) (lf 7382818886) (lf 16912449603) (lf 106114751733905)) (node (lf 5167947781) (lf 62129789829168) (lf 5167947781) (lf 5167947781)))) (node (node (node (lf 9740205152083120300036) (lf 119311039013001) (lf 8389615707) (lf 9740205152083120300036)) (node (lf 1318945) (lf 120960776315028) (lf 3178833) (lf 1318945)) (node (lf 130303739125925) (lf 139103053717661) (lf 102266124582956) (lf 130303739125925)) (node (lf 139101174472891) (lf 16040960235) (lf 16913129596) (lf 139101174472891))) (node (node (lf 1433745) (lf 7315497029) (lf 139104060407996) (lf 1433745)) (node (lf 1008894837821505680) (lf 136904298930389) (lf 3252619) (lf 1008894837821505680)) (node (lf 1071961176731410602) (lf 1843297) (lf 13893058618) (lf 1071961176731410602)) (node (lf 140200551866527) (lf 139104396091627) (lf 131956428636256) (lf 140200551866527))) (node (node (lf 14026940553) (lf 1712335) (lf 3252619) (lf 14026940553)) (node (lf 303109) (lf 1810525) (lf 16912539772) (lf 303109)) (node (lf 97318524526761) (lf 1013430876934635680) (lf 126456722931776) (lf 97318524526761)) (node (lf 869299194036617376) (lf 140203907735783) (lf 869299194036617376) (lf 869299194036617376))) (node (node (lf 1286173) (lf 123709085524113) (lf 3326235) (lf 1286173)) (node (lf 1044936280432255112) (lf 68725718491165) (lf 138548935098396) (lf 1044936280432255112)) (node (lf 136902151184553) (lf 132506789404873) (lf 123158724870216) (lf 136902151184553)) (node (lf 13691846853) (lf 1085498367919587536) (lf 13691846853) (lf 13691846853))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x96c072844901d20f4c21e81ab0cce0634167845d050e12a4256848308e604240a580190cb91176212844b031a0b3c12d86d709ca01cc22e847d002a11cc378c0ab00d91b5e19f80a50dad1bb62ac818108720e94209855b0576154c06b86848bd70aec2a9402f810a021c0388029005e119c2f5849d020a109c0c546eb86fa0f7c20881d308a51b6e37585d50d0e1b6c0e584fd0a6205540d684430b9d1bae37680eb039607342dc85cb02aa02b42e886eb0b851bbe15c840e8ddb1bb407586db039a072c294852d015a055429586eb0a5d1bb637380eb0d0e07340e584f509f202b40aa84f709f61bae15c86b08dd30aec20744bb8b960d8c2604039807212ec19546e7835a10f2134c2690c010006000848502111b961d2835f06b2099c1fe83f90ba60cc42da445d89d61172371c37d08211b861ec85428dbf08141b1820c8dbb060420946db8292072a36cc5b90576161a36bc06d002a006436b82f106920a6c12b81e30d991b5e2b785930d991b563578344842b007410a46d3884a102a22ec4250cce06342258105059e1172368c1030bd11b3e00c80150d9b03a407285e88d9703541b446c985e20a6c0f1834904ae062217dc0d50d010b4e17883490536095c0f185e8831311942f481030312062c1698409084e0a5417d849c8d630df4207465d81aa03d226bc56f0b2617a2269c147075218020c8c19b02c205c40c844d1875e145a0c8c1b50322012a16cc2d90331133e09283c10469130e26b80048983137c00244bf89a6001225cc4d5000912de2708004895f131400244a5899a0012251c4d1046912262678004841b0044002420b84c20832104c26104110816130820a83cb09640f2820488ff122423f446b891211aa115c4af045500e62578038800312bc000449b897212da146c4bf0519123e25f848e88eb130c32e445b8986116a236c4c108d90a36251828c88e31294146422b893608aa01cc475007111b6236803888c711c401c400188c60002126c6b1049917c616185f0892b097424a4021871a00821ecc2bb0c690a360f3828c84e3095c138432b84ba0f62194c25b06550a1e12d832883f7078c0fd427384ae09ca09cc2650271008e0078022804b003c012425f84be0a1a142c25f05090a2612f828887db09941f643eb84ca0faa19ec26306790cee131833a87df09941f746c786620d62239c473007118c617e8430896b069c0ee445b88b60002030c0610c6105d61978454812701a4049416382ea058c025418f80e6063a22ec0730002117423d449584560f6424a84c3096911e6261847900e51b1616b845484a7094412981248d870f7422946c1830a078235fc1b7032511ce25c84728d7b0dfc1ef84048d770f741e084028d73136400246b7883610c2126c405080e09441cf82348493093412482208d6b06dc0ce819503ba01dc33846b386620a9a316c1770c591ac6132825f08091abe19282aa8d5b03840868120804305ec01080fe8d57106c225445989821164000448d897e1232354c12d07ed1a9e1e284388d4b05ac0ec46a385720aaa20cc38b08311a86210869f85ee10c224ec49d04551a761c486388d37035c07a469982fe106234bc40905291a560f783668d270ae4209419180ee0642243c17102c2012a0adc15b090e00e2348c0a506911a3e1d7842e88df11bc01c468d8706103a345c035024d1a261368348892f125c115468781460732342c1ef06e11a0e178867e8d030ecc1b4467f83de0a6a33ec0a50cf700740364679835210fa24cc38d080d1186115846109310856136821485470c4415f82a28cef0f741df83fe8ceb0cb4153416782ce012a339c363000919c60be8169009519be1df866d878a08d2335c207054d04e60308139009519a620d842e8ccf10940c54665821a064a331c3d507e919861d284408cbf0e3c208465d892a08aa32dc3a50871196619884548caf01dc0cc4655821a06620dac1b30369057e0af804a8ca70c7c328c1a50879193e0de81928c9b0e24207464b863210f213ac27506bd192618f8647835610f2322c1b90376012a321c365046919061e386208c7f06a421e463d849a0802221c3c7088502f61ab835f012e02f231dc24f049a10e231cc2c3081d18de1ef8452892312e42484635840e0ab2319c41b077210ba12ac4210861089e3148229044e07f414440378242048c12a8036836b06d40254631826e0254025462f84be0984114462d82ca012a315c1b7032918a61148227048e0802313c2f7010d18961e3843a8c470cc41554621835210ea30fc2fd0865187626184788c37136c002461989ba0012263c4c70009120e26184828c2f05ac07c46158582184e1c784188c23134c2c6804a8c1f09f41af460d89960012305c4c9000918260bc80fe8c0f0cc4228409b813601f2302c24d03fd180e15a84128c0300e4115846f098612522ffc31f087917f603d82dc8bf7028c0e845f9874a10ea2fbc3fb06b511de03b819488cf00e423384768beb142c2f9c17f0bd917c615c857c8bdf02b40e645ed871610422f5c087005617a6000803908b6130c237445f8002117622f845c8bcf036c1b445e5807a00fc0e045e3800208ac22e84bf092d178618884388bbf108421744658002119c232415d80720574243c46d0982121a05bc0b70162012a2eec30d064208d22edc1510395) (q (ReplayFast.packedGroup 6 0x1a1606d86848a7f14fc0c043fd87fa15143b1853b04da14fc29b876502a2147c05687610a820d2416f82f10dce139a3b0c7610a0a1d8c2a184c9056a103c1c2820505591d9e1c284108ecb0ff42a2853f0df214da3b1c7610a0a0e3c37485428ec314fc38a85368ebf0c2421e475d85821a323a9c3cd0e9f094421e40d5829a035408d453f8a7e150a340c0db0d011d2e0dc83ec8a7f14fc1fe85450e9614141c7817f0a76180c2a081ef0e9e10ec1d283668e9f06ac34184e68e9b02d40bbc17703c11d2e1fe85450a7e1d4c29c853d06fa0e0c2a4853b04da007408e821703e61b3229fc40f082205fc282854305760ad429d845d0a8110360bf841087fb1d541fe8541081a05fc282853f08ba14ea29fc40d0a7e06a41fe85410e9a147c3a783890766152229fc3fd0a8214fc21d843d074a0c5418282350a860f0c3a786ee8e73053408d43fd857e103c20683110c7e147c3a5817f0a0a034c21c843d03ae0d7c1fe8549029a046c29d80eb0e711d6e15f840e881b10343a647598a761174282440d881a1d5634985428e9f147c1b381ef0a760e3c3658504881b10342a0874f074a1d543abc6950a751d561c783830a0a1d4e0758546881b10343a78753071e1d5412781fe8eab0c4414e475386221d3c20683a50a0a035c1b881e905391d461e182348e9f1d3c2f085408e9f14dc3a685430e9e151c1c2837d0a0a1c542a4474f89920dcc075850507160e3c2a4853b040a07bc359854f07aa112420482968e9b1bbc2a1474b857e104a3a4c0ef0bd11d1e188843c8c0b181414f47458c7607fa3a1c0ad00d9059e0bd81668db3103c1be83890409126e26f86d90936146c1c78385040a16e43a0c2b905591ace15c86b2893703ac2e5838309351cfe24d851a8e7b035c1b646d98b861b6405282f10daa16e236cc5c305e219fc36c473b83fe0a721f3c3e708a51ce61c18546896b05cc25a41eb85361bfc0f586008e6f0ee4365473584fa0b0c1af4733831606341cc807308fe1272398c2ef08591cbe0aa85fa8e47164c391472d864a1aaa395c12f09291ca61ee84508e3f0cc438f472783f203641b64725875610ba391c56f0c011c8612b825b06851c7e15b83588e3b0544281471781a21c5a1e8c3d106ed1c6e07a86cc88c702a423140f5802a036407a47198812109c214845b09390ef60fa83bc8e2f0ec41d385e28e2b05540e5458d8b1a08d2387c27906b516661e383cb0b3208d2253c14d02aa1482066c0cd06d1120605381cc88b70a5411e829686031184253830085d3116c24042d5851601c4174870f05a91c4e0a281ca8e23054c0e7c0a9039d1c3e14582cb05291c360f3840a8e0f10941eb844884231c041b681f508e900be017851b0a320844382c1c703021c1a286c50d04690b4e349851084231414287850705a6147421e81ab09c6144436b8513014a0bc4036834905360d14108832505560aec28542d3884a143c32384e30a22199c2258449026a031419287050556144415c82bb00da144c285801700360b4a382c0a50e0a0d642894705814a1c12385c3b1092d1c262f785128e0f104c2f787058a260ae4288470383de0a5a380c3a706d11bfe14582e105291bf61b186188df7055437cc0ad03a11bde2ab82348deb035c1b446f3835a1102378c48f03ca0dda1c8c37307211bb605680a309ed198633083688dd70bc414a46e5884a1b6a370c2e105da127236dc3d5089100be01786cf8baa1b1c2d646c987121ba2363c0eb0b72172c1ec849b8b0e117606b811583de0db2050c359064a112a040c2b90b7100be36d802f0a6e152c2a0863f0a3e034c07585470c7e147c29e85390dc203a4072853b003a19ec21e81ab09ce02842f4802b0dc900be36d80810b56158c22e85d70c7e14c408a85cf087a06ac27e80eb01d216dc2e4802f07be181c2e041158c7e14c42cd8575029a10f40d584fd01a603a432d811488bb16ac212845d0b9e17c4298844b093611222f8c1a9088511762cd85750c7e1b3c2984189864e180208ec0190de1046e00e80f481031b6c376845d087a10e40d481ab074a02042b5858b0b5e149c27980d301d6169c0748115029a1bac2d44115823a046c014802b020a17a2040c439074a10f40d581a901d61bcc06980e9031217c401786c70102102414b80e503c604540a5802902390456364802b09ae17a415c858e810306340c581050102052c08a86c98d920ae4161856d0b1e15f4231801d08be1b960f8800c8d93135c2d88015001a07c415d857e8d8f10e420786c906be0ff42da86c70ba51b262df86b10b7902061d2811d005200ac040402f814a0bc41a2829504b6079c01745f189f6140437584f8831303a406983a5029a047408d81050d921bd4014802b09ae1b9415c856d0b1e0622040c0810cf6135c2f886e58dca103a37ac4f70a021b5c27a46c981a6053408d8105023a1bd4014802b014a1b2237ac4eb09de1b3e0a680d30d9e03d2379c5350a521394336852b0daf0ae4363466d81d614b4294867d07b2148a22ec42508ba03ac22585a30b4e0c941ec857b087a06ac279867d0b4a0ae41ac445d884a18fc075844b0892117424d85290a5a14bc1ec86b10a460ae433d852b068219fa24dc0e901d61094333818d020e0cac24d82cf095a11f414386d700e5120e292866d0a5d1176212863f0896) (ReplayFast.packedGroup 6 0x6d2025c191009502de0c880b68bfb064406380048b43022c21d4147828e072a2cfc325089901963a2829c80bf017c03280fe8b230c1c2fe4557857614961c48416859b0b342c144d38322031c30c44c986c6186a220c5a308ba15f21f5c363098502062ea80810b850d962e4836109250b3622e85a8855f16cc26485a684cb149c2a5843a84c716ac27e831f0ba9098618f8309063613c2129c2b30c6908c613683f4832306442c8422f83461102116c02501f107f616684d2818303042f441c385be1cb20d9c0cb022906461308263055d03260cf843a81170e9437a4049874a179a023c3f1032206940238049045a08c42ab817f087610f41e6810d02d6066404581e08093000c02480c70d021482024c17f02bd011e0c881b3034a07f42208321019211140e380470092070c34086650a4907f611781a50092011c118822d088a071c1f881c30cca0f32064c365034a08d403d80c9033106ce0fe80c7036508be0d28655087a0c3432141fd84ca098c22885a0836706440d283f10caa10ec1b283cc8323167c06386810a65057e0ce874d036a0592093c2c305720822063c363006902362d487650b7d00d60d9822f011a0684001810d006a031c0c886bf024a094c1e483eb024e06d405a8092824f04340d08035000606440d98253011a04fc2a78092818f06cc0d08003021a00d43d381fd00c2031c070815f024e01dc3d440c7806a031c28381a103fa05040e541fd821a1a2a063c0c703fa1eaa063c70b018d06ce0d9864281b303640fc874e82db07e41b740c7834206cc0868035018e07fc32b816c8f530944048465786c603ac2e544cf8d5e112a063c10d006a0684063416d8a36195c0af408d86c60684046866482bf000c356816d02bd0236267808d0f59133e01a81a100061ab40b68137099e1ea23d8c0d70a2d1ebe2e783af0ba91eb62e480eb0a311eae07585c683fb04340d081930332026401a80030366058c0fe47518a2605542df40c7818e049a046c0030ea204340c88141011a072c2ad408d856a02323d4c10d034206623a8c035021a0684345c0c7024100d60d98034899f026402541ff87961d4201ac0350c8507f609283c9099d02360d9808d03fa190a046c10d03420a840ff829d011a06620ffc10d034207fc12780c70d151e9e0d086648e9f0ebc1b841fd83fa0c7414e46558e9e10ea0d9c1a100f619520cbc1b3032d1e9617782548f47101412584008f430bbc14d479f877e10fa088c1b302211e76037818c8f370ee4219462f856a1dec3b4862e822304440c9479987721e5e210843281ef03dc200479580f606523c3c30d08791d8e1db82f308691d6632686d9855a18be35882048b3b0c2421c418f8516063a14cc1590ec507ae14c81ea831f10240c7454983c61e1a2a1c2330a8510a60bf854884d309743ac425784ae09a216ac42905a9062612d8188844f18bc113445983c61162017c0f3005d008e1c480228b33004436c44838906152e1e185988927167411a420b8022082a102c011040911961da854a87a30a2c2328493093a07941e84793878610ea3c8c5a104691e3e0d683c3087d1bf637e85c88f1b00441564209802208223c5c1ab0f130c8421f46a583521a920b2c1d903b605942a7439d820e0e723c3c1ed03e6178a3b9c4070ee610123c2c2a508a11e0e18382dc8c0b114c228833b813a0cea150c60505411a661c782c30d311e062ac81510a4d1dfe1d78368846f08dc1b74773873e0fba14cc1e703c60a623b7c47308fa1804039842703191d5e00b806c8d3f106c34f44f189e208d23aac2b106221cea337c59d0cdd0e1e1c3820706f5183e15e860e8d2f1a5c2164725883a1c92175c2eb0edd122e1d282df087d116622c848b03f51d2e188872d853a07a41b646c581a2117a351c0d706e118561ef86068a9f02d4057804a8a9b0efc21d454385ae1b143a584508a7f01ac0e64505856a1052264c2b5053d0ed62a183b5067e14fc28284c90a9e0ff615c86b3081e0e141c78204876b0ff429b83b50df215121fec53f0a0a05fc1fe87550a890ff629f850502fe0ff42a684c90a8615243b28540876b150c30a8545076a1bbc29f85050ee60e3c3ab4615876a0ff43b2854c876b14fc28284c90a820ed42a282bf0a9e103c1c2838f040a1acc2a1454f8a9e15141fe854d0a861cb435143b5899214fc28283b50a86152615a8614876b0ed415a8542876b14fc28283b50a9214f61c5840e876b14fc28283fd0a9a05fc29b85390a7a05640a3877f0ee20ed23bfc42f086a0ea420f82f30c01134e0ac83b5876a134a30ac615082a0e14102877a8a7f03ac29f422986fa1df2011c2c304fa08a4011805b00ba1cd41ae82d704991df61ef837a8ef70ad4156453f8a7e151a3bcc2bf0db91dde1d7877585de10d23b9c3fd0a9a0e2c1d785488ee30b8c3b7c41f08611db61da84348ed7028c0364769858219323b2c2ef0ec31a5c21843a987521d823b1c14709a618043b0c41d085d1d661eb83d30c01184e15d86128e170ebc37a460b875e19a229fc3630c1514ee1e584408a3f0f541bb4447874e1c2a211c309053d09be211844684d309bc13443fd8a7615041fe85490a3e10442f683890eb114ee28f86030a85147e29f83fd0a920e2c2a186e9081e14ec15a85410a3e10e4373c2df0cfd147e1d283c70a3e))) (q (q (ReplayFast.packedGroup 6 0xb0c22583250cd616e21dec20f0892112c1e7832506f6049c155820887370f542268257067e0c9404085b905530aa428f42d385a6095c1de802304ae0ef4161868d07350ef622e848b0e2a160c37483b5077a13b42598523035a1d3a259c425031606342bc87db0207040c054847308fa189420543bd8916117437483b5084a062c38a85790856028c3ed81c9028a054c23384b301ae1bd41b6839907791ba622e825709161c542c1842b099213b405187db0f4e068c29146618e2a13ea0ffc1ff0a4517ae18a853a8ad30c1411a403981d2072c22481530071155618284f089930c64328448b84ae0f4c011848b0e7d12c619f80810eb216e2245c48b05a7095c0e3818105a512ae054815c89170f4c245869d04ad122e22e85790ad2122a12dc25b0d55008e1618599004512860e684a1013e0c1c39a44a184fa0e240e581cd0282027c126873487a710c41e984c90e2a11fe20d84d1085d0f4e1e984318a361c542e843d388360e6c28b86db0a290e6e38a87aa872f101420383bf07dd037606e836c870f10f421d83050cdd0d06025813d080909c6173843084d302a42374257838e0a3c03a42398576104a11bc239046d04b6096815c83d70a441b74133887a1e4c3e140c38292197203ac0750ab2030c0994189871e1ba2099c55d0eca1592029c2ef0156014c036411988ce06242508270819f0f2c37b40c380ea15742ac85510aaa04cc08c856104d207ac16f82f105da0b8427486510a6e1094333818d0186156c09880730d921dbc23d85530156033a0f5c5610ab61b241a0411980ea1574099855904d2046417682e101ae141c12b81eb0a6d095e283811905e213a4215825684d301d42b1413380ea15742ac85630aa2155437f82690ac204cc283838b0ab60e1c16f82f109d2194429b8425031a199c2248073073611fa1c3c6e9068319fc2a941338aa204741a082df05e20bb427486510a6e1094333844b089204cc3f44341823a1bfc2aa82950812156c224834109d20e1c29b818d0cce01cc099861d08dd0e1e0d285a08683029433e85eb0da909a613485070aba158c08c82f109d20bb437f842b068207ae0f5855a84d315742b1811905e213a417682df0dfe154408e8269084a14dc0d28660868314dc12bc0470c1907ae2a884250dca112c22482690abe0d041e7838700da006c2a941198dfe15442aa8295081211241eb83d30232095c2a98349015607aa134c2690891046614a84090ab6112c36d82bb064a1fba03ac11900ea17bc2e1841b089207340e586690d6e04bc0548241072e0b9c391448b8836112438987110cd21adc2378241072e0b9c23a4187834a1fc203ac075023317bc2d240838df6169203ac2970bde15bc24584b10b7e01d43f381a3078e13dc3768545084a199c0c681c900e205040418513071610041e7844f0b62031414386e9095615fc067c75708bd020e33d87de80eb12c42df852b0fee13dc37681af030e1f6c289838b0b621ba40e481430afe15bc2c9806d0eae006c2f48473019e11f43db81ef05160dbc03a8119010518961458072896312c40d687f88963176c295448b8bde0a5c25885bf09161894295448b8b7e1fdc37680db03920524289838b0b621ba42bf81ef09160a6a3fbc5bf00fe1fdc2a284250ffa1fec28947fd81b615bc2c9838b0b621ba42bf87b703de0a2c1b783bb0e651fee22e87df8afe0e2437485b0896317bc2c987f90fbe15140e6842501520634383844b059e119c25882868ff31bb40e647df80fe176c3ef410f8786043c09147ed83ea0a6a3f2c43d0fca10ea14bc5ef0b8108f60f381e3052e15aa060c23d0fd901560e581cd00aa04b406047df8fbe13da3fbc1a5087a1b8432a86f88dc315342df447f88fe1b823fac68109c91fce276861309e915de0fc829a833315dc20d870c80fb064c03e819884d7095c1958495097a09ac23346af8d5e1aaa221c1ad088501f604c807c8fe310f432a843b061a0efc2c6448b89160dc2154c20305511fbe335855e80a7014c1a447c186121f023f1c7e303951fb61208370868f01541a347eb83f20db23f4c39b03111ae60f785228d6b0c2435a40358a5a00d435c46f3863e1bca1a3c057068d1f9e0d686248fcb0efc37c479186421e423f1c1490a551f86210840a8fbb1f742a247df8a561f7606384c28fb705240e44631883618c23ecc0db0a551af614086bc8faf119429884d309f91f5629883c90782124a3e9c33708a11f463e184fc8f9f068c21d474589c61d1428147cd8df210f23e5c385071e08123e4c3970e551f1e2af83630c191e261e587888f8b0f0c24943eb87d616f23e1c30d0642124a3e0c31b04690d0e184879084e309c41a147bf87ba08d23dec43d0caa0c2424947bb8d92146c2c3845d0b591ee62c4838f0a391ede38185a48f6b169418c84f28f67171418c85008f5310f41e1830d0b191e9e2c3874f8c4a148a3a2c30d0e5b0f0c28646f9861a08d232dc65b0de91afe0a886f88d6b0c6c37b468b86120192338c31100c919960d685fe8caf036c06b85028bbb1c2c2e94191832217720afc19102bd031e0c880c6806b064401a462d832218b20ffc19103fd05960c881648a9f06442a741678322059a243c191090d08d60c8823480c30644030464583221912321c1910d69058e0c881628c37064433841b58322) (ReplayFast.packedGroup 6 0x11e20f827080730414333402f826a1122010c0ef01da17a2002c005052e011c0028039004200bc15e83870b9e1a1c27e85db0a62134c232842505a218d42db4047800a008414780390856011c3438262808f001414b8005008e1a1c27e4047805e008415e8039000a06b429885db0b9e0c94047860e804300142d582690b9e00e4017825704fa008427e8319088614c42db82b706be0d5c04f832d039219bc0234021800a09a42e7802f04ae09f401c81c700fe028c0c181c9010605040108531078e101c1c6837f0f59008613e81c70fb6011c28c866f00420c1405e4083856e16da023c1410292101c1c68518807300142ea859b0c6600e430581cd039602a40964005808e00bc0c48004808f011c04140558f8210f2023c02f058204ac002c02f00aa0014364877b0406081c02385170a3e1452023c02f000a01543bd8207008e1b2416081c70302141410c829d063e040c3d54005805e015416081c70302149400284ce80ab00bc04186c900a900160238005005e008c3a3805589620992023c1c7005e011c0c08238808f011c2118511005e011c12782c101ae070c35b4047805e008c218847f0e2a16d2002c02f008e06242f7802f008e0aec20780050a2600bc1c487150b7d011e2318005805e0b0c0958047005e0b0c002805500461ec43a585a8808f00bc161804702570e3c2074047800a011c0d68103089a0732081c3f102aa17ec33040a18d0e13ca002c12b01420014081412b838e182c09581b1005e0b0c25086af0b6904ae01782c30c6604ac0d086870d5e13d2095c6af0a51040e017802307a5028602a85ad01421a1c27981a10c66149a050c0550b5a182c2d4802f038e12840d840478e2a1c740e5402f805e011c12081030256028414b412b820600bc02381c70b5601d413483870b9d040e01780470206090414b82b10ce1040e01785850b36011c0e385ab00ea09a4081846d08ca10940c581af0a6206b427e80a300da072400d812b02b906be232833f0b5616142cd85750856044c08381af00fe036c0f7870305360a2c1b783bb060111b601780470b5616140d18531077b036c08a4103805e16ac2c2859b008e00741de8465084a01b405184fd031606340d681030a610ef60d2876b09f902861588311053a02843aa42d18db61722120c5b7005f00bc2458463005e0904023402f805e011c0e3808300aa01d419f82b90dde0e2c3e585a90cea1a04343852709e61ed40d685eb0f1e1632041c0550b4500be0178047038e020c168846d00e90b4615c80550ce2143a132c0550a1d020e01781c708da020c127c1c700e9030e15a86b1093d020e023808307e200bc15c81270cea015433880470956030c23284250b16035c37a86d30cce06341b6839905a203142a440c3803a10ac02a80c30a4e068c1324083805e093c041427384061dea041c48b077a09a4041424f805e071c0c086928143093c21f402f808e09cc2328511096600bc0e680ad0dda1f9c3f1402f867e01542128273014210ac34387b5005e0732259c4b3099f133c38a8510899f17bc2df44b380aa1094259850f01430afc18880a0896712c418882bf084a0282258c715077912ae02a857a877b01542d4427384e609041de828f030e1fe21dec57d0b6a0ef4288427380aa09cc2bd449f840a1dea236c1810c050ef60aa82cb803a1a6a139c1c70a1e01d400e84c90ed613ca120c2bf0ce104be33486b704820b2c3e44047808e0a5c02385d50b0a15d42db812f0b560ac4357412f825e0ef212dc46d093e09ca023c25b008e108e2f785c2808f096c21184ab0a36001615f800508ca109426785b8800b137c34384ff0962174402380048957096c21181c701e61b7415a85b884b7108c12d848b856a1e3436f877a84b7096c21184630a2211e430585b488f30afc29e44638bde16c212dc25b0071113605184e2884701542d6842300aa143c0e380750c1616a41c5844b8dde168a211c0550b1600e6075803883db07b439e43bd883609a435b82e705f211240e587250e550a8e21182a30c761cb42f040a1839a027c050403988361c54392803887370e1420743758ef61f2c2074325884619bc2f0426980aa0c94232859b039a1094051818d0e0e112c167847904d10c96343805509fa134c2ed853085a714e4212870c805f027c01741198e42046206ec1f301b909ae12e826a84cb09942d64133835a04ca0c3c653030d0a461288744842706b43c4410f8346043a093c1270b31056617c83b7085904be20d87610a7e102c224829106ea084a02ac257025e0b4c02a838b0dde056419281ef05360b7c21c83a5078e0dbc06d852882b3095c169805507161bbc0ac869d0af905660f7836d0b1e15b406f80d101de117c2f48463003601b202ac2d304ae056402a83250dde0e3c1c28580864b095c2be82c30d1a16ca02ac25705a6015415c86ef05531f2c156405583de163c2b6836d01be01520acc25705a6056419282b90dde0e3c2c183d50b3e0aa2192c25705a615f41c7863882b30dcc12b820f03de08143a085b50b1e15b40e5836d02b203b406f8748825f095c19284b105a60c941c582570dde0b4c1f880f30836163c31981cb039a112409784aa864b0c942e8841b04ae16d415c84ce864b095c305839b0b960c9420487030b0e0b0c346432585a60e1412b83bd0b0e)) (q (ReplayFast.packedGroup 6 0x1d40f8867f0d060b7c03c84e883e315841c5840f0572157415a85590aca0746177867e839715842f681cb0aa607442ad41cb8a0e15841c481ca83a3180c2ac845d0a0d033e1e180ce839f0a9410441cd8d9215820e5c40f0396154c2ad82b508ba15620e5c40f0576156a03ac0750acd06c63bd855a834b10741d5842c832f0a0420240b18342153c08581968153001402885ae81430ad4104409b856a0a72033c05100ca02c404d80a10a1e1c2433282bf00ce0a8a050c0b10136019405080a3038e118c15f80a90ce1028602880a101db06b410987a90875026e07680b10136071c0c086030a2103b60d281b108ca03b405881cb0a7a01440e680ad0119072e0d88465034a02c404d82bf0a7a03b62dc85b50b1e15b407641b1813602c40d882bf034a118a0d8c1a50162026c0d88463038e02a415041b180ce01940d280c70971069605880a3013506461548504813701442d180b100a217bc0e3809b0b4905461e587c4829f0e640628131000103b62108255031a072c0fe842e81630a5c028819080cb0194382851881470ad41ba406b8a9a1ef2032c06500d602c405186870d7e1392051c7f501460542058c06b01621204032805109e613ec1c5840f056a13d2058c051016203b42d4875b0b7d03b6028814f01da023429e414f829e1da434e85a4829f08140a785a50ef616c20a7c75b0d66168a058c38b0f9616a43bd85b4811b07c42d2406b80ca014427e84810349019602881b100d602342938503063e0194294408d8362023418f80490871019615a818900c9023602881b100d6162c2b5808d015a1afc0e485a30b52053c36481270af6169c3ab8020811b014403f81c70f6a169421c8651011a168a035c1b10a6201ac2e0805100fe10ac13181c70d7e02c42e7406b80a216ac03f842b04c6071c329806b0b6d06c62f78051038e06c410181cf00a2086c2d6853303a2170a10dc051013e0704293852b06261b5c29442038baa070429841d18eb60e2c0e1c6810ba106c602881c70362070c0e781518406086c295815103a1086e3ad82bf0f960ab42ed8528840701440e3878103a1070e0d88051038e070c0e7c50f0ef2144a0e1c0510386149c29784790a55070e02881c3039e169420781f1856a16c20e7c0510eb6112a0e1c38b0ba207061dc85e6836301440d2c5c1032316ac2db82b10c45063e06f86c4830711dc02541758a96120c1df852e828f1e8c11a4051800a01440a385ef0b89051e00280510b76014400285d70572071c34986ef055206020a1c0eb0a1501463438050826b0a0424c41338d2a1612081c3a10925020e0438243086501ae046843880a301ac0e38051010613f427a85ef09ee026e081809980221aca041c08308c604cc16f80830136071c04c85ef0cfe15fa099c0830136071c2f785b108720e9421e81ad013214ac342857e813704cc29886bf0b81020e0e3864b063213240d68439074a02342db80a90a521a142be405180d6071c09a805109d613bc27d84f5013213b4041812709ee13e40d8874280a304d403581c701360144190830d028616d411a83dd0e520cec229414385be071c04d8099028619fc2c1414381320c341908143046a0f741df872908a60ce42f281c1050a04dc2014143834a10ec1df819080a3071c035813501360a3c21e8651035a0ed40a3858f047a16c405687430dfe0724028852902861dbc0aec2ed0fd9051e0358651026a0ed421e81ad038e026c04c80790b0616fc2b985970a5e02b43a186ff03921d5c02881430bd21dbc23980c508b611f40c7413580d6071c27e809b0b9e04d40a3830d02ba069421b85b7038e08d41ee872908a60ce42f281c1026e100c2008285043608741564147838e02c62db80798ca210e409a83bf046a1f4c19b82dd07c6115403c81c081370c642648439011a16d418c8439099204d41df809b046a02c4197817503820f8c228408d8cb20cc4046809508a204f40e0409b863210e409a83bf046a0cbc2fb8450811b1964198871f0bca11441ad83fb0119026615d81890db90236125825e810713d419887290d2a0e9421c83150aa901ae035842309be071c2dc81030ba901ae041806b01360a3c2f7856f0b26118c09380990119049e358837d07be1e141bd409b838e03b404d869305720e6c0c041038d260ff40c040ed824e08a2035c1c700d602a42f785bd08c603ac0c4851281530b0c2078413071e0602035c28f00d602a404685ef0ade164c04c40a9840a1acc04dc58f0ada16d404cc147013501ae1f8806b0bde15fc2de856f0b2606c403680ed01de02a426b81f1020501ae10286b3013202a419f83f100d6163c2b6857d0b6600840f880ef02070a6c17c825b042d026610286b30b1e15b42be81c30b65020e0818083013216dc19882b70555020e2ba85cf028e020a04cc5b709fa18540e38331039e027c0c18099066216443df8606839f166c2ba85850b92070e03681b18036005c01041af8712104204cc1af0662137404c41af8bde06bc2e040b789260f0429840998c0e0f7409e81c1016e02640c18783092506be32c85b683070c5c387415d887a10ec186866e826b0f141908438825b10ec1cf8234820b0e8c09d83ec8107011c2cd808282071d942e040bd8882144204dc04701070ea404186010532073a047c45505b6026a041c2f90ed9) (ReplayFast.packedGroup 6 0x434063807c8007000c0b4421f8006087a044c003011102c600180b08423000c2fe41b580060b420afc00302bd060e001862c82cb000c0b24167800610a20b1c0030a9d051e00181668273000c24340618006018207ec0030c89038e00181628133000c09c404b8006186a021c00303690106001804a80770ebc2d4401187c606e422b400f85fa1a5a001c00309ba003c07980fd0c1a05fc209800f09ba000c07980fd0c1a05fc04c84c3028e038c1c784a504da094c0218041002211141ea83f5074a0ebc1d984c1098e03240e286a48023000c0088003001e03cc07e860d028e00ec1d283af0766130431084c68077000c25b803b001e1374071838f0132130c2528231028d00ee001800f09ba038c1c784a50076010c020861101320b140c183cf0fa6128c34a8003001e03cc07e860d028e0ebc1d984c10432131a071c00f01c6003c07980030421094e00780f30006137412f80e30421003e001800f002312e426e80110ef5003e00184b90076010c0208611095e026426e81830022003c100845d094a0aec314822307120a220a3c14709b5008e1b98022820b0dcc082400984a60022093c12700110b761b9839685b71a3400442d18ce60022159c6e300110abe35e800885530dcc2a142a58efa0022151c75d00110a8631b8008853f1d9c00442298452002214cc6b100110a5e1ec8008840f081c004427787c2002213ac3e9001109c61f2800884d70f6c004426986c60022132c3790011098e1c0800884bf0e14004425b86e60e4a12bc3830011093e1bf8008844f0dcc1f6422587be002210ec3610011082e1b9820a840b0dcc10241e986fa00220c1c003030607a4108c60d01fb000c10840e3801e13740bf80ff02d603f400180e283d313540c184c5013207a4112821d0999089626e803b0022003c1c782bb044d08760f484db09ba060c262817f0006180c25f81ef001e1a541b683b30196185c26340998306131426e84d50132138400284cb02fe1a4a108c00500ce12da0c1c211099a135426e801105760ab20a3c0030306051c306800509c107a60218041007607a410e861083d3093c27080050996060c26284dd0022003c12b84d906fa117439e84cd03d209dc1124257849e138400284cb030603ac262424f828e131400884dd048308a407580088423000c108821d89ba00443bd84d48423117425f4147800603cc0a3818389ba0e2c007817f0c11051e033860c824b05fc20c409981321372088c3bf0871023e0ee81db02d60612034c1b7011e18aa011c13d07dd00262e480090a2a0874034855e801304442e5818301e600242de81250b4e11740118580824b03cc00485bd0046030c2d94111801216f4088855f00a208742d380f30ef1044608880090b7a1a6401185c7058614542098125028e06a410c85690879051e17d852c824b0c5432a81d704e9044600485bd040a1d042d94069801216f40bf86930b6500d615982aa801300242e582110b92051c01a817f00d100262e48111042205fc28a800909f206ac2d0400980120b7c01a85c7014a04943448580824b029400482df024a1b542d9421983521e4a088c009006a171c2af80510b4e0c7c08884f88423084427c80a500120b7c01a85c70b921a2410c42118422172c00482df063e169c2e4867f0433160411c85b284231d942d385c90c0616ca0c9c4210d1d060e07980698b8e0ebc0c1400980d2172400482ae828f051c2af40098b921bfc0c980350b8e16cc15d858104da16542b881ef06da0d9c10b80090e2d064e2e480350b8e16542b881930b4e01442af84130dfe05fc28a811d01d211bc06b8210832701a414f41838dea145204dc18f092d01a604d806882d307840ed81710369026e2e485b301360ad420782ad043208120a3c0350b8e1bec10e413b833e10f2088c72f043900d62e480350b021b242d94035849e145401a867d09f100d62e480350abe04442e581ab04ae1f92088c13b0b4e04443d28546827718bc2d9411189b200d42af813b028e093c28a81110b02081422e85a704b61dec2d94147833a051c05a854f036a09020a3c1db028e0782088c0350abe1364127813b032606d40ce818302d2076412d83890221096e127818484af0f143c54183806a157c26c824f0276064c0da819d0305064e0ce84d9007e05f405a828103c2190c0c283890ee5051e0be81b4827713e412785150cfa16cc2c086c90b9104463ca8193022204ec0a3421f871a05e40ec81e101fe025402d821f0681093e2e480350be6157a092c2bb0b6502262a780b10216022409241ed835610ea01ac035090213e201ac24f0b9200142e681f10a2a00d429681490ed20b2c2c040358cca172c01a85470842172400285cd03e214543b4858100fe16542b880d703da0da412a82e30e6500d600285cd049e194c2e581f10a2a035c1b483b90069093e02885a681570cac25e832704d6125417983490156119a125c0e90bd1090e17e879a848305a40ec423f85e21a42097c41b0d5604bc224421d800a019c2e6421b814a01b2101c0750ac507f6368866683e303cc03340cf819e14820e6c0db06e1072e02880670b5e16ec2eb80a30a3903d60a482cb00a2036c37a836d01ea08fc073845880f31094224407580ea06040e5407580ea154c0e6855a80eb156c2b0838b081e0ad415c85590aba)))) (q (q (q (ReplayFast.packedGroup 6 0x8e6298808b02fe14a411c86030a461a0c293408b8502022c1bd838c850314c4140853301160dec28182a10a4e14a414b829d88ba148a045c531053a14c42098531011605fc075850285030e5c14084130a610e5e298829d851214a2140c531011605fc14086570efd091e14e873b048e0cb2140c5310a5e14a4144840f0a62022c2948289024a140c0f48389040a148c29485310ef61174293408b8a6214841ad80050a4e14d4134840f011614bc0f48389040a0a04294408b811614841b5850307271c2c299408b8a420d6c293836b0a06022c150438d8116140a0a5c43d0caa052c21d43878116140c29883a506d614840bf8411071e148c34a8527014614a21bdc53101ea14841b5c00503e214d201cc25905b500ae01580290071008e2028407073e008a049c2b101250d2e15f843c864709f41ff40f98336000c0b586a50086016c07c408d80660232179c20f058a07242dd42c58a3a1ee4206410d821a10ea153c30d0f210a8615c843885030c2414482a683fb0c3c0fe424d860a0b442c64137826e0f9a124c38d02f20932119c04d0041061e1e282d10871060e1c78259082d05f60c181de82970f341198322822f0adc19740e381c6100a069c0b301760102049c309054d0226140817f0a1e03ac150817d0b5e022404985ad084a15ac12a82f705c602c6179837b0bbd024e04986410a4d024e0448093050205fc28780d302fa16bc2b5801d0cce19740a5811706ba07cc1b54089850205fc2878541054202242d6818709e602ae052867b0127168c14b857a81130a840be85af0a8218cc34f852709e605cc0d38093096a0224058807b0491024e2a08281054205f42d786330a4e05fc287869f09e6069c20d83f10ad6075404982df0d5611240d280e901550a860f4833b081d0a0615980eb0be6143a0bec5f30a1e05f40e7c0eb044905f615080fd02fa0e4c20282810f460e1c208840f06960b1411487d3039e1ca42c642a18be6143c07582a087270e2c28780eb03d10e1e1c3845501fa02ec141833b00490e1e18485a2869705fc075850e86770a242d1424987920f042c64221871a0d2a103c19b0006076405d8042840309f412782b7040e0cec110832d0492080219dc0bb01660cea0fdc491095900c60fd848d06bd001e003823b00610e161878234829309a4207409b8292026a01cc149007102ae0a480aa8497052412543838292111a1c0c1490bc500860a4802086ff05241e8415b8292056a1bec1490edd0dee0a4873286f3052438c437782921802115c14904550dd60a4846086e7052423a436f829212721b1c14908cd0d860a4846e86bf052424b435d82921b320ebc1d70659024e04984b50066010a1adc0510a410d6613f80bb00490d5e0dd831108ad088610382b704410d5613c8301065d0d4e14180fc80c70cc4031832e86a30c24394434f85a20d0a1a6c28908250d2e13e840686870c1411a4341857210f219fc32f065a025c05d833b8082012c13b8404866b0ecc34240bf867e02fa191c33f06450b1619f82c4850b0cfc142402586ba0092199c35b00490cc61ac8024865f0d5c012432d86be009205dc0bb004902ce059802486570cb40124307860e0092182c30500490c0e1818024864b0d4c01242b18562009215bc2b700490c861a8802484f709ec01242838506009218cc355004909fe13f802484fb09f40124317869e009218ac34d00490c4e199802486230cd4012430f865e0092184c331004909e613c802486030c3c01242ed862e0092168c31500490b0e1898024857f0c6401242bd8696009215cc31100490a2615c802484d30afc01240b98172009212ec2bd004905260a4826909110966161802482d307c40c0414f8a6214bc29387690a45052612c825d06ed028615180a1081d043632a843d07860d0a070c1890ab5019615a855a806f158c3408074804b0fac01280eb0a25009601284f700ca00dc2a2842105a2157417681130ade17040bf81490b4a0bf42bb818b029e187a01bc5c105da0b442ae819b098605a401280e102d6043401b805905a21574176819b02d6059e0bf81e0804b0bb403f8025051103ee0c58101027d0096176816706020b442ae82ed034e05ac09080330b8205fc07d80f9071e0092180c065084204040c542ed8a56070403242e984ae1052168c00503e217120fec22508a100e601c81fc85970f5c35440f185d203c2144c7dd09ed059e07084c280cb01942e0408d80860652032c0650b4a01442e180650b4a02342bf81670a2616c40e4c0eb052d059e0c485b0811b15740f7808d05be0a6a046c1ef087a06a43ec836c80cb170c032808d0a2600140b3855c8293180c2d8408d811a1f0432d408d800a157410c852b011a087207ac17f053d0236002855d0d0216fc07585f30a2501962e185c500ca023402a855d01ea019a02ac1a90432015207ac6650dda19ec2bf408d8cca0b043b4840f071e144c37a83a5087606a42ae86ed0ea20722032c5c50b8614ac046855d00ca052407a82a2811b0a2404680db0596144c0b3c1670b610b2e07582a1054616fc39c857e811b0a3c0e9808d08250a262b78593087610f43e08309073e1b842298605014603f4289804d029a1c6a0a4c57f02920b2a12fc0f302fe158400280670ba506460bf85b5056a0642129c0eb0a2d05a60b586ac80fb) (ReplayFast.packedGroup 6 0x6ac06d843f074a008a04fc7650089022e10883b480bf004c0bf86c90a210116093804505121b62022c05f008a02f202fc04501861444075826905310116009809b07e20e2c0bf8075029202a2011c1eb0815004e056801307e2022c03a80230c6601141b584650d420fc4045807500be0224301812509e901161f8808b00ea011400980ad0c660e340f0809f0cf60fc4045807500be0224301851107e2022c03a8013015a008c319838d03c204940ec8095017e016c1c580fe824b0fc404580750566011400980ad004618cc1c6805f0112180c10781a703c207640b1813d01d60824288405f8026008c0e8804480470fc4045807500be10441c58045002607bc22e83bd004605d427140ad88220fc40458075015a180c171809b008a0e2c22e851c815b026c2dd4045835e011202fc2e10111008e1f8808b00ea0e340d382808027008c00982a5008b0acc2f681428047104c1f8808b00ea004c13482e308ba004c14485ed0a21004e0568013032e0fc404580750112180c28883f1011601d4159809b071604940bc82c10c920dec02f8023008a0b720cbc3f1011601d4009808902d3180c2dc4013815a004c2f6851a802702b41f8808b00ea0ea400985ed077a142a009c3f1011601d41c4855700260fc404580750aae149410785110fe606ac10f4013814a01b400986090a2102b607582b28117026c002808b015102860f7817481370fc404d8075032e028412082290a1e02b40b4867b03d109061f8809b00a201d2050c24101410a162ce81c9046909061f8809b00ea03ac033416987e2026c03a838902d21042114c3f1013607c403a41cf8dea019a0cbc1970136073c079818083d301442bd41cf87e2026c0338074832f104c17083f1013601d4028833a824f0964326409b824e026c2fa83890822026c093817f055e144204dc1cf08a606ec07e804b032e026c1418405071607a409381428137114c07e81bb0096065c093809b0a1605fc104c38b0509026e22980fd0376012c07980eb013608a20cbc389032d049e10783670412090409343678be6026a093c5f30a21026e3178089024e026c3dd83bd0751049e1f882af01d60a5c09342af8d92142a04dc45d03de14241b6836707560edc023809a845308a4157820885b70a5c2da41df856a0c9c07582da8047008c0ef432783da145a0fcc1f9064d0f061a286b487770d1411a42a584b21492045c62f0b75015602a808a82e705cc045407b80f6022a089c113054900de089803684c3098404540e381c6022a1dcc53b0115081e103808a821b043404540f981f2022a03ec07d0115086610c808a811f023c04540038006022a1d4c641011505460a8808a81db03b4045422f845e022a109c2130115043e087808a87471bcc04540c7818e022a1d0c6a5011504e609c808a873717c4045435b8d76022a1a7c679011500ce019808a82c3058404543458786022a08fc11f01150ab608983cc835b06b4045416b82d6022a12fc3cb0115048e091808a825304a404542558792022a113c3c70115068e0d1808a82df05bc045417182e2022a0d3c1a7011506860d0808a83db057c2e74191827a089a0afc15f0ac207c412a415f8322057c1a7825f030603d410285b505120ab20bac2fd0535057e12f84fb02be0d342da415f82be17440d581ed0f0e05d406d834482bf057c23287a50321057e12f815e869f1a0c2c181898b6a062412982968693111412a80db068a0e5c28b434581e60d6c1c78583022a06460c882e28217042c04541218242022a174c7b30c8d0b9615882ac808b00fc02280be859f0d3c21c42c5878e01240454187830e08d211dc2c50acd066e1bb82e500e20212003c0a500da021c04283450692013c003823b059e0ba20b9c17303360772171c0890b5109ae34f80b08423084404542558ba6001403a40b184aa0b8c058408d84d6124a03dc19b01720c1c03d808d012102c620d80b104a9049e2c18229024e08221cbc0eb03690a1620287a300bf017c1424393803a07bc10b438d82e6022a1bdc31b0d4d0dbe31f808a86d7066c04542e988d60dba154c3a5076606a63e7808a829713f40bf83f1032613fc07a836b0a02104c1bd84f50c0606a421d843d0caa052c1e182a909e106a60d482e8870f0e941d9843b06ff06a4045437b851213d21b5c4250db603d2193c1ef03ea0dfa170c2690825098621e821904c109be193826e85270b84149435b8a2e097c20842e98d02022a01bc037011616ac2ac808905771a042d44037811617fc0d58036854b08743a9843a853b05d421f405787ee015c1fa42818172078202bc05702b508e600880d30665072618d843882cb09f4197414f85820ba2045c53103920d6c0b2852f0472140c092808b029e14cc29482bb0d721e8211cc1650a5e14c40e485290d920a720e4c5270a5214c40b2862f0a5d0596045814f0a6614c40b28503039214843bb852702fe180c29441c986d6140c0b2c393029f0594290835b06d6149c2818239029e129c2fd81c884730594290836b0a060d6c293801d0ed60726272831f070e10e2050c1e901420a920b2c531011608e427281ab039205fc07a81650e9a03f429a85290c2617b4291852f04da17e433141c9847213940d585290a060724291845d050107260e48530850317fc29342398a62022c11c866d0a05)) (q (ReplayFast.packedGroup 6 0x94a0a9c2cd064d052e1b7805080070dac001406b802601aa09ac17b0269051600987d4822f004c33740e785c60142033c01302bd01460738558802f0b8413481d6800f001406180670bde005c02880e705420e943658006822b16140098582802f17bc08b80050186019c079805101ce071c08a8017000a030c033870b0b9d020e17f8082802f071c00b41178baa001400985d10186019c37d81c7000a030c03380f300a2045407340a7861e030a003c05101ce001c053859c822b060417040a7874a00140e780c2800f001c11a825f0391001e08b811508ca00dc1a282a1000a030c03380a7072a17ec0aa8153028a001c0a3c575002615ca003c00705ea066a08bc1a3022e08d41a281a8822f0c6c1dc41158746084c1dd4109814a021a07ec05101cd03b607680c281f7068401b40e781ce16ac00982ba81db042c32740e7800a030c2d580130b52019c0aa870b0b5a03b42fd803681c7108438640b98612030a01ec5cf007a030c14180e3080e096c11240b7875a0e72049c2b70656009203dc03704221192039c30d006d012e1858036809305fc0be4027831606340848071029500460098017071a0a0c02e85d50022030c20d831902e611942db831301f60102008c01700260d5c01382790506010407e8011061e1b0c2494027802e0d5c0258403074a009c0db846500e601242f382548093004c02480b680e7004c02e85d5061e08e416f8796804f005c1ab804b08060e940098457061e009c24985e706b5009e009801706ae012c201805d0baa070412a40178026158c0ab80c300a216ac00b802700e6004c1a882b106aa124a039c0130b6d009e009815701860c242db40178026055c0618563061e005c02885ab060609740b240178026055c06181fd001a16ac10280930b6d0036009858503de0b24009805d0baa15d41de80510ac605d401b80b900f60c1c0d38465084206340c5806f00e60314048847b08be009c0c780170019017600980e7060a01741cd81470b56036c08b81150b09045e00980e7060a09f408b85b682b7004c203840304b609da08bc32b022d051e02e80e705420e9418285e70735039e073805d80ba030c009815681cf061c0a380e7006d051e15f81ab0f3d039e0c383bf01ce0324232413782f20882073c187077e0a8400985ab0aea0e5421c821901b604542c2827d0fd60b541b681f50b6e0e04100824901ce1462088c2b90499017602e8137078a0e140a3811104720d4c22a4147826e0f1402e8342826f017416741118222004c2b1411180a2017400982c5050a16aa02ec3dd08a20efc15083dd06a2004c188815b0cee100c09b81470082017408882bd043a082c12d863d0445056e1df83150871055e0028562829f14640a6c013064d052e1158484819f10f418280cf0875050e1a58036827b0e6400041278df200da08ec37f015b08640568343087904360b5837f03c103562dc86130b0d030e2eb811d0b5e030c15a85ba8187175c06181c701aa03cc36e40d58396030e08e85af0ace175c209817f0a3a035406185d881ab159c2eb80d5021904960d380368187030c2eb411d8bae01442b3811d006e04943b285d905e606ac21d8589087a0e9415386850689049608e803700a2159c09282e90bb1049602885d70ace004c2e9812502fe060c2c483af0d2904962eb80130ba61c2c28e404582fe011208ec0510ace175c09285d905e6047422e8588824b175c00985d3001f0ebc007411d8ace175c00985d304760e1c34a40c7818e00da086c37f021903d6161803681ab004c2e982f301aa1622061c0130bb902c605c8036815b0b441dc40a9842200da04fc13903b900de01b84fc81170dac0ca40698596056c1fc405f870e0da201bc0a900be104412b84ed006e027c279403780be053c276803709c6017c22e84f30c0613d202fc03709c602a402f84f3054613b400984fb09d60604045826d003a085c034869a811700dc27182a309da007400984fb09d6022c27f83af0d361a8c034c15700d1017e02f80a9806e03ac271405f80be027e01b845d09c5026e1bf8260811700dc271801309f609a415c868b0116053432e408b869e0d1412f84f080d307cc1ae4037806e05fc0344037806e01a6274800503e2140201bc01309f6052c2738037008a060c276801309f60ecc170869509e501160b58206806f004c27d814b09ce197c01b84ff033e03d41c3804500d21402022c01309f613b41368662806f004c27d877709e6028c27a4023865a0ccc19582c6802b0ac4181873a802701141f880130bde01d2009c09b002618bc2dd8015002600dc011831f0735008e04580230025022e0228015006e004c317807f0ada02c404540378c660054009828f038e00dc011c62f0b71005600980150ed2004c3178023008a022633e857c802b004c31784f48027008c1f882e3002a004c22e80eb00bf13b414b84f480270fc417180450eca004c02f8089019205fc0544089874a0224009817f013e02a63dd85b8813f017c0ce83c5077e1f32044c3f105c61dd4022405f88ca0fc4022802305c60054074811d0dfe08f41b083630c3a0de4039818c802b0fc41718045014a0bc4011829500da005400c80e503ce092a011c05f002605fc011808901861442011c01302fe011402f850b013e146c33f86830e060b7c27184090736) (ReplayFast.packedGroup 6 0x5e40ce81a303ba06e404b81a0806b001c007803500e608041f88115028e037410d801b004101ce0078007006a06ac100806787e2004c035811501b616ac070867e806b080400980670b6e0194020803480cf0fc40a380130b5616dc0ae86ff00ca010406181b9079e05e40b98465009a03bc05b837680cb065c0e44063887610f40398116809302fc0db4041830e05f408b8135008100f63e8843c806307bc0af80670705002e1b680310016189a012c129006608b200bc25f03f900460d6843b052210f2007c007001e004400b802506fe017434081ec804b05dc0b9803c802f001c007801706fe0174012801105c20d3420982590179005e0038011002e00f601e81b6802f001c0078173017600440f08171002e0174012c51905f6173a00bc011001e017421e801703290046007805d002207b4340800f023a001a00bc0250875004600880170371009632a8062802f029c032800f002206dc0488185000e003c0db80a70352072c02e8049007200940bd823500820b4413d80170179024621e82d102590196007800700220dfc21e81b903520c5c04f4063873e0ab2008c011000e003c02e81d302260174024c68102a90046003800f03a602b2007c011000e003c2ea817f069a16e201ec1db03b202cc04c4011802201240dc4011801e001c024803d02f205cc2db8465007a10842ba8063002216ac17e818b0c3e05643cc80c502620eac0134063809a011c15880f500c5011e21085750b56062c023815902620df201ec1b902f21194210817f069a07a4032803d0486168a01ec17302fe0d3401e406582fe05cc0bb834d030607a409285a3077a15f2024c0b9000e003c03280490b6d019e0c7836c809306a40bf8049064a104a032c00700ca003c05c85b700ce07a40c185a3066a15f2032c00702e602e4007803d8b6e07a40bf81830b4605dc2be81ef02ea0492012c1a7036d003e00780250271004606785b6801f009428c85d5001e03341d283af0f5e03ac003838d0022058c12e8091035e00f40b94011800e0e340b18065080600f40b98011035d033637a8518804b003c01280cf0b71009600780cd004a033c28840258e6e004c385802503be16d2012c00702921c2c37a83b70756051c0098391023e119407280e90842009a007c0cd030217542d58519000e003c2e7845d0b0a09f42db80b9056e0cbc09d8024830303340c081898b5a1b1c28d41818026001c0c4850f09a20bf43cb8511030211920c4c0130e16054e0c4815281b307042ea40cd819a036409cc5190e6e175206cc0cd0026070c0e080cd819a001c058812501b20614047819b03c1036600380b1024a03d41348331065a06a409c81e3039d033600381250162036406686cf0a3504ce14b85b881b3004c1c686c0819b033419385cf02a603ac16d40cd800e02c409281d708ca0ebc06680b901b20adc0e840d981b21e5c16f8331051204ca066c3af000e02c409281d708ca033406cc6f50a1d03361d787970a2215b417382f901ae03640668701070103ee13e81eb044101de07d807684031a0419341fd868a14320f9c30503fd001e003805083e31464076c68102990146028856280ef03b403b80408347068c0e4418382fe060a0f5c103065d019613e824f00ca040c19f41d186b207320c0c0b90301047e1b5811f03a2075a0f4c17f05c1079e05a80af01da01020cdc19b0271078e07a827b04fe1cea0ebc179037207740d4813883a305ec069411f82f206da07cc37f01f2047c16c41cf82e607720e6c1730371068605a804082c307640ed816101a505de05d8176832b030c15e841280ef068407d80770329072e05c81b883631c943b1837306ee12a419483468277034c0cb813a82070944009810300ba004c2ea83030b560e9416f8696830305e40dc413b862e04ec069412b802604aa0b9c19b032e010209dc173035d04ae2c283930a31036e00985ab03de089c06d83a506e1038616f82f1035610fa067c2b101720aaa044c13b011101d6182813b02ad00de019803680cb093c19140518f8e0194028812b0a0e01d4044870b0ac9014610280cf03620142032c0cf00ca0142044c0cf00a2072c28380eb054601d40c082e10c06022417d81ad01c1072e06780510146156a070c0cf00a210f41e0843a819f033c283845d0aa6038412c86dc81c3033c28380e100ea0ebc2b283b3074a11742a886ff0706073437883f3047e072a0e6c553052e156a070c0cf0dea141a067c07501c2154c0f781cd0aa2073c0e883af0aca0aa40678537035a0db40c782d50705074607086950aa5073e070855300ea1ddc2b281cf0dce10f20e6c3b30399073e34181ac839706b421d4191818606440dc41c982e606da048c25d0642100c0488406817f05cc020409184b6058a03fc07f017d00de0488036835b06b401b41c785da00da0e2c307006d02be0578036806700cc01b40b5816a00da0cec19d006d06ae0d58036837f0c7401b407780ee00da0dec445038906ee222833c8187114406141b988aa030a0dbc453018506be22b80c283530c4406141a784e2030a0d1c1bd018506860df80c2833706ec06141978372030a0c3c337018505f619c80c282f709d40614179836e030a0b9c3e3018505961ee80c282c70894061410985e2042205bc427016d00c60f1803082bf0a2c149415583da))) (q (q (ReplayFast.packedGroup 6 0x8413e80930b6d0086232801d001e005c0a28103001a000407e8051001202c401182670041007600881930b9d005e006800101fa0144007838d003a000407e8051001202c40078125071a077400680f30042099c2018407002e096c0e381c50119005e000800b00460ccc00b809d03750086079812a802f002c00080fd00a2003c1c6833302b60c4c0de400d8012003c3eb85190016000407e8051001202c400780110b6e199c3058101064e005c0a2800d04fa024a00bc00101fa0144007812502d604dc09181b30b090046007800101fa014400480b1024a005c010801108ba009c02f402182d6059a00bc00f000203f40288009024a050c2ea4009801618c4007800101fa0144004801708ba03cc07580210d8e0224064803903e500861b58185040e05840308002802f000407e8051001e008401580450a36005c18280888057003c00585d500ea0542010c00101fa01440078021008a032428d4021800203f402880c90ba90026232800901ae0da4393800b084a1c3400780e90cce039409e400980420bf43cb83ab076e038c00440218016109400080fd00a21c34015805d064e199c09880c500660084017403387620e9c004c00b084a003c3338131001100be07880df02d900ae28d85d502fe126c040841680431a540104027824a050a008c0110a35007613e840701d6093a00ac00f00160f5407780568003002c00080348013031401340018002005407582a3001216da000c0150056045400e814700160004075812f0d3500b600780a8805700543858001801e00bc00a800101d600e2000c00f005e004c0158269000200f2015c5d106fe00ca000c015001600ac23282d301ae1c040058425001e199c07480e50002009c1d881f7018208dc01682448057005406b800f06d60d042ea858704d203ac2dc814905c21dec132811b028200ac123830300fa0832015c0d303aa00aa019c2b90ebe0a7200ac00b006600540028506802b00cc0078037002a146a01ec0f50162091a01bc37f05721d7c00b843e806b0014028402f805e1752019c00b000a003c00a8051005e1754018c17f02d100be1bf8340802b00a40a7800b029a00540ab402b821604fa00ac327001e05bc0a6801504ba04dc07d8145065616da00ac02f04c616dc158802b002a0d92017c20505ca16da015c30104f20cfa012c025029a00a400f40258016007c20d85ab004a0ebc39840258b5615d400f802b03de0092015c01f0f4216aa012c00b08361dd41d5802f001607d417780530231007e005800f003e053c28c85090a36143c00886830a22142c14b83d50069007e07e8051005605fc14f802b029a03f4028817f003e16b4012868301a90096007805102fe05ac092803104da002c1ea83f5074a083c00781b3004900c62c3817f0c2616e200fc00b01fa01440bf800f0742043404a83d5003e01fc01f81bd00620aa4118403182fe003c086805b007e0e8404a816b001603fc0de838f0192022407c81fe803f05fc007837f001605ac00f86e508c900ae37e85ab0baa15d4005802b064e0f54019826d00620fd2019c5d500560c9c07e8051006616aa01ac0ad01a200da019c00b07aa15d4007816b015a032c068803508ca00cc01bc2f10dd607e414d40358dca002a019c37f021e00f2015c0fd00a2003c1d44029875e19a4005402180160f5421286d30a3e113c14581e503f60a1a007c681001d007e0f081d9016a010a007c1c10016008404c800b000a080c00f8019033e119421285cf00ba003c0a380a50da6199c015818d020e021c03882f5051a0d7a00fc0990016007c010c0130691007e2e7805d001e06d41788147021215dc01480208033173c03585aa801f0e5c00781c10131003e005800504060c9c0d5806280170064020800f000e00d400f80d70cfa029417b876505d606943b1800a803f0bdc00f83af0869007e05282f7028e0214037801f08ca05e4045401f814a189c17b808508421e5c038808307560dcc1ba84690fc211c4050806d0aee013c00f4019808200d400380190326119403280588033051c0198041001e1dc4392876306e603a41b0801903621a6a019c035000e04940208033006e11940bc806503b500de0338193064d00ce019803708ca00d406384af006a031c003817f0c3100de0c98040806700d4003812500820534193814f00920e340398465084204940b981d5009a00cc0238037009606fc249814502ca03dc09440378f3a00da033c125071a0242032c12503cd01660bc812503ba05c403b4041808201642ea800f00ca026407582a30b0e16e4139821480cb175428d80a30b71016601a8055000d010604f80410b5a001c2ea80590311017e2c3851b01d604ca02cc5d509361032020c035000e027c0078397036a0dfc0208519002610ec1a2801700be10f2020c0590081017e16b819080b30fc40b5837f00be032c06f806503ba06dc0dc8105012e048402c807e80cb08f4059404186fe053419382270b6e019c032813500820732024c08f015e02d402440b3846605ca04fc09f0d9e00d400380a7824a086432a81270879027e0038035014e049428d85d502d6027a056c15d0dfe1c04378835e814f049410c8011087a05ac3e8809f82fe024204cc5d50026174201ac035036902460ec81e1016a05ca01ac0eb03e200d407680d880e7) (ReplayFast.packedGroup 3 0x1c000869f0ba90026000800b006a003c1b580030032001c0528689001e0b7c11783a5000209b400380a500160014007806d003601a2003c0070006003c004856b013600360cc800a80130024005800d0baa026425d802d0dca0ed2006c001001609ac007807a8013003c0534003800600041478397003d000e3b28001801e000407e8051000600242d6814b04320442004c0030002003c2d580fd00a2004c01d80090a1e01142ef85408013000400185ab0e16039a001c00b0002000c00980110c16054a001c00101fa014400480b1001e00340798017030a000a00bc00101fa014400480b1001e119400e8017028a)) (q (ReplayFast.packedGroup 2 0x4002802501d6000c00280070b5600040558024800b06d400280eb001600d40078055029a002c01a80290062146a002c1b501d606d4007800b006a00441bf800300320f540098465000a00242c2401380f2002a002c20f0002003c005803506fe000c00c83d5000a147c13781e5091e0e0c00a40118016) (ReplayFast.packedGroup 0 0x16003c0018035000215ac02a800d0003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 5 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h10 h12 h26 h27 h28 h30 h31 h44 h50 h52 h58 h59 h64 h66 h73 h113 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u154 := (R (R (R (R u26 (R (R Z1311 u10 10) u25 25) 26) u28 28) u30 30) u58 58)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u130 := (R Z3334 u211 211)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u19 := (R (R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59) u155 155)
  have u11 := (R (R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59) u155 155)
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u75 := (R u11 Z493 11)
  have u9 := (R u27 (R u12 (R u11 Z496 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z499 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z503 11) 12) 27)
  have u83 := (R u19 Z917 19)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z2907 u128 128),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨Z654,Z2056,Z3500,Z654⟩,⟨Z1023,Z2353,Z3979,Z1023⟩,⟨(R (R (R Z1441 u76 76) u90 90) u91 91),Z2680,Z4109,(R (R (R Z1441 u76 76) u90 90) u91 91)⟩⟩,⟨⟨Z186,Z1865,(R u57 Z3112 57),Z186⟩,⟨(R u12 Z769 12),(R (R Z2167 u105 105) u122 122),Z3696,(R u12 Z769 12)⟩,⟨Z1123,Z2375,Z4002,Z1123⟩,⟨Z1534,(R u113 (R u101 Z2732 101) 113),Z4131,Z1534⟩⟩,⟨⟨(R u71 Z327 71),(R u37 Z1913 37),(R (R Z3209 u122 122) u125 125),(R u71 Z327 71)⟩,⟨(R u19 (R u1 Z814 1) 19),Z2263,Z3866,(R u19 (R u1 Z814 1) 19)⟩,⟨Z1182,Z2439,Z4056,Z1182⟩,⟨(R Z1600 u91 91),Z2783,(R Z4150 u60 60),(R Z1600 u91 91)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 (R u71 Z1997 71) 101),Z3324,(R u71 Z368 71)⟩,⟨Z891,Z2330,Z3938,Z891⟩,⟨Z1210,(R u121 (R u113 Z2525 113) 121),Z4075,Z1210⟩,⟨(R Z1658 u128 128),Z2839,(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1813 u97 97),(R u57 Z2924 57),(R u1 Z38 1)⟩,⟨Z680,Z2061,Z3613,Z680⟩,⟨(R Z1046 u5 5),Z2361,Z3985,(R Z1046 u5 5)⟩,⟨(R (R (R (R Z1468 u25 25) u30 30) u31 31) u157 157),Z2690,Z4113,(R (R (R (R Z1468 u25 25) u30 30) u31 31) u157 157)⟩⟩,⟨⟨Z261,Z1869,(R u57 Z3124 57),Z261⟩,⟨(R u12 Z775 12),(R (R Z2218 u75 75) u105 105),Z3752,(R u12 Z775 12)⟩,⟨Z1128,(R (R Z2404 u15 15) u43 43),(R Z4009 u43 43),Z1128⟩,⟨Z1541,Z2755,Z4136,Z1541⟩⟩,⟨⟨(R u71 Z332 71),(R u101 Z1933 101),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),(R u71 Z332 71)⟩,⟨(R u113 (R u65 Z856 65) 113),Z2276,Z3908,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1193,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4061,Z1193⟩,⟨(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),Z2795,(R Z4159 u60 60),(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160)⟩⟩,⟨⟨(R (R (R (R Z490 u66 66) u73 73) u76 76) u90 90),Z2025,Z3352,(R (R (R (R Z490 u66 66) u73 73) u76 76) u90 90)⟩,⟨(R u27 (R u19 Z922 19) 27),Z2336,Z3965,(R u27 (R u19 Z922 19) 27)⟩,⟨Z1217,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z4079,Z1217⟩,⟨Z1712,Z2850,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1831,(R (R (R Z3100 u122 122) u123 123) u128 128),(R u71 (R u65 Z127 65) 71)⟩,⟨Z702,Z2122,Z3647,Z702⟩,⟨Z1064,Z2367,(R Z3991 u43 43),Z1064⟩,⟨(R Z1494 u89 89),(R Z2696 u114 114),(R Z4117 u43 43),(R Z1494 u89 89)⟩⟩,⟨⟨(R Z270 u5 5),(R u101 Z1896 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z270 u5 5)⟩,⟨Z788,Z2250,Z3757,Z788⟩,⟨(R u19 (R u7 Z1141 7) 19),Z2414,(R Z4014 u60 60),(R u19 (R u7 Z1141 7) 19)⟩,⟨(R Z1549 u90 90),(R u50 Z2765 50),(R Z4140 u43 43),(R Z1549 u90 90)⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1939 101),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u7 Z340 7)⟩,⟨(R u50 (R u26 Z873 26) 50),(R u37 Z2294 37),Z3920,(R u50 (R u26 Z873 26) 50)⟩,⟨Z1197,Z2466,Z4065,Z1197⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2807,Z4163,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z609,Z2034,Z3385,Z609⟩,⟨(R u19 (R Z940 u3 3) 19),Z2342,Z3970,(R u19 (R Z940 u3 3) 19)⟩,⟨Z1222,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4093,Z1222⟩,⟨Z1727,Z2859,Z1727,Z1727⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z1847,(R (R Z3104 u122 122) u128 128),(R u12 Z158 12)⟩,⟨(R u71 Z745 71),(R (R (R Z2142 u10 10) u58 58) u170 170),Z3666,(R u71 Z745 71)⟩,⟨Z1092,Z2371,(R Z3996 u60 60),Z1092⟩,⟨(R (R Z1498 u89 89) u125 125),(R u37 Z2710 37),Z4125,(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15),(R u37 Z1908 37),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15)⟩,⟨Z800,Z2255,Z3823,Z800⟩,⟨(R u71 Z1165 71),Z2427,Z4051,(R u71 Z1165 71)⟩,⟨Z1588,(R u50 Z2771 50),(R Z4145 u43 43),Z1588⟩⟩,⟨⟨(R u71 Z362 71),(R u37 (R u7 Z1971 7) 37),Z3317,(R u71 Z362 71)⟩,⟨(R u50 Z880 50),(R u101 Z2311 101),Z3930,(R u50 Z880 50)⟩,⟨Z1202,(R Z2484 u128 128),Z4070,Z1202⟩,⟨(R Z1654 u128 128),Z2829,Z4167,(R Z1654 u128 128)⟩⟩,⟨⟨Z629,Z2051,Z3443,Z629⟩,⟨(R Z1017 u83 83),Z2346,Z3975,(R Z1017 u83 83)⟩,⟨Z1226,Z2626,Z4103,Z1226⟩,⟨(R u50 Z1732 50),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u50 Z1732 50),(R u50 Z1732 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1765,(R Z2909 u128 128),(R u65 Z26 65)⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z2057,Z3519,(R (R (R Z673 u10 10) u30 30) u142 142)⟩,⟨Z1025,Z2356,Z3980,Z1025⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z2681,Z4110,(R (R (R Z1443 u76 76) u90 90) u91 91)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1866,(R u57 Z3117 57),(R (R Z188 u66 66) u76 76)⟩,⟨(R u12 Z770 12),(R Z2169 u122 122),Z3701,(R u12 Z770 12)⟩,⟨Z1124,Z2377,Z4005,Z1124⟩,⟨Z1535,(R u101 Z2742 101),(R Z4132 u43 43),Z1535⟩⟩,⟨⟨(R u71 Z328 71),(R u37 Z1915 37),(R (R Z3210 u122 122) u128 128),(R u71 Z328 71)⟩,⟨(R u1 Z817 1),Z2266,Z3868,(R u1 Z817 1)⟩,⟨Z1184,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4057 u43 43),Z1184⟩,⟨(R Z1604 u91 91),Z2788,Z4151,(R Z1604 u91 91)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 (R u71 Z1999 71) 101),Z3325,(R u71 Z369 71)⟩,⟨(R (R (R Z915 u66 66) u90 90) u114 114),Z2332,Z3960,(R (R (R Z915 u66 66) u90 90) u114 114)⟩,⟨Z1212,(R u121 (R u113 Z2529 113) 121),(R Z4076 u60 60),Z1212⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2841,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1814 u97 97),(R (R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59) u185 185),(R u1 Z42 1)⟩,⟨Z682,(R u57 Z2070 57),Z3632,Z682⟩,⟨Z1051,Z2362,Z3987,Z1051⟩,⟨(R (R (R (R Z1469 u25 25) u30 30) u31 31) u157 157),Z2691,Z4114,(R (R (R (R Z1469 u25 25) u30 30) u31 31) u157 157)⟩⟩,⟨⟨Z264,(R u37 (R Z1888 u5 5) 37),Z3158,Z264⟩,⟨(R u12 Z776 12),(R (R (R Z2219 u75 75) u105 105) u123 123),Z3753,(R u12 Z776 12)⟩,⟨(R u7 Z1132 7),(R (R Z2408 u15 15) u43 43),Z4010,(R u7 Z1132 7)⟩,⟨Z1542,(R u50 Z2758 50),(R Z4137 u60 60),Z1542⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1934 101),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),(R u71 (R Z333 u69 69) 71)⟩,⟨Z864,(R u37 Z2278 37),Z3910,Z864⟩,⟨Z1194,Z2462,(R Z4062 u60 60),Z1194⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z2799,Z4160,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩⟩,⟨⟨(R u12 (R u11 Z551 11) 12),Z2026,Z3380,(R u12 (R u11 Z551 11) 12)⟩,⟨(R u27 (R u19 Z926 19) 27),Z2339,Z3966,(R u27 (R u19 Z926 19) 27)⟩,⟨Z1219,(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z4085,Z1219⟩,⟨Z1723,Z2853,Z1723,Z1723⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z3101 u122 122) u123 123) u128 128),Z141⟩,⟨Z704,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3651,Z704⟩,⟨Z1076,Z2368,Z3992,Z1076⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z2697 u114 114),Z4118,(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨Z287,(R u101 Z1901 101),(R (R (R Z3183 u30 30) u58 58) u190 190),Z287⟩,⟨Z794,Z2251,Z3817,Z794⟩,⟨(R u7 Z1145 7),Z2415,Z4015,(R u7 Z1145 7)⟩,⟨Z1581,(R u50 Z2766 50),(R Z4142 u43 43),Z1581⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1940 101),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u7 Z341 7)⟩,⟨(R u26 Z875 26),(R u37 Z2296 37),Z3922,(R u26 Z875 26)⟩,⟨Z1199,Z2468,Z4067,Z1199⟩,⟨Z1633,Z2808,Z4164,Z1633⟩⟩,⟨⟨(R (R (R Z621 u5 5) u9 9) u15 15),Z2035,Z3386,(R (R (R Z621 u5 5) u9 9) u15 15)⟩,⟨Z970,Z2343,Z3971,Z970⟩,⟨Z1223,Z2594,Z4095,Z1223⟩,⟨(R u50 Z1728 50),Z2862,(R u50 Z1728 50),(R u50 Z1728 50)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z1850,(R u57 Z3106 57),(R u12 Z159 12)⟩,⟨(R u71 Z746 71),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3668,(R u71 Z746 71)⟩,⟨(R (R Z1098 u30 30) u150 150),Z2372,Z3997,(R (R Z1098 u30 30) u150 150)⟩,⟨Z1528,(R u37 Z2716 37),(R Z4126 u60 60),Z1528⟩⟩,⟨⟨(R u71 Z319 71),(R u37 Z1909 37),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 Z319 71)⟩,⟨Z804,Z2257,Z3824,Z804⟩,⟨(R u71 Z1171 71),Z2430,Z4053,(R u71 Z1171 71)⟩,⟨Z1589,(R u50 Z2772 50),(R Z4146 u43 43),Z1589⟩⟩,⟨⟨(R u71 Z365 71),(R u37 (R u7 Z1973 7) 37),Z3319,(R u71 Z365 71)⟩,⟨(R u50 (R u26 Z882 26) 50),(R u101 Z2317 101),Z3932,(R u50 (R u26 Z882 26) 50)⟩,⟨Z1203,(R Z2485 u128 128),(R Z4071 u43 43),Z1203⟩,⟨(R Z1655 u128 128),Z2833,(R Z1655 u128 128),(R Z1655 u128 128)⟩⟩,⟨⟨Z635,Z2052,Z3445,Z635⟩,⟨(R Z1018 u83 83),Z2347,Z3976,(R Z1018 u83 83)⟩,⟨Z1227,(R (R Z2645 u83 83) u123 123),Z4105,Z1227⟩,⟨Z1734,Z2888,Z1734,Z1734⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R Z1787 u3 3) u43 43),(R Z2910 u128 128),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z2059,Z3524,(R (R (R Z675 u10 10) u30 30) u142 142)⟩,⟨Z1028,Z2358,Z3983,Z1028⟩,⟨(R (R (R Z1444 u76 76) u90 90) u91 91),Z2682,(R Z4111 u60 60),(R (R (R Z1444 u76 76) u90 90) u91 91)⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1867,(R u57 Z3118 57),(R (R Z189 u66 66) u76 76)⟩,⟨(R u12 Z771 12),Z2201,Z3703,(R u12 Z771 12)⟩,⟨Z1126,Z2382,Z4007,Z1126⟩,⟨Z1536,Z2753,Z4133,Z1536⟩⟩,⟨⟨(R u71 Z330 71),(R Z1931 u166 166),Z3211,(R u71 Z330 71)⟩,⟨(R u19 (R u1 Z823 1) 19),(R Z2271 u76 76),Z3900,(R u19 (R u1 Z823 1) 19)⟩,⟨Z1187,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4058,Z1187⟩,⟨(R Z1605 u91 91),Z2793,Z4152,(R Z1605 u91 91)⟩⟩,⟨⟨(R u71 Z370 71),(R u101 (R u71 Z2000 71) 101),Z3327,(R u71 Z370 71)⟩,⟨(R u27 (R u19 Z919 19) 27),Z2333,Z3961,(R u27 (R u19 Z919 19) 27)⟩,⟨Z1213,(R u121 (R u113 Z2532 113) 121),Z4077,Z1213⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2843,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),(R Z1817 u97 97),Z3098,(R (R Z61 u10 10) u130 130)⟩,⟨Z685,(R (R Z2086 u9 9) u43 43),Z3635,Z685⟩,⟨Z1054,Z2365,Z3989,Z1054⟩,⟨(R (R (R (R Z1470 u25 25) u30 30) u31 31) u157 157),Z2692,Z4115,(R (R (R (R Z1470 u25 25) u30 30) u31 31) u157 157)⟩⟩,⟨⟨Z265,(R u101 Z1889 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z265⟩,⟨(R u12 Z777 12),(R (R (R Z2220 u75 75) u105 105) u123 123),Z3754,(R u12 Z777 12)⟩,⟨(R u19 (R u7 Z1135 7) 19),Z2409,Z4012,(R u19 (R u7 Z1135 7) 19)⟩,⟨Z1546,(R u50 Z2760 50),Z4138,Z1546⟩⟩,⟨⟨Z334,(R u101 Z1936 101),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),Z334⟩,⟨(R u50 Z868 50),(R u37 Z2285 37),Z3916,(R u50 Z868 50)⟩,⟨Z1195,Z2463,Z4063,Z1195⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z2802 u114 114),Z4161,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩⟩,⟨⟨(R (R (R (R u12 (R Z572 u10 10) 12) u28 28) u44 44) u140 140),Z2028,Z3382,(R (R (R (R u12 (R Z572 u10 10) 12) u28 28) u44 44) u140 140)⟩,⟨(R u27 (R u19 Z932 19) 27),Z2340,Z3968,(R u27 (R u19 Z932 19) 27)⟩,⟨Z1220,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),(R Z4087 u43 43),Z1220⟩,⟨(R u50 Z1724 50),Z2855,(R u50 Z1724 50),(R u50 Z1724 50)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z3102 u122 122) u123 123),(R u12 Z155 12)⟩,⟨(R u71 Z739 71),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3663,(R u71 Z739 71)⟩,⟨Z1079,Z2369,Z3994,Z1079⟩,⟨(R (R Z1496 u89 89) u125 125),Z2700,Z4122,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z293,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z293⟩,⟨Z798,Z2252,Z3820,Z798⟩,⟨(R u19 (R u7 Z1148 7) 19),Z2418,Z4016,(R u19 (R u7 Z1148 7) 19)⟩,⟨Z1582,Z2767,(R Z4143 u43 43),Z1582⟩⟩,⟨⟨(R u7 Z342 7),(R u101 Z1941 101),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u7 Z342 7)⟩,⟨(R u50 Z877 50),(R Z2299 u173 173),(R Z3924 u43 43),(R u50 Z877 50)⟩,⟨Z1200,Z2470,Z4068,Z1200⟩,⟨Z1638,Z2811,(R Z4165 u60 60),Z1638⟩⟩,⟨⟨(R (R (R Z625 u5 5) u9 9) u15 15),Z2048,Z3388,(R (R (R Z625 u5 5) u9 9) u15 15)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2344,(R Z3972 u43 43),(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨Z1224,(R u19 Z2613 19),(R Z4097 u60 60),Z1224⟩,⟨(R u50 Z1729 50),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u50 Z1729 50),(R u50 Z1729 50)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z1861,(R u57 Z3110 57),(R u12 Z161 12)⟩,⟨(R u71 Z751 71),(R (R Z2164 u105 105) u122 122),Z3670,(R u71 Z751 71)⟩,⟨(R (R Z1102 u30 30) u150 150),Z2373,Z3998,(R (R Z1102 u30 30) u150 150)⟩,⟨Z1529,(R (R Z2722 u49 49) u181 181),(R Z4127 u60 60),Z1529⟩⟩,⟨⟨(R u71 Z320 71),(R u37 Z1910 37),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 Z320 71)⟩,⟨(R Z805 u76 76),Z2260,Z3825,(R Z805 u76 76)⟩,⟨(R u71 Z1175 71),Z2434,Z4054,(R u71 Z1175 71)⟩,⟨Z1594,Z2777,Z4148,Z1594⟩⟩,⟨⟨(R u71 Z366 71),(R u37 (R u7 Z1974 7) 37),Z3321,(R u71 Z366 71)⟩,⟨(R u50 Z883 50),(R (R Z2325 u105 105) u125 125),(R Z3934 u60 60),(R u50 Z883 50)⟩,⟨Z1205,(R Z2486 u128 128),Z4072,Z1205⟩,⟨(R Z1656 u128 128),Z2834,(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z2054,Z3446,(R (R Z647 u69 69) u73 73)⟩,⟨(R Z1020 u83 83),Z2348,(R Z3977 u60 60),(R Z1020 u83 83)⟩,⟨Z1228,Z2678,(R Z4106 u43 43),Z1228⟩,⟨Z1749,Z2897,Z1749,Z1749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1799,(R Z2911 u128 128),(R u1 Z36 1)⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z2060,Z3545,(R (R (R Z678 u10 10) u30 30) u142 142)⟩,⟨Z1032,Z2359,Z3984,Z1032⟩,⟨Z1447,Z2683,Z4112,Z1447⟩⟩,⟨⟨Z247,Z1868,(R u57 Z3123 57),Z247⟩,⟨Z774,(R (R Z2217 u105 105) u123 123),Z3746,Z774⟩,⟨Z1127,Z2385,Z4008,Z1127⟩,⟨Z1540,(R u50 Z2754 50),Z4135,Z1540⟩⟩,⟨⟨(R u71 Z331 71),(R u101 Z1932 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u71 Z331 71)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z2273 u76 76),Z3902,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1191,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4060,Z1191⟩,⟨Z1606,Z2794,Z4158,Z1606⟩⟩,⟨⟨(R (R (R (R Z487 u66 66) u73 73) u76 76) u90 90),Z2011,Z3328,(R (R (R (R Z487 u66 66) u73 73) u76 76) u90 90)⟩,⟨(R u19 Z921 19),Z2335,Z3964,(R u19 Z921 19)⟩,⟨Z1215,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z4078,Z1215⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2847,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1818,(R (R (R Z3099 u122 122) u123 123) u128 128),(R u71 (R u65 Z115 65) 71)⟩,⟨Z690,Z2117,Z3645,Z690⟩,⟨Z1058,Z2366,Z3990,Z1058⟩,⟨(R (R (R Z1472 u25 25) u30 30) u157 157),Z2693,(R Z4116 u43 43),(R (R (R Z1472 u25 25) u30 30) u157 157)⟩⟩,⟨⟨Z267,(R u101 Z1892 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z267⟩,⟨Z787,(R (R (R Z2222 u75 75) u105 105) u123 123),Z3756,Z787⟩,⟨(R u7 Z1139 7),Z2411,Z4013,(R u7 Z1139 7)⟩,⟨(R Z1547 u90 90),(R u50 Z2764 50),Z4139,(R Z1547 u90 90)⟩⟩,⟨⟨(R u7 Z335 7),(R u101 Z1937 101),(R (R (R Z3237 u31 31) u59 59) u191 191),(R u7 Z335 7)⟩,⟨(R u26 Z869 26),(R u37 Z2291 37),Z3919,(R u26 Z869 26)⟩,⟨Z1196,Z2465,Z4064,Z1196⟩,⟨(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2806,(R Z4162 u60 60),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160)⟩⟩,⟨⟨Z599,Z2031,Z3384,Z599⟩,⟨(R u27 (R u19 Z935 19) 27),Z2341,Z3969,(R u27 (R u19 Z935 19) 27)⟩,⟨Z1221,(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z4089,Z1221⟩,⟨(R u50 Z1726 50),Z2858,(R u50 Z1726 50),(R u50 Z1726 50)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z3103 u123 123) u128 128),(R u12 Z156 12)⟩,⟨(R u71 Z740 71),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3665,(R u71 Z740 71)⟩,⟨Z1080,Z2370,Z3995,Z1080⟩,⟨(R Z1497 u125 125),(R u37 Z2703 37),Z4124,(R Z1497 u125 125)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u37 Z1906 37),Z3204,(R (R Z295 u66 66) u69 69)⟩,⟨Z799,Z2254,Z3822,Z799⟩,⟨(R u71 Z1163 71),Z2420,Z4050,(R u71 Z1163 71)⟩,⟨Z1583,(R u50 Z2770 50),(R (R Z4144 u43 43) u60 60),Z1583⟩⟩,⟨⟨(R u7 Z344 7),(R u37 (R u7 Z1962 7) 37),(R (R Z3262 u123 123) u128 128),(R u7 Z344 7)⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 Z2304 101),Z3926,(R u50 (R u26 Z879 26) 50)⟩,⟨Z1201,(R Z2482 u128 128),Z4069,Z1201⟩,⟨Z1644,Z2815,(R Z4166 u60 60),Z1644⟩⟩,⟨⟨Z628,Z2049,Z3390,Z628⟩,⟨Z1011,Z2345,Z3973,Z1011⟩,⟨Z1225,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4099,Z1225⟩,⟨(R u50 Z1731 50),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u50 Z1731 50),(R u50 Z1731 50)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z1862,(R u57 Z3111 57),(R Z164 u3 3)⟩,⟨Z758,(R (R Z2166 u105 105) u122 122),Z3689,Z758⟩,⟨Z1109,Z2374,Z4001,Z1109⟩,⟨Z1530,(R u101 Z2729 101),Z4129,Z1530⟩⟩,⟨⟨(R u71 Z321 71),(R u37 Z1911 37),(R (R Z3208 u125 125) u128 128),(R u71 Z321 71)⟩,⟨(R Z806 u76 76),Z2261,Z3854,(R Z806 u76 76)⟩,⟨(R Z1177 u83 83),Z2435,Z4055,(R Z1177 u83 83)⟩,⟨Z1595,Z2781,Z4149,Z1595⟩⟩,⟨⟨(R u71 Z367 71),(R u101 (R u71 Z1988 71) 101),Z3322,(R u71 Z367 71)⟩,⟨(R u50 (R u26 Z884 26) 50),Z2329,Z3936,(R u50 (R u26 Z884 26) 50)⟩,⟨Z1209,(R Z2487 u128 128),Z4074,Z1209⟩,⟨(R Z1657 u128 128),Z2837,(R Z1657 u128 128),(R Z1657 u128 128)⟩⟩,⟨⟨Z652,Z2055,Z3449,Z652⟩,⟨(R Z1021 u83 83),Z2349,Z3978,(R Z1021 u83 83)⟩,⟨Z1438,Z2679,Z4107,Z1438⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z2906 u128 128),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2296215 ok2296215)
