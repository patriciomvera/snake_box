import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2149585 : Store4 := (node (node (node (node (node (lf 548883) (lf 12953575599) (lf 1892455) (lf 3440993)) (node (lf 1745045) (lf 8560262142083443753096) (lf 69826572574827) (lf 10470227992)) (node (lf 106113677910173) (lf 14698602707) (lf 140754200363224) (lf 131954281152576)) (node (lf 11879702695) (lf 6241820749) (lf 3195157) (lf 139654620758136))) (node (node (lf 10268844169) (lf 1441187619047669792) (lf 128108608659657) (lf 3211631)) (node (lf 31338296188949) (lf 5436448781) (lf 9372026984762365821102) (lf 1376412)) (node (lf 8265006124671624741008) (lf 12618104422856248672326) (lf 69826438225983) (lf 125357748158536)) (node (lf 106114751783081) (lf 69825364451415) (lf 3227961) (lf 106114751783081))) (node (node (lf 647199) (lf 55531042054213) (lf 132506789159081) (lf 3473785)) (node (lf 1270064574955216914) (lf 1695943) (lf 141303419347121) (lf 12886278208)) (node (lf 126455515512999) (lf 123709622509769) (lf 141304358969537) (lf 16107823216)) (node (lf 12617810068) (lf 1585320401457348688) (lf 3227975) (lf 12617810068))) (node (node (lf 10805715081) (lf 126458200178887) (lf 7315742821) (lf 3473791)) (node (lf 10805829783) (lf 132506252353741) (lf 2056403) (lf 13893058618)) (node (lf 7181131819) (lf 9150593986187843240136) (lf 3285391) (lf 136353804124246)) (node (lf 855787295844155546) (lf 7181492323) (lf 3391829) (lf 855787295844155546)))) (node (node (node (lf 1613961) (lf 12819325103) (lf 13208400238163494748198) (lf 3391845)) (node (lf 10256777031044682629126) (lf 876635) (lf 69826438324327) (lf 10201096216)) (node (lf 123708011454623) (lf 1531270608053633044) (lf 140754200363224) (lf 14227767363)) (node (lf 16040452267) (lf 121510733455517) (lf 3408153) (lf 16040452267))) (node (node (lf 13490135177) (lf 106115691421873) (lf 132506789404841) (lf 3408241)) (node (lf 10330428896601853558792) (lf 15906513101) (lf 62129856946225) (lf 13423050824)) (node (lf 3422871587) (lf 119311441748119) (lf 1720444884026638398) (lf 139651399532616)) (node (lf 132504104607913) (lf 105785658223678075989245982) (lf 3440955) (lf 132504104607913))) (node (node (lf 1433745) (lf 125908377215173) (lf 9150634525732254580904) (lf 3219847)) (node (lf 121508719763613) (lf 53331750395977) (lf 8892402629997261095088) (lf 1695912)) (node (lf 128104984289447) (lf 119311441666201) (lf 141303956250849) (lf 17047347326)) (node (lf 1556630) (lf 141302345490653) (lf 3457353) (lf 1556630))) (node (node (lf 14027071633) (lf 44535120437257) (lf 7584194637) (lf 1376263)) (node (lf 12819095703) (lf 123709085524113) (lf 8121147495) (lf 125356808634426)) (node (lf 1351139265060618276) (lf 9150593986187843141784) (lf 3514795) (lf 131956428636256)) (node (lf 12953559227) (lf 15772475619) (lf 3359063) (lf 12953559227)))) (node (node (node (lf 1613989) (lf 17114325151) (lf 131407143526599) (lf 3539301)) (node (lf 117658348617879) (lf 1794255) (lf 132507192090855) (lf 116558433779736)) (node (lf 123705863938193) (lf 119311307530437) (lf 16846250171) (lf 16107044931)) (node (lf 1450033) (lf 121510330736797) (lf 3195163) (lf 1450033))) (node (node (lf 110512261177481) (lf 1153027620231053472) (lf 136905372803301) (lf 3359091)) (node (lf 119307280507029) (lf 15906480269) (lf 1657386792662171696) (lf 14362574934)) (node (lf 15369314469) (lf 999917878962176198) (lf 140203773386943) (lf 14362992726)) (node (lf 1080969475564880016) (lf 123710025162911) (lf 3375425) (lf 1080969475564880016))) (node (node (lf 113261375897744) (lf 1630279) (lf 13355938164705535475754) (lf 3441021)) (node (lf 8117414157133615890572) (lf 53331750363153) (lf 974947) (lf 15302197348)) (node (lf 1044931881915957412) (lf 123709622493337) (lf 1157564758855909568) (lf 126458065109076)) (node (lf 171531867521081) (lf 9445746397716005191840) (lf 3244363) (lf 171531867521081))) (node (node (lf 46730922074131) (lf 1477224663142154248) (lf 893005) (lf 1695751)) (node (lf 35736342749209) (lf 1728595) (lf 7986798679) (lf 109964048269376)) (node (lf 1433647) (lf 14967087323) (lf 3178765) (lf 131956697071716)) (node (lf 1564735) (lf 1603336999258325028) (lf 3277149) (lf 1564735)))) (node (node (node (lf 581639) (lf 35738356228129) (lf 1071984270166769830) (lf 3457383)) (node (lf 18143619768329) (lf 1679437) (lf 140203907735727) (lf 126454038577176)) (node (lf 123708011454617) (lf 972894631594852500) (lf 25502253148) (lf 13893173320)) (node (lf 4362477585) (lf 69825498701915) (lf 3227943) (lf 4362477585))) (node (node (lf 13758505101) (lf 680003) (lf 136904835899561) (lf 3375481)) (node (lf 972865490711134356) (lf 647239) (lf 141303419363561) (lf 16107405424)) (node (lf 1324083581831888902) (lf 999917328870719638) (lf 1153061708313116862) (lf 15302516836)) (node (lf 12617810068) (lf 8265145767599913156766) (lf 3506497) (lf 12617810068))) (node (node (lf 3288604689) (lf 98531217821735768159698950) (lf 16040943787) (lf 3359103)) (node (lf 6375596059) (lf 101553901283135817486237712) (lf 811059) (lf 17047027838)) (node (lf 1400875) (lf 136904298930377) (lf 3187075) (lf 123159664394326)) (node (lf 1414164371814629402) (lf 1859683) (lf 3178833) (lf 1414164371814629402))) (node (node (lf 14295441557) (lf 7969930299079227113608) (lf 130307833233612) (lf 15301640199)) (node (lf 53330676293657) (lf 6107619411) (lf 206716307161144) (lf 117660629778496)) (node (lf 4228243499) (lf 6241869909) (lf 3211535) (lf 136354877866086)) (node (lf 69823350956079) (lf 1062977070778040484) (lf 3318163) (lf 69823350956079))))) (node (node (node (node (lf 1161964990027153414) (lf 12953575583) (lf 61029808365639) (lf 3490145)) (node (lf 1237015) (lf 647245) (lf 69826572574823) (lf 11275534360)) (node (lf 123705863954589) (lf 1744981) (lf 17181909224) (lf 136352327729216)) (node (lf 12819243183) (lf 12839366271999406669900) (lf 3211543) (lf 12819243183))) (node (node (lf 11342585993) (lf 1441187619047604256) (lf 128108608659625) (lf 3285391)) (node (lf 31337759285257) (lf 6241755205) (lf 9372022478413690945710) (lf 12483526714)) (node (lf 8265006124671490523280) (lf 12618104422856248672278) (lf 1720444884563640414) (lf 126457259802696)) (node (lf 132503030849705) (lf 69825364418591) (lf 3309881) (lf 132503030849705))) (node (node (lf 647215) (lf 11953868503918762827842) (lf 136904835670185) (lf 3506553)) (node (lf 102815008792731) (lf 1827023) (lf 141303419314353) (lf 1376323)) (node (lf 97318121824421) (lf 136904298930391) (lf 141304358904033) (lf 16643981391)) (node (lf 12819161239) (lf 1585320401457348640) (lf 3375433) (lf 12819161239))) (node (node (lf 11879456905) (lf 1646665) (lf 893035) (lf 3506559)) (node (lf 12819112095) (lf 123709085556881) (lf 1859795) (lf 116560715481146)) (node (lf 58827831861283) (lf 8265118743802991411352) (lf 3350935) (lf 139652339056726)) (node (lf 1126004373065261226) (lf 6913024035) (lf 3424597) (lf 1126004373065261226)))) (node (node (node (lf 1351821) (lf 12819325087) (lf 13208400242012120989734) (lf 3424613)) (node (lf 10671562903) (lf 12175328519692063703106) (lf 69826438291503) (lf 109961363914776)) (node (lf 88521223381137) (lf 12544200348022960848916) (lf 17114816747) (lf 14362001475)) (node (lf 12819226791) (lf 123709890928845) (lf 3424537) (lf 12819226791))) (node (node (lf 13490266249) (lf 141300197728433) (lf 136904835915977) (lf 3441009)) (node (lf 10330428900450345598984) (lf 14832738501) (lf 62129856716849) (lf 1278031)) (node (lf 1351717) (lf 122610110881991) (lf 141304358985967) (lf 14227767375)) (node (lf 132503030800529) (lf 123710025195735) (lf 3211583) (lf 132503030800529))) (node (node (lf 1695889) (lf 14295834821) (lf 7449976939) (lf 3375485)) (node (lf 121508719730837) (lf 62127843418185) (lf 9445818464107209818288) (lf 14228455508)) (node (lf 128104447402121) (lf 136903762043033) (lf 141303956250817) (lf 117661971955796)) (node (lf 1360022) (lf 141302345490593) (lf 3490121) (lf 1360022))) (node (node (lf 7674638256168252833928) (lf 1477224663142154308) (lf 925805) (lf 12482723847)) (node (lf 14966579351) (lf 132505178546321) (lf 8121147479) (lf 131953878499386)) (node (lf 1351139265060618252) (lf 6376104027) (lf 3547567) (lf 136354475212896)) (node (lf 12685107357) (lf 1876069) (lf 3408215) (lf 12685107357)))) (node (node (node (lf 73735) (lf 9371810785588751483038) (lf 1071984270166999238) (lf 3359079)) (node (lf 1253401) (lf 1925327) (lf 140203907735787) (lf 117657945423896)) (node (lf 123708011454621) (lf 119311307415701) (lf 25502253148) (lf 16643981379)) (node (lf 4362477615) (lf 1008927827197329612) (lf 3277083) (lf 4362477615))) (node (node (lf 110512261243017) (lf 1153027620096835744) (lf 132506789388489) (lf 3391859)) (node (lf 119307817394327) (lf 8707854109071898083468) (lf 13577312605488510795824) (lf 15033663584)) (node (lf 15369314469) (lf 999917878962176150) (lf 1153061709118554334) (lf 15033172047)) (node (lf 3959840803) (lf 140202833862815) (lf 3408193) (lf 3959840803))) (node (node (lf 1187857) (lf 56630687899719) (lf 16040960235) (lf 3473789)) (node (lf 2214846491) (lf 62127843385361) (lf 974931) (lf 15436415078)) (node (lf 1044928033423917192) (lf 136903762026697) (lf 1157564758855778496) (lf 131955623329876)) (node (lf 171531867463704) (lf 9445746397716005126304) (lf 3260747) (lf 171531867463704))) (node (node (lf 151734215417874) (lf 1477224663142137864) (lf 132507057873125) (lf 14227767303)) (node (lf 53330676293663) (lf 5839167571) (lf 2039929) (lf 12885549120)) (node (lf 3288719399) (lf 1810525) (lf 3195149) (lf 136354743648356)) (node (lf 35738356244527) (lf 13134568224772871192612) (lf 3342685) (lf 35738356244527)))) (node (node (node (lf 1122313) (lf 35738356162593) (lf 1071983720075411622) (lf 3506535)) (node (lf 31338296188951) (lf 5436448837) (lf 140203773485287) (lf 131951596797976)) (node (lf 123708011454609) (lf 990909030104334484) (lf 25502253148) (lf 116561655005256)) (node (lf 7583834161) (lf 69825498701911) (lf 3457325) (lf 7583834161))) (node (node (lf 112710479126669) (lf 1613893) (lf 128108474212521) (lf 3408249)) (node (lf 972861642219094152) (lf 778319) (lf 132507192074417) (lf 16644276344)) (node (lf 11745435815) (lf 123709622509781) (lf 1148555359906676926) (lf 15435874383)) (node (lf 1540260) (lf 9371954918371161129118) (lf 3522881) (lf 1540260))) (node (node (lf 5436088337) (lf 127008023060679) (lf 9224444023324234498218) (lf 3383707)) (node (lf 4228112407) (lf 101553901350691461298487312) (lf 679987) (lf 105565599039546)) (node (lf 3959808043) (lf 123709622395033) (lf 3195139) (lf 125358687682646)) (node (lf 1414164371814563866) (lf 6913040483) (lf 3244369) (lf 1414164371814563866))) (node (node (lf 14295441557) (lf 8560226109437932765320) (lf 131957302001868) (lf 16107044871)) (node (lf 53330676293649) (lf 5839151123) (lf 206716307161144) (lf 123158187999296)) (node (lf 7449468971) (lf 53332555767885) (lf 3244303) (lf 139653412798566)) (node (lf 69823350956063) (lf 1044961022799544484) (lf 3342687) (lf 69823350956063))))) (node (node (node (node (lf 1220745) (lf 17114341567) (lf 13208400242012121219142) (lf 3514795)) (node (lf 47830433718291) (lf 745551) (lf 62129856897071) (lf 102264782405656)) (node (lf 106113677910169) (lf 1531274456545771588) (lf 17181909208) (lf 139650862661696)) (node (lf 16040468655) (lf 123709890978005) (lf 3227927) (lf 16040468655))) (node (node (lf 13490069641) (lf 11806208975238511067168) (lf 136905372803303) (lf 3342703)) (node (lf 10330320810210796666888) (lf 5167947789) (lf 1974385) (lf 12886179904)) (node (lf 2617548835) (lf 12618104419007622332438) (lf 1720444884563640382) (lf 131954818023496)) (node (lf 132504104607919) (lf 105784551419033653416149022) (lf 3326265) (lf 132504104607919))) (node (node (lf 9961593105864873607174) (lf 125907840344261) (lf 9150666052579048063144) (lf 3539321)) (node (lf 119859250970779) (lf 1958095) (lf 9445818464107210014928) (lf 13423149128)) (node (lf 92919941079177) (lf 123709622509721) (lf 141304358904001) (lf 16644694136)) (node (lf 12752044182) (lf 1585320401457250336) (lf 3408201) (lf 12752044182))) (node (node (lf 14026940553) (lf 44535120453701) (lf 7584194661) (lf 10200743943)) (node (lf 14966595743) (lf 132505178579089) (lf 16779067602) (lf 117660227125306)) (node (lf 12483674283) (lf 9150593986187843240088) (lf 3416479) (lf 125359358771296)) (node (lf 1126004373065261210) (lf 15504023779) (lf 3473749) (lf 1126004373065261210)))) (node (node (node (lf 1351829) (lf 17114325179) (lf 108203214782563297027211302) (lf 3457381)) (node (lf 14429659287) (lf 1695949) (lf 110620845065368920025317422) (lf 10201194520)) (node (lf 123705863938201) (lf 1531274456545656852) (lf 17114816731) (lf 15033172035)) (node (lf 16040452263) (lf 123709890928797) (lf 3490073) (lf 16040452263))) (node (node (lf 92919001391241) (lf 1153027620231151792) (lf 136904835915945) (lf 3457393)) (node (lf 10330428900450345582600) (lf 15906480325) (lf 62129722499121) (lf 1695900)) (node (lf 6778298403) (lf 122610110881943) (lf 141304358887615) (lf 14228774996)) (node (lf 132504104607889) (lf 140202833862875) (lf 3277119) (lf 132504104607889))) (node (node (lf 1433759) (lf 15369674949) (lf 7449960547) (lf 3391869)) (node (lf 121508719730829) (lf 62128917192781) (lf 9445818464106941382832) (lf 14362673238)) (node (lf 128104447385737) (lf 123709622493385) (lf 141303956119745) (lf 123159530176596)) (node (lf 12752044182) (lf 9445746397716005191888) (lf 3162443) (lf 12752044182))) (node (node (lf 1543675923) (lf 12101424440460528091144) (lf 7315693645) (lf 12885426183)) (node (lf 14966841503) (lf 132506252353681) (lf 8523800679) (lf 139650460008506)) (node (lf 1351139264657915916) (lf 6241869907) (lf 3178761) (lf 139653010145376)) (node (lf 12953559197) (lf 1603340847750594628) (lf 3424599) (lf 12953559197)))) (node (node (node (lf 188423) (lf 1581121) (lf 1071984270166999206) (lf 3408231)) (node (lf 18143619768341) (lf 1925339) (lf 140203907735783) (lf 123155503644696)) (node (lf 106113677861009) (lf 990910679573217476) (lf 3113068) (lf 17046683715)) (node (lf 7583703087) (lf 1826911) (lf 3178785) (lf 7583703087))) (node (node (lf 147339658526733) (lf 565315) (lf 132506789388457) (lf 3424627)) (node (lf 119307280507017) (lf 1695823) (lf 1657386792661942320) (lf 15302099044)) (node (lf 1876133) (lf 972895731106496662) (lf 1153061709118554302) (lf 15034081376)) (node (lf 3959840787) (lf 140202699612375) (lf 3440961) (lf 3959840787))) (node (node (lf 5435957261) (lf 98530627489893313900199942) (lf 16040943843) (lf 3506557)) (node (lf 4228128799) (lf 62128917192721) (lf 974899) (lf 16107503728)) (node (lf 1044931881915957384) (lf 119311307448473) (lf 1157564758318907584) (lf 136353669906516)) (node (lf 1531963) (lf 9445746397715736690848) (lf 3293515) (lf 1531963))) (node (node (lf 10537345173) (lf 114912455614661) (lf 132507057823949) (lf 14362001415)) (node (lf 35736342700049) (lf 6107603027) (lf 25233924214) (lf 13893107776)) (node (lf 4228259887) (lf 53332555817045) (lf 3326221) (lf 139653278580836)) (node (lf 35738356244511) (lf 1603340847750348836) (lf 3211615) (lf 35738356244511)))) (node (node (node (lf 40133852274697) (lf 35737953509409) (lf 132506789404901) (lf 3359083)) (node (lf 31337759301641) (lf 6241787981) (lf 140203773452463) (lf 136349643374616)) (node (lf 7084274890716363292816) (lf 990910679573102740) (lf 2089087) (lf 117661166649416)) (node (lf 7583703057) (lf 53332690001951) (lf 3522861) (lf 7583703057))) (node (node (lf 253969) (lf 46734412161093) (lf 136905372803273) (lf 3424633)) (node (lf 972865490711134344) (lf 909391) (lf 141303419363537) (lf 17046929534)) (node (lf 15503532199) (lf 136903762043093) (lf 141304358969585) (lf 15436734566)) (node (lf 1540244) (lf 1843297) (lf 3547567) (lf 1540244))) (node (node (lf 5436219409) (lf 117661570236615) (lf 1941613) (lf 3408255)) (node (lf 6375596055) (lf 132505178579145) (lf 1666396739890462770) (lf 12482797626)) (node (lf 3959775267) (lf 136904298930329) (lf 3227907) (lf 126458199326806)) (node (lf 1414162721943142426) (lf 7181475939) (lf 3342673) (lf 1414162721943142426))) (node (node (lf 1286293) (lf 8560262138234951729288) (lf 1957999) (lf 16643981319)) (node (lf 10625612834976808763408) (lf 14430150867) (lf 25233924152) (lf 125357211287616)) (node (lf 7449468967) (lf 6510321749) (lf 3260687) (lf 136355548954736)) (node (lf 69823216705567) (lf 1062975421309026468) (lf 3375457) (lf 69823216705567))))) (node (node (node (node (lf 1351817) (lf 140200686117039) (lf 13208400242012121219110) (lf 3375461)) (node (lf 10256524826167014998022) (lf 876623) (lf 69826572574767) (lf 105563317338136)) (node (lf 123705863954585) (lf 1531274456545771540) (lf 16712007896) (lf 1695811)) (node (lf 11745452199) (lf 123709890977949) (lf 3277079) (lf 11745452199))) (node (node (lf 11342651529) (lf 1441187618644951072) (lf 132506789404873) (lf 3375473)) (node (lf 10330428900450345598996) (lf 7315628109) (lf 62129856946257) (lf 1278019)) (node (lf 2886000675) (lf 12618104422856248573974) (lf 1720444884563509310) (lf 136352864600136)) (node (lf 106114751733905) (lf 105785658228184424664121374) (lf 3359035) (lf 106114751733905))) (node (node (lf 1302673) (lf 13758963909) (lf 8855486620552901755048) (lf 3187075)) (node (lf 103914654638221) (lf 1712209) (lf 9445818464107210014896) (lf 1376335)) (node (lf 128104447402149) (lf 136903762043081) (lf 141304358772929) (lf 17046683727)) (node (lf 1556646) (lf 1585320401323032608) (lf 3424585) (lf 1556646))) (node (node (lf 11879587985) (lf 40136939708425) (lf 7584194661) (lf 1277959)) (node (lf 10671579287) (lf 132506252353737) (lf 8523817079) (lf 123157785346106)) (node (lf 15704899755) (lf 9150562459341049888920) (lf 3449251) (lf 126458870415456)) (node (lf 1126004372998013082) (lf 15772459235) (lf 3490133) (lf 1126004372998013082)))) (node (node (node (lf 1613973) (lf 17114325167) (lf 131407277777063) (lf 3506533)) (node (lf 14429708439) (lf 1925325) (lf 110621361578709332567638062) (lf 13892780056)) (node (lf 106113677893777) (lf 121510599237843) (lf 17114816699) (lf 15301640259)) (node (lf 16040583343) (lf 123709890863261) (lf 3522841) (lf 16040583343))) (node (node (lf 110511187435657) (lf 1153027620231151776) (lf 128108608430249) (lf 3482023)) (node (lf 84122774184073) (lf 15906611405) (lf 1657386792662171728) (lf 14228357204)) (node (lf 1384613) (lf 119311441649815) (lf 140204578824415) (lf 14362001487)) (node (lf 864788446912512144) (lf 140202833862871) (lf 3350935) (lf 864788446912512144))) (node (node (lf 1695919) (lf 1026937276964864197) (lf 7449960491) (lf 3416479)) (node (lf 8117288054694580748428) (lf 62128917192777) (lf 9445818463007429755056) (lf 15033761888)) (node (lf 792726454291169416) (lf 136904298930389) (lf 141303419248833) (lf 125358553464916)) (node (lf 66524816023577) (lf 8302034753247350751392) (lf 3195211) (lf 66524816023577))) (node (node (lf 1220629) (lf 1477220814650114056) (lf 893029) (lf 548871)) (node (lf 1318945) (lf 8855446076609906966672) (lf 8523800663) (lf 12885450816)) (node (lf 1351139265060569100) (lf 6376087579) (lf 3227913) (lf 126459138850916)) (node (lf 105565801365660) (lf 1603340847750594596) (lf 3490135) (lf 105565801365660)))) (node (node (node (lf 319495) (lf 35738356228145) (lf 1044962122311188646) (lf 3424615)) (node (lf 31337759301653) (lf 128657491869900) (lf 132507192058031) (lf 125354526933016)) (node (lf 123705863905425) (lf 990910679573217428) (lf 3113052) (lf 13422420040)) (node (lf 62126769446959) (lf 53332690034775) (lf 3211553) (lf 62126769446959))) (node (node (lf 10537279629) (lf 581699) (lf 136904835899593) (lf 3252619)) (node (lf 720660063086346376) (lf 663631) (lf 1657386792527724592) (lf 15436316774)) (node (lf 1368103) (lf 999917878962077846) (lf 1153061709118423230) (lf 15301640271)) (node (lf 12684927125) (lf 140202699579551) (lf 3473729) (lf 12684927125))) (node (node (lf 5435957257) (lf 98531217785703672605851654) (lf 16846282987) (lf 3539325)) (node (lf 6375612447) (lf 101553310987325458780586000) (lf 811091) (lf 16644374648)) (node (lf 1044931881915941000) (lf 136903762026649) (lf 1157561459784024256) (lf 139652204838996)) (node (lf 1414164371814629418) (lf 9445746396616225063072) (lf 3342667) (lf 1414164371814629418))) (node (node (lf 1253525) (lf 8560262142083443769540) (lf 131957302051044) (lf 15033171975)) (node (lf 53328528744465) (lf 5704933395) (lf 206716307161144) (lf 116561118134336)) (node (lf 7449485359) (lf 6510321755) (lf 3162383) (lf 131956831289446)) (node (lf 69823350956091) (lf 1062977070778040516) (lf 3277151) (lf 69823350956091)))) (node (node (node (lf 1188989885118226438) (lf 1441187619047669808) (lf 136904835916005) (lf 3457387)) (node (lf 18143619751945) (lf 7315529805) (lf 8855513644349823500462) (lf 139648178307096)) (node (lf 8265006124671624773784) (lf 1761367) (lf 69826975096895) (lf 123158724870216)) (node (lf 62126769446929) (lf 69825498701855) (lf 3211577) (lf 62126769446929))) (node (node (lf 647185) (lf 55530505183301) (lf 136905372803241) (lf 3449251)) (node (lf 972865490711117960) (lf 1712335) (lf 141303419363505) (lf 12483625018)) (node (lf 15503581351) (lf 119311441764505) (lf 141304358969569) (lf 16107044943)) (node (lf 1343636) (lf 53332690051153) (lf 3227973) (lf 1343636))) (node (node (lf 10805715085) (lf 126457663258823) (lf 7584194667) (lf 3441023)) (node (lf 6375858207) (lf 114912724066449) (lf 2056419) (lf 12482895930)) (node (lf 7181000739) (lf 136903761928345) (lf 3252619) (lf 131955757547606)) (node (lf 11584834533905444192282) (lf 6778806307) (lf 3375445) (lf 11584834533905444192282))) (node (node (lf 14295474325) (lf 8560262142083443769480) (lf 62129856929895) (lf 17046683655)) (node (lf 10625756950164884619280) (lf 14698586323) (lf 141303956185305) (lf 126456722931776)) (node (lf 7449600047) (lf 6510321741) (lf 3326223) (lf 139654083887216)) (node (lf 11732696719070832476190) (lf 1062977070777794724) (lf 3408225) (lf 11732696719070832476190))))))
set_option maxRecDepth 524288 in
private def p2149585 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb5e15b82d685b70adc16d4089802a02221f3c2c507cd156e106855a914315244504185858a0612072c2c301c90bbe15f82ee893f0b1424f43bb85860eea250c2c509410ee616183b8831306244694901840a151411848ff8906201e1ed84068f1b096c209457d8afa01122adc50f0a75000e2ad80028b4f196c2d3406780ce201a326c64d0f1a23623dec65b0f7923f617483ce8b9f0a2c24685cf0c92188247dc08f039123e61d7853a913b227428b48f7811a0cda47ac4930a6923ce1d183a10fe916562ca804491e30f04132832091df11f420d40fd808a03f42cac5770c8e1652476c49b0a69188e12d83368afb188c2be4839892a20e446248eb884e12542664333875e0d04199853691d30bcc18348e7858a0b0420c45658aca193240cc1c9038e022c40c48e58276071a157c4cd099e0abc22982968be3139c2f842018406080402848e389c214ca0d0c1a70341115e29c8537058a115c0e3813d093d1e66107879891c317a431c48df858a0afc266463d8c7a18fc328851691bb0bcc19248db88de11ac3b848d989d213d21c9c2950725235e16784b6886710cc1fb48d589ce1e463c8851689470f9446243e787ca0f9c25148d388b2059a468c1ab00620552467c6510a2516fe31b85be919b13ac27a48cb8c7a18fc31548c981060c922b7c6370add231e1af844300660a02462c495082517b613583210bd2170a2b3c5670bd9230e19a833706020eea2ebc7a50c9516362eb828a8ad316342b484f89183141c282843d0aa922fe07081c8917b04dc0e648518c9e214245dc2d104e1038e0e581c90316038a45cc007037d22de28a84e90f2122d6326864f116718ec27e48b180561ca2457c465115b210c27e48ab914620bc28b48a98c1a0fba453c2f304820c2440483ec914b07ac0dd48a386fa0c1a450c43d06b2142244fc137039521be120886e87fb08ec22e83fc913b20bc183489b8686141244cc2cf112d224e21f843911261dfa44bc515112b1f8425b489388ca1dd2448c2530811223e30683ec901b144c306c80d0c19163e23285148b1718fc2c5456b8ad6163a446c34f0a0915e62bc804491170f6c202488980f6221e09781be910b01fc0de488388561402440c07d037921fe16c80450bb2191c2bb487d82561f0243dc13d038d21e609881ba8f3f1e7c27e4877859e0f1a43ac06f037d21ce09787c090e304ac0df45d18ba20a2a437c3db07d921b6221886b86be141a434c0f9014d219e1ed846707dd219612087b890c7090418648618696141242fc35d0a0917c6274877a8ba7108c1fc45618be20a2c2b085d290bb039c06247bf89fa029c32186050b19041e08387be90b702340e5485987ca096c2108416903b207428a485789de0e6c1be88558a4e214e40d851690a3193428a484f886221362a58502909703e43f585148bd3196c2f4484983d206ea2d6c04503fe15f431185ac908f1194422c4f510871e3c28a40e581ca019c028484187ca092421083fa907f09dc004827e907b13a427c483b8346014241cc4df0a6906b60d681a500a10bae17580508b9b139c27b418580ce061402845598ab217341454837811a096c19a412387b60fba08fc11f008e048a41ac2f3064520ce137805704d520c628b87b1044520be32885e38c7e178a416c483095d20ae2e7828a905304c40e04827826206fa412c3af0a6d0cce270833290470e6c2934821841a072240fc4eb09f12076293881b8fb2192a3fcc37d078d184e3fc8612903304ec028481787ca0fda40ac2110391204e09e81528acb159431d84f49023143c0f3479f8f3e089a3d3c7a7081116ee2dd8226901f05bc2cd8514901b18bc329480b87b60fc22b4c5690c852026306862f0bc9201e0c180e381c601422cdc6530c5e166a0d0c1a100a1182632786088acf159c30047b985e60c222ddc5bb0f7213da2c8c6490b212016098872086ab0d7c1aa87548c1718fc305480386be0d243b04801887604c40a947ff812207223fec7d90bf91fee19e85048ff3196c31347f7890a11fc3fac045051615e432485ce8fe7071c0e580e901210c46271831107f51fc61c683168fdf10c428047ed883e140a3f5c7b1044d16e62dc86038c0a180a3f4c3570a0d1f9e1e187e58c9a193c2ff47e3810206fa3f0c7af0c511f1e3ec86268cb31f1c32c46178c7e185a3efc07b0fbb04d40df47db826a06ea3ecc65b0cb11f5e30b863f0cbd1f560dd800d801a06f23e9c08303911f4631f863c8f9f0f9421184148f9b04f40e3841708320fa40c784a08f97197c3e4c63f0bd91f1e32d85b08f8b0bf4198463189ba145c318865b0c951f0e09887c180ee06fa3dfc11700a11ef631884dc8f77011400f85770c8e15b22bfc1eb0381158e02285630afd1ee62b586448f6f08ec18447b580de06f22f3c5690bcd1ece07c82210a2e1ec62d987af8c9e19323d6c3570a09019609880648f570bb41e947a988de14523d3c6070f4b196c3094065886a06ac0ab8065099d1e8e21f85028f4313ec110879f8c7a18fc2da455f800601142ad86490af11576001855f0ab91e76317860c8f3715ac2dd4799842201422f0c64f0bc11e5e001828b0aba18dc2e8479585da06ac26647938a2a1e4627b878f8c9a1e36327863a8f17044408180508f1310a409e81548f0f09041824785825e06ea3c1c19b043d) (ReplayFast.packedGroup 6 0x14e40758814943f10e42814895912a146a50ec32d039126ce3d289b2943707e40fd87f49433110c5084a1788be1452317c62f0a29121e24384810fe9285617988ab86fa22aa509c43d14230d4c28347e78fce145a507c7d90a4d1f963f28516941b10b420c4a0b8a5a063c1094a098d7e04bc0df807d0d4509a60408886814709a4051830c940f04dc205427388ca090416a80a304e52816232889694070d1c4df4a0188d6146a4ffc3430a0d27f628a89fb8c1a21ba3ebc65b0fae102a2ebc5d70a2927e6036808693ef144c3f283c08acf159c190488b89da120c44549f5879226ba4f9c1bf025620341f749f180f606fa4f7c483134d27b62a0850493d7271419348c3866e230c07688fa93d304bc0a84571827a072a1fbc3f7122100d602285710069279e17e89ae93cb04f43f949e3865e105a4f0c2f30641277e13584050f4a170a18ac2fd0629277603a81bc93b704ac00d8191029d27661f484e480f301e418c80090175275e1ed86e887e7135c1f949d58f4a10124e9c42d0a05220e1a9888293a30d4c28246138c2610124e7c4050c2e197c4d149cd8bc217aa4e5c80906090fde00883f6939310c4281431387fe0c4c28349c7801e0ffa4e2c5ef0c3526964d2853293870f9420b49c181e608824dfc4430a0d16de0cd846b044612dc30e85b6937b066c235822313771ec428a49b9867a1f124dbc18b031a14d2453c18702cd20ee0d5883a8bcb09041ed84f104a6229c3dc85df0bca1e942e48405094e09aa4dac0eb0121095612a85c10ba126ce44f840893630b9c14049af862a26b6007831693570be417d8796935309244d483fa91eb14442a1820d11e926a627183188fd71fac28d47c78a461f1c25749a78a2a1f8425849a588fa10123cec79d0ca614524d1c4ef0736148a4d0c5150fc212ba4cfc30d124a08f43fa47b58caa180c32885e30c9617a41be832311d21ed435e499d83da06f24cdc3ed09ae0c124ccc2f506f2265e4c48516932b10dc4c9c3590a0d264603e86b6931701f435442d586fa262c28940f785aa03dc3fc432386fa0bcc277839b11460c8c04a83c2931f1504281427386fa0b3c28982730b8e19423d9c37d0f6526362b1847108c60de42c6498b8ca2178c186427584ea13124c4c6510bc60c124c3c37d0f21034e0fa80d3044126160f686ae93071ebc28b4981836a0bdc2ea40d381a607624bfc1770b9d255e249850b0a651cee15e82b907b20f944ab873a92fb01f44bdc13503810f7e2e883df0ab925e633386a70fe907760d981dc92ef03e4113497589ce13d24b9c4630a2925c607a82268ac315841c1496f80fa1aca4b6c38108d2144a4b5c2b705760f024b4c239046a0c124b3c2b7057a12ba4b2c63b12c71ebc49dc46b0a2902a6054893b0fe9258639b870f0cf21fd24afc8810d4108be1028538840708cc101822e8f6b07b43da495d840a08ba4adc2a30b19256601a816a92af13a42024955840a071a4a9c08312a308140e4494f81f208824a6c72d052d252e17083d2929313ac41a494785ce0f4a4a2c7d3064522f60f888bc92870dd41e14013802a004c055493f927e16d24a0c29d05360c3249fc7d109f924f615b82bb07890a8e18382a3061124ee11c8235061124e607881f50441029e07880dd014d24de17a836b060d035606a80d70a4d24d615e82bb0a4507f61cf81fc926706d400149318d920a5a497c1f70cb5080e10181ac925b0d64408492b83da1f52494c1f10391249e24184ed0a45249617a8375060d07f60fe852688670914219492380160342490c4ef0ec1247e3e384b0815b006c056491d80fa1aea48dc32f03950eee37a82968153005400980a8866b0eec19a491983f207ec2bd49178c12171248ac1f71045244e07c86b2921b072448681ca8777023c1dd833092230f9420f83f8921f04dc3f9490d83160502485c437068e141a484c413082e063425047cb8a461f2c190490788fa12c2482c1f7043e196432d490385a20b2432448d388020502411c4ef104520ae1a388118856141a32dc4ed09061492327c3db081119261cc839f0fe9191e17b83068c7f109428146378fb2149231ac19b096d140621285008937126c209455f8d8e1b0c2af463385da150c1eb462f832e117c3fa462d85da150c267461f8c72191431d87d90f361ebc2938221043e145c06b836b074a01642b185fa88b7126c1f4845a8c0b083440845f9804601aa2d7c6d108ca1b52130c2c104c10976160825c84bf0b0412f42598572096212bc2b904ad095615c825484b308dc12c4257846e095a12ac23704a916962d785a48aeb16bc2ba428b8bf20a2a2d0c6370b41166631b85988b0b18dc2c245c18c6e17022dec6491055000e32480028b0319242c045738c9215ca022c647008916762de859c89bb18fc26e45c78c7e171a2eac64f0ba917be30285ee8b9718142e545778c5e15da30ec62f0c59186631786188b9318bc2e444518cb6114226ec63509b9175631984dc88a3187422845778c3e1142145c5d5051501162bb80448af715ec02242af91be0aba2e7c2bd0b9d1eee00987ba91a3110446848018066200209cc0170271021e00a8086891f0af424742d9856e0b62246c2bd09190ea615d83a8874b0aec1d243a785760e9a121c2350485007e009801e84b3006412c42578032095a12ac01904a9)) (q (ReplayFast.packedGroup 6 0x81e119822d040e0402309c5d703920cb422b409d813a0c9a0e2c5d70392069e4da845682930ca425282050bae115c16185030c26069c0a4805101d60712309c20508ae141411888bf143a1ffa28cc5190ca2178c305899a896f184c25742d386521e8c34d8a1f0d2e11944e986990a0a015434582d30d2a0b3c3da86910ff61a4c27882530a2a11941ed864b0ca2194c3d285c70c161874204827110ce12dc09b89da8f6b0df4406886e85a711941ed86890cca1a341a7889b0d221a4c120886f05e613c412986070c1e182c48b85e90f4a179c32882cb05a60c941908405060a285c06e848514750ca602a85410a7a14fc194868b0d361a54167868703361ed23fcc2cf06fa225428d821d0caa180c3fc448b8fe604dc245432986520154474812f037e14fc2a0891f125202044b782cf0d4a2264357492980fa06fa48fc98b037d23a629e8725025e10e429e8771085a1ddc29f8769037e02043a9837d094e194446d851a86530154194489981f2215e3fc8807948e17fa194c12f06511f8653c87228b37166c3b28a7b059e1ed623588968b37119453c876714fa2262194c1bf065e0204283853f06c606fc29e832900fa166a2ebc13b041e071a2cdc59b03750ca61068a1d0651166e2a081ee894f0f6c12085e30c162894431448b89e211941ed85d708110ca6287820d0ab6071c0e4813b0652127c22a84e488a30d6429f8508882b04f420a81c7039603a4505440d89da120c23284a7096207c431381c70f4a04dc40341b18fc2144a093c3db09da1e943fa857b08c212242288599081a049c09c413389da07e42458524805700ac099815680ab06c4221805513261a52253c465123d01560d8859b0d3e280c3498055088629ac1cd84ef094e1f2441a80831252215a253c37d07361944300865f0a260f0425389a28b37280c0d886930886286428186910a7e1a54097880e836301545018a71088613cc0d8850703a228641ac859f0f6a299c37c86ef0cda1bdc37d837d0f0a23a40378003037e1a94095813103d61bf4504846502ba14642cd81688f6b110c02a84a50a3a2994221850706b2140c50c8a030f0a07b435986af03da1ed435842a189de0a82474c37d11d2178c3288a0094cf110c4c7812f14ce06ea4e6c07d13990a861cd82a094c3062429d41b180aa2a0410a84a5025e110c50181bb037e01f453081c9038e04ec048802b008e06c40ab4a8583d606f2541c96f037d2a0602a8215094a110c53249cd825e06e202ac44300aa140a150c2f30542028404d89cd1145015e0f5878480ab015c02a4a7584321f9a02bc12f00ad29ae508869090ff06fc03f8680901f29ac0df42a186fa2a0202bc4430a0e06fc50c835912de01bc50a807d0d5d01565018a7108861a4c53a875f114228643ac874b01f20df402a875b026206fc0378517148e19442d985890bc6088c18681f1047607241ff80830982029400d815680ab280c3af88a10eb20df451a876314ea03e4397826300aa06fc03787e7148e0e7c2d985890bfe088c1e381f103f2072404180a500ae1eea02ac12b04c62864501875914ea1d2c33a872f01f20df423787a90fce203c32b8655073e1e6c3018223078e07e402a82a110fd29c60978a7095030f0c2fe85ff0bd2178441a809711d129fe0cd86f694fb066c37f49f380de27ca53dc19b0df929e6232879d10cd29b653687050a7a1c0253bc5490a9a1c024e6c9cd106929d637c854b0ebd1ed61be85410f6a145a539c1310f521a5a538c191088600ac0ab4a6f89da23fa536c5410a961dfa535c06f142929a637d854b0ed129962838a650a05299e0f686bc94cb0d642aa4a63858a0b0c2994a0d8f5e1ea216ac06f05a90c2e11c82350615204e01881568c6f15f42c980c103b1039e07380908a5b0eb42868536894313b42418515134e192c10b863688230544031815282ab274c09e842d0822128440984bf02a912861f481c70a5a128248dc13d12362832409c13d085a239c50681cb038e03a40c7802300a10cbe216850713a604f447381cb038e03a4409832f141a14b40c787cd00a220ec0118788902704f40e5842d0a0e1fcc05a812f1025298610681ee8d5b1ab414b43f787ca107c484841308a60fda52fc42d0a0d273e12984ef0736273c26b87ca885f10bc12d841891c70b0416182c511c60ce252ec545040a08b252dc4610a290f7e18484d707d90f761ee83de915322a43d4449d893a081c29a4a59811602f20b9c13d02aa02fc05d80e11075043e0bb8173080d040608781008f1b12441f4878c94af06a40a8410182020142175c8eb01da0baa3dfc0ef0f7d128e20e84a281db125429980ed0a692956265853905da0ecc0284a5381162052528c005037d293e19e8506949b06440aa4a4b8a7e226a524c42d0886097a523c7af148b0df428b46598cb2253a521c5f5074d29061bb837f0b7928fe07c8a3d86fa0f0a3fec5270ffa0f0a3f8c07f0fe1000e038800294770de43fa491f8cb6120c48f4a398a7a140a51bc5e911b9245e1f6891704d528d629e87a2946714fc42f4a318872141a416c5130fc220b2517c41f0a0d28b62a487ee8faf120c3eb4a2b848217b2514c5410f59289e3d785ea8acf159c1e0439d873a0e5c3fa49a5872a2692512c3f1144701bc4384a2184a60c922dbc0f90b6d12ee10281ad0976) (ReplayFast.packedGroup 6 0x13a40a988e70e7929a603b81bc94cf0b04161833b0f8927c623787a90f2619440e7860b0d1e21bc091872d025627c2532c07d03dd070e27381c30a861d22531c0fb0ac52956008831a94a3139c3c7c78f09ed28ee3a287410d9210d421487390e7a28de2748842940301fc4ce48e38c7a13f2421c5650f51070e16082c3058a139c27484eb0e921cf4398853914c6238c26f81c3083508be2a2822e907b1fa41a5872d04ae1cc23d3c3db04a61e9c43745b789da095c3968a1909161c6223cc55b0e91054e27485b6815f1b243a081530e8a02bc41e845d05260a3423c8843140128960cc87f494031d1450087350a8625d43a44a018e8a0b041de85530946237e46c873c907b11742a2874909ce21122dbc13d0e7902be3a08293051a02bc37a8a0108f102be3a080af02a61d1422e85b70e7210d446f8143107a073c3e0868e907b0b0442185cd0e92128c41e873c8b6f0a4c14683eb08f1130603b868e82a71d04149828d08f210fc50f84c10b6d02be3a08293051a11e40988293051a11e450786f5086a117451b8745144a237c0c881530a2a195c3cd81cb037e071c05781f10d1e073c10f4a378f4628962608150943b03e43d04a0f886a04c452b4a0b8852239a500c4350352237a4fec4ed1089276e03e86ac8f6f1dbc3db8764939f293c508825c938703a41048050936b0d641a1825c9367087c4d5c7b10f51267e32e85249337210c2e6498b8ee611943be4279850209e4215826092f31d7c232875a923711941fa490386960d7c12e43938f021dac2a1877c851f0a3c1c9464780e2191a154c4cd0552131a19cc25f06711e3e3c787a891e71f4427d48f186fa0c32474c7d109e905fe293817f0a4522fe01b80d08b0f15f42c380889133253c50785b090ff01d454245958b2a03fa317c5cb04d5166e1ae87b8812f13c404b4255846e09522bdc42d0b3511ee287850b0a1a1b8212bc37d0a2e192c3ec89a30bd20bcc277839b064219442f183050caa180c478882302fe20d406d82bd002a0f0c1e0805b0af6170412b829b008a176424182d888ef11dc147847a8987067c317430b8616267a25dc4c3097505ce214817290af150c52a430989e20c22119c235046520de15d8902890f0af4243439d85760e72418c2bb11e51f2e27787ca8c930aec32442558576095211cc2391355203635589788abf19a42af41df8366077a3f0c349106d10ee10888be805710ec015443388ea10ca3c6ca7714d1126e213878c88b7142c22d43e987d2126a370c6e1052d179e3a2829683bf05740ef430984a60bcc1ed824107e2181c30785e90b96179c192826f0612020c00d806f01751ee621f85490a111ede39082d30eb51e5e09e879684ab0e6c1cc82548f2f108c4e1468787b2135c3db83fa8c2b080447d8050841304ec10481c68653008c0ab42d38906273a0e8ca0d0cb907160e287a30a9210fc02a83290a0d07160e2843f149e0744396843f05a507460e2843f029207443a482d3825e16dc0dd81bf107601f447d820b03dd07460e881f10f46152421f8055038e23ec09e86150d0e1e5c39a82d28f2f0df421f812f0b6e06fc260883b001e145c1ff8651094e1ce2343c43f0e320b4e41d85b683a30b4c3d18549038a10fc02a81d10e3e1a1c37841d18f4615240e885e5825e2a0a0e8c37d10a610fc2f2847d0b360af416981c50c2a13b42448527073210fc0e842d5847a0c320e8c4f30d0e1bbc0e8859f025e16f40df823d08e20b52343c37d01f216dc0c888308bcb1e8c21f852509da17942cd8615825e184e4c881be8bcb10fc25f85b7825e06fc2d0c00502ad166e48d850685a30b4407d83c689170f6c44842d382921a7c3d185490d2a0714343843f00aa13cc0e985070b3e168424582d30cba1ebc539851710fe0df4348448b8d1e199434681f1123207240e3805302760144047832984d20d8a169c43f0a0e152434a868b0d121a344118693067a1a441be85170ca2178c09781bf00de218c18688a3124a1a5c11e84d305a616f429284890d310b4e21f813112220f9426083fb0012055a119c23f0f2d025e129824107b6025a116ca5102a5025e04b840881d3072c07481c6812f185430d85e10bde1ee404b88dc838b152c3d1414982920ca450f8055038a08b451a87690e4a274c3bb83db08de1ed43a98081037e04ac45441c58652287c0a4822d00aa28d4281850513a6226c392834f0eee1d7c3a983db09e2094c1208233037e01bc0e287b90422177c04889b2846704ac0a383f10396181c0418a36845b28d43b8414985a60ca450f80550a0614140a4822d0dfa08cc44d848b037e051c3f94519944e1452245ca1f04e701f435a42338e421d9416780f904660d8c04081bf028e071c0f885b684670cf442b874e845b0524194850513a612941698055045a0d0c19e82330e3e1bc430980f903e226f2119c46504661d9c3a6886f0c1a24ea119c2cf04e629fc502422d82920ca411680550a0a0d3c4e98a1f010206fc095859b0fc108b619489d300aa08b439186a914f204ac494422d80aa0b4c19489d30a0a05241b1822d0e961d44129848a845b11944e9822d13fa1d72116c24108ca274c116873d0bae1adc3c58a7d0a2a1464502864b0ca20dcc16385e90bc6182c1e987b907da0e5404b84d1106908b643784f10bca094c3038097146d))) (q (q (ReplayFast.packedGroup 6 0x1bf2374c6cf0db21bec1af8075037e21fc09a84f50c7218ec3ec87af0f521d6c48a86e88df702cc03a86fa86eb18e427a429d87860a741ba85bc907707ec4e048198736278200cc0150032237433a480386ee0dfc235881886c31f6448a435f86be02c609e81cb0162221a1afc35f0d760d7c3c0876b06c2200c12b835486c301d4381876b0f020d843aa833f10fe06fc3b08a09122a19743d7882f8f5204d43b94361860602cc03a83610df7023405b80751171183603a87dc86bf0d7c35986bd06ae1abc1a583f584ae1b321afc35706be0d2c4ee807503d602cc37d81bf141204ac3ee8007016e020c417871f0e9a1d94120846f0f5218341fa482f8db21c16366839b122a197433187af0bde20d43d4874e816b04f40e580e9016a1e2220bc13d120610b420b46fb8e0a1be437d82570ded20b636682570d9520660bf85cf0a4502ce059810b8216038a3f0c5070a0a10942aa462381f20df43d9851f8a3e1f9a210c75709de1d2a1f4c72909de1c721dbc9210f0100961a4808d04b61f8421088590c460fa4180813f076e014401282968ff3142c476411588d62252082c115020a01423f1c77f09de1d7a3e6c76d09de1d621dac50d076a14ca3c4c4790f111e4e028845111f50b7e22882de8f0f1e4c2c743cb80de22aa19bc451038e072409f808b00a100be017805085df134c3c3414b80920bba05ec35d0f32023450185070a0a097c19b83cb10b6052c05e4799827a216a3c9c241111d105e20b8419038e063c0aa478b889625fa34fc69f09de1a4a3a4c70509de1be2364c6c909da13bc3ae47458d3e13b434c4741827a255239ec429092a1062106c20d10491ce606f85ac8e6b1cd427484eb0eb91cd63b084f10ef11cc603385388e5b125421384c48e3312640284707848e0f4237ac9b702811b8639484430db119c611d86708d931dec27887628d1f066c4bb467186e60c7230ac6b109e21ada2f9c77709e21d7a2dbc6d309e21b32136c1230da5027e04f826c8aef0e543f3404b8096270a0d0c04b0341081e02582068a8b012c30a42eb80960baa260c04b118512ee02584ba82e7012c0b944818096215a080c04b020111e6025883a8407012c101429780960a5a100c04b0401019e025806688a3012c3cc42df80962062071c04b01c506b602581ac820f012c083428180961f32028c04b00a1091e025878a804b009412382df0501106e23289a0878b10b421586c4870710f428442c593c6072a14ec3c3053a0f12161c56b0f36072c0e3808303e202ac112801b14990b063bc843f0eed0afe2cc8918809f12042bb404b8096013a149c5650a2d0a4609887e2851b0b3c1be882c835f11744e3404b80961b24148829305860a3416282bf0dc2156c3a481af037e066c23581310e721ea420686510e7a182c16041af80960a4c148828d057e1b84235841b0e7a0e0c3a281af0f26073c260441b80960a4c148828d057e1b84235819b058a0b0c2ad89ef0e91054e0cd8152857f0afc39c86c9026206fc1488293051a276a15fc04b08ca1454328860b0fa2106c15f8745039e1a3c03b82c111bd0afe20d804b08ca1454328860b0c961f6436482bf07061cf41ed8a79125e0fb40958749047606fc0a480811466231c39687350ff21c6220dc04b08ca1454328860b0c961f64364841b08f21cf41ed8a79125e0fb40958749116e1d14040872d04821c642218a0308a21cc4407873488f3012c1c188af0e89106e02584650a2a1944305841b05821cf220dc04b10e229e2160c6c905820b1409e841b07b221c41f743cf84a60c821c1c6c9027a10b4473436d83e20c4e10f89630b6508ae2358792835f0b0c16284e708f1054e23589a6815f09042328305105e144a027c6f505220a4c146892b0d59012e0a98741058a0afc057804b0dea152c0d784c48097012c39c8153015e1d0415f82c5009e1b2421f84c9098a06442a4853d0e6a1d2423789b30f5207c4325884b0f4a1a3c505873d038e072409b808d0b6e1cc20e1c083064d013e3a08153009e06be21f86c8809f054c3a082c5057e02bc262853d0e92152439a86c9038a20f4283404b809602bc3a082bf058a054c21884c9009e13142a581af0e82054c16282bf015e10c4262854b0dea152439a84c90322070c09887c30d1e25dc0df85b30626291c39641c38e82054c3e181c482a71d140578741057e0b1451d84c904561a3c0a981cf0d9206a437a415384561a3c16282bf015e1d0451d84c509921d141488293051a070c39a81530dea15143a484fd09ce18ec35687af130e1ea43968739056b01fc3ee41538322013c025821501f206bc0a985ba838708ac34782c5057e02bc3a08a3b098a13240c887450e0e19c415a854f0386150c37a874909f20f3c46a85bb0c72191431d80f501e217a43ec879b0f5e087c28a897303f211c43fa856306f217cc31283bd0e5a0e0c533834d05120db41b587310e32148c1908253091908ae16282bf015e1d0451d84c50e8a08ac2a781c30dea29ac1ad89f1058a0afc0578741098a153c02584c9009e06ba4f8c7190e82282c39e89f10f861ce2505c13d141529ae1488293051a1b24356810d00ea009c05f43cf857e0b0c46a85bb06e603bc1e7422b858a0afc05787411476131426482c3058a29a411585530ab608ac027804b035e07bc03a888682a7) (ReplayFast.packedGroup 6 0x28fc1e3806f0736291c44e85b30b120bdc4bb886900ba00520afc37d011204ac28e821500e6199434482570a2e1a4c32584070fb21a2c0df806f02be28240fb817b0a4d05b61be80890256085428e8073043a03e4150858305760e7c0b681bf00de145c523889d0ca216cc2c485ff0cba0bdc2f18223078e14940bb805d0956005407d80a3014908761be80890256085428e80730cca1a2412b8693080e1a2c2c1815f141221d40bdc37d0a2e192c3ec81f70a4a0e6432a860305a219442f185a711460c3426d823d03ae121c324817b089e173a0afc12b037607ac34040898a3a085416c807306fa02240af82570a2e1a4c32a84070c061a2c34181c50d36155443b82cf143e08745028696853f01f43ee415f81120df428e821505b201cc07c82a10b060aec1cf839902da145c32586570ca219542d387d90f3615ac2f186030a4a088c4b48647078e05dc02e84ab01f6028c00a80a502be01bc50481bf042e0714098867b053e1dc210bc6690abe06cc31b4015802a161a0b6c215054203e41be851d03e2085c0fb85210392282428b80830cae194432986550ad6178c30e8603078e057c23584b082bf03ec05180a500de06f40f586a1038a1ae207dc0fb00aa071439240fb8d9a101c36240898a3a085403980fb03ee28241f180fb06fa03e440383c7011201741854089947e0e6c1be80f9078e24f40fd81f90a2e195c328856b0b3a178c00989690c8e24642bc856f0b0a022443480ab0006007c1648837006a118c0af816c880f0d1c460430b8a2e1ec44bb40fb86fa147410a82d900e61ecc33284070d1a095c28b86930c96195c328865514061f643cd85e30c061a2c29280fb043e20ec23e81770af61a64244812f10ea0c2a2aec4cd099e11f422e84610a49101e039868287c716a434042d980e60b642ee81f103ee08642b481cf0e861c4c33e8a090dae0df415087e70a2e1d84290864b0ca223ec0e382090f4a178c0288137027a191c0298779123215741f184068bbb154c34780f9039e1d0c389867d0dae0df43fe89bd0a2e0e7c3be864b0cae19543ec879b0c06149411183c708fa06440c98199058e0a7c2ee84cc8d1f01cc2b4c69d07eb0df414943f380fa221a16cc07305b220b40f881f703f607e41f980f90ad20df44c385170e861c4c1fa8a090cae195447d879b0c06082402882270d1e014c01181910efa04bc14f81570bbb10d43b945a983d6003445244619036144a16cc9870dad0a7e2b185dd06fa16a41e3829f0fea0b6423086ef84821bbc289429f88da0a7c467482d8f660fce4c3869c823f01f408f429f85360a7c1f9481980de25ea2b4c67d0ad2004a2dcc5b90441203e341888700fa1a0220ac3e50829121e29284870a4d0dee4b98a24859b0dec16683c6890f0e7c243480b826a2102401c5cb04e11c163ec865a85a70b4c3584315935a0c52381c34b0a0a141c21f85548ddf19441f9c60b0bc60fcc182463588ce0b3c31a42258d52280c35840fb81f6089436dc05d078d14a615e82bb0a510c1e18381be8cdb177c1824663885621aa2e4c0750171160e53a88548b03004413e40f381e6298a1f8c12b07e11306120880a860f004418c40dd88de22a203cc9730a2e29042bc407380ee221c03c406d85e6094c27a86390c7617a42f0832506420c1c06e806d13f201cc2c0858280f301e436c4403948e18ea07ec5c90c8101e64398078816311e40d5808b01c62962043c8ab09e901e636780870162141c28287e10aaa10c421e825f021603f436080790d410f0e0e481c7010604dc1e1407990fe2824366839b122a197433187af0bde1ea43b7872104a60c8419382f1010601e207ec0fd0dee1bfc37e86f10df2203c095830881fb1a8403a887f14121c1404180fc8387192c2f481c311290f0e245825313d50b4e35b86b905a61aa2126c5550a09042e04684c0810f021c36740fd821602e2043c0870162024c12686f30dde19b4381829d0df20e6c27a86390c76190c3ec87af0c0603f428a897310050a7603b8060849b01dc05880610d9a20b40de86a103d61afc48a865d0f5e145c3d483730da2093418e41fd863a02ee00881be810f1b3c05d808700ea1a92043c0bb0e061bbc37980b107861b6c03086f90736021c37b81bf025604d437e84f50c7218ec2f487d90c12208c40581f104760c641788944810f0e6c04984f50c7218ec32185e90fb2180c0fe88191292268c20180830912260405c808701de0a742c143c3817621fc35240bb81760f0c45e807b141202c40308761122a19743d7882f037d22f605d807b078602c403086bf0d9a175448a40bb80ee02c405d43f584ae1d8205dc6cb07ea018604680bb0172018407145a98732250a26ec4dd0b5122e63d28a068f6f1edc3b848958fb22252455c6030c8502c643980b0912b17a43d2832109ae149c45e840890b7252442cc8e109f11926292813309121922058c6d901621b0242bc1eb0d4920f603b87dc8df70f6c12089cb07e102c636780b10dae0d2c1ab882c816302c4365833f00f61b340de85d5122a1ba635f81eb0d411756474865e81630c0c058882c878721fc35040b181620234486435f87c212242ea899e830f1d841ab874a82ff078c0c381c681fb05fc1e183c101aa016c07e4187830e0502058c0b10d420d7c03a86e9037e13d409a863b141a)) (q (ReplayFast.packedGroup 6 0x8aa00fc01f015508ae11586d687bb025c115416d91e6197a02bc05d0832065c1ee816d0832015c02e83eb81260c34098861287bb147402e841900ae05b422f83c50d3105b620c805700ba05b42a48a1e82db106402b805d02da0fac2c3846882db106402b843900ba27fc0b6422d887204c4116416d80ae10640b6813112521ae20b6c3dd02da1c142d880970f0505b60fb816d07bf157c50443dd8aba1d7a0b6c1f102da072215fc2f304820f6c15f808b00de181c1f881be857f0bcc432808b0bbd065e21f856e80af065c02b426f88ba13120cbc419087e160a045c2530bd22324045412584820f7c1f6807107b902260788088802f120c232851514f210344d0864b033e065c15b87a50fb223fc2928017024a0afa09cc5990271015e20c805d0a3a015c3b8826f05021dda137c41900ba02e42c3872480af106404b805d0a3a015c504826f0a520a043b74529842a29ec482426f941207dc04b858f0cae1e6c3c140578a52015c2c3851d035e0a04391405780ae09bc2c3c443132509be13787210b0b066c206426f81721ad20d7c1af025609ba288c72f05e60ae415e82bb0f95106620c805d11420174362854905b2140c369843101721b420f0c54910bd05fe0e3817f03c21444453458380ba15be2a4850281af035c2ca44198ade017428e84188adf1b4c2ae86d48ad326440de455f8b521ae22aec48302a5154e0f587da8a531ad40f5827303790afe15f8138896309e40a840978962025a09dc44108f214a409d81508a53110423c881300a106e613c81b8812f00bc0e78097099309e40df44b1805e025c0e7891c89571b5c243c131088f24740df439983d61aea0d7c1bf00de111a04bc02f0a3a024c02e8097038a015414081af0e461c941cc8469900a247a0d7c02f0126017404b81c508d204c40df81af00fa1ae20d7c02f00ba025c0d7846882db071c041813702d906be0178131037e017428e8093038a0a044c88131037e10e40d784a088d3147402e802f012e085404981c50502121c23481bf025609bc3b78a7b0906236c4d344878eee02e43b8446980de00bc28e805d012e024c0e28281088e1dbc23584a0888f119412085150ca2178c30583de812f147404b82d9083324b41cf83c587ee26d4517439f8d8a1b5436885af048209bc28a812b0ca206fc2f1860b00de0f7a04bc0930da60e7c2a488a11392226c36286d10d9a243c04b439f8da61b54250846b0da9041e09f8107073d02e63d4846f13f5022e3d2889f0c9d016e28385050a92111a017c80f10e6203c41e880f00b611a402e808b0da21b14369806d0d9a0bcc05c802f027e071c0e58183031e020c42386d505ce109c264841908ba094428a8a27064902e603a86a08117203c02d84690da60f1402e402f86b6041c05c80bf011600ba1e2c6d7078a0d742834469907a045c43988430da1045e439811688bf0d745184117822e11a402e835d145e1f7403a86b6822f1b5c02e835d053a017442f85490f8204ac08b845f0d7209bc35a445f8f820d74086839f800e02fa137c24108ca1e7448d411780de01d435886b50d7209044328809123501b61a2829c80b7045c40780a500ba057c22f805b024e1f0c02e856503a60d6c019806d0f521dc20e9c7a90e41049e393877d01630d6c019806d888204bc058815680b7117c40787c30802098c12f880f014a01740e984f50c72191431d86430bd21f643cd86090f5e172c29485270a4a04cc1ca8489073e0064093810d00ea0a2c1798253064a01b40418381016e006c1378271046a20c40cc805b04450a2e3d4875a824f1ad435386b1048221bc12983a1074611b4419812683a7045c40780a500ba1dcc0e985a30f521d0c389840104c6097c32586510fb2182c293852510de0e54244846d073e0a2c1d0876088bf203c08b845f0c1a1a82234c60d0d75117e36887a90ca21f4427a86d6873f0d1447b430b8a2a194430587d110de13d43b9415f8cb6258c32e4117901e029402e84f306ba141c1cf80bd137e28c452481d30b3e017442f85490802057c179830b0e7e1c443b88725022e09042ef864b13320c1452d83810b790c2e1cc870f0e6e0c2a1cfc80f073e017442f854908be1dc430686b8822f217c2a4835d0bd21f64293839511ee1d7c129846911ba045c04180e288d3094c46e80830b921ae222fc0a509e6196c32e87af12da145c50b86c30d8e074c1bc85a50b190f8e17983ce873f017442f85490daa0e6623284a0861b04f452f83430fe50a062168a5f136a0a02185c65b09421974234845f0f5e16f417bc3790a2d0b662a4863e859315244e4416d890605b2150c46510dd057e4bc815e82db094c46e89c508150296052816d14d109e609786d682db07dc0b6823d03d604bc35f423d825e1a8210ec46b0d7105ee223801104f105b63e080a482bf1d7c250875c814b07dc1f1868480bb0174051c5e50d9d022607a857880bb0224095805d02f605b202ec51d042a057c2a9808902da073c1be8583073e0a843b086d70e8619f438980f9025606fc0378517148e19442d985890bfe19742f183c7058e25040518525044612ac0c8805d0efa157432484290581028e0f881f9038e072447d813b01060144052805301461eea0b6c15f042a1474347415f811204ac0b6815f02f71ecc07c837d03f207ec40381bf127a) (q (ReplayFast.packedGroup 6 0x1c9c3a187130052024c28e8761076e11bc3d4864b0ca21e943ec860b0a4e14941d0810713ca1de2083c3db02660f7c091848907da04b411f8106827707ac07440dd802e1c9c0f8887b0ef202e405ac2690ea902ae36b8017802e02ac14880ab002e0ad435040ad87c21012055c0ab002e00a428e8215016a037450f81310aaa02b443c810b94ca06fa056c1310e9a03e421c81bf00de024c0e2850706c6042c0f8820b044211e42da81570b1602b2085c8fb08f2168206ec05709da02f421c80930a3a085450f85070aaa0d8c0e2862302a902d605580170d96015c26987dd07961b3a055c017005202ac50481f7012602d416481868157024c05580dd016b10e428e82c9061a27fc36480570e361d4c3a58751016a08b206ec2c90d9602f406e40ab83e2024c28e80ab0872287c186854913fe1b2402b87530aba1d42055c0930a3a02ac51680dd017a1abc0f583c50aba15a206ec5530d7102ae1a189b50592147408583f700ae1abc0e481eb01ce05fa025c13714dd005e02580170156147417e833d042a065c3f886b481571d6c01480170da202ac3b2839b09de024c28e82150d6a22140f58a0903ee22640e282810f6d02ae1a78a5f0ede1ee42ae877080b707ac442404b802e00a4055804b0d8a016c197872280b71b1438e851d07d200a404984010b0a016c392871f038a0e6c44c86a903ee22140f58a088157147410a80ab032e0bf419e809303a60c343f886a08157100412f89b9067a147405582fd13ea1fea025c0170052037409d804b065e1b3c36686a1110a1ea437483610c95012e3ae86b70ece22140f5804b141104ee049834f03a60c3409d86a083a71b4c35b81c380fe221a06ec0290802016c1ed858509da074c0f081c301ba0e6c1e181f11131037606e86b0838713b404981c503861b320f0c6b301bb037403f887083a713b43b4875f0387094c1cd81c30f51016e1a7826900b5065e19e80ab0fc2097a09dc07f071a07f2055c33d05fa26e419a83710629005e09d81970052024c28e8215002e13b40f0836303a61d44055828083a702f404981d30ee21d940e2862283a702f427784ed09a6024c28e821502aa0df43118997048203ea0aac7690ece02ae21f813d0af60b1424b8154802f04ec0cb802900ae005c38d874f0e9a03e421f80290126071402b846f0f52192c32b86510f4a1e6c2b582c30c16088409b813d03e21d440e483db0c9e020c1f68267015504ee0cb813b0d96134c36886c50d9e09041be8996832f074c0cb81d3002e13b4085834303c3141c52f8751017a0b0200bc0570e9e015c3a9851d042a0a0400b875083a7061c28e813b0373152416c889b0d91061e36a8173817a1b2a09dc0570d95042e28e8421017a1f8a083c1390ba102d609b8253082900a601480b5020e1d5444486d6820f00a405a851d042a04ec03d87ad06ae1fa40df80610fbe222409586d1021616bc36a85550a2a161432886d30c1610ac1f7825d07b2041c47781528277147410a86cb082e1d4427680730b36117c3a985850e9d02d601486910d3a1a0c05a8507146210fc34b869b0b0a297c34c40b5869e0cf434a8693016a02044138696821714740f0807309de042c3f0834b030d02d6340888503d61a14025c1d1122900b603b81d5005a1ba44af402d816a04f40b9802d0095035e097813a816321cc369406d8052203c0dc883d09ce0174115828900da02c4273805d077a025c27b86390c8a18ec2f487a50fb21e6c3d789350266074c00c828b07c6094c06b852103ee275c202428989ce025c36386690d861afc0fb83a28373203c43f812790e61a82014c51d005213b4093855f0d39049e01484ef017a1474093810b084a0b6428381b9082e0d2c36641b989a61a54234837d148a2274328806f0bc60bbc3ee869682171d14364834b0a0a141c2a4843d04be042a093c69b0a521d7a08bc5250a4e1234144844f089a0e940eb82f309b900a602b869d024e02f402b877d00ba100408b8727084e0d6c03b8029037e00444d8412780ae1de434e80bd00ba10bc09380b9037110be02b86d687d711b41f641b98f861dca0c7c0ef124503a603e81b8817b129411584e709da134428e8215017a0edc3bc86d7027a071c074812f07d6084c0c787cf085e1dcc4c587870e4d0fae35d891d0afd02f6252822b09de147410a80bd05021b34415839f0fda0f142aa40bd894a08ac27680bd0a3a085436486d314061c8c0d7876f143e0fac2aa40bd888a139c27784ed0a3a085405e848a882f105c52f40bd817a157e1db87790f321b5a05ec0bd065e1b34036834b0fc102f636486d3017a1c0a294c34b0539122e22284e7094a147410a87450d3a1a0c140c2810aaa274a234c7450d3e1a74415868a81af088410f805901ad1116252822a842f1b1c10b437b83260dea20cc4f10f4d05ee0bd8444882b13b43eb43f1884610521afc4ed06bd0a0616c828087c713c41f143df89e2122a1eec08f00a108ae02b822b0efa1c4439f867b012e0f741d1c4f90c721f64292863b0f5e19143cd809700ba0ef41d1821f02ee187a1d1c51706f20e0404b84f90c7219143ec879b0a4e149410f83a302ee0dea1eec22b03ee0f7a053c0a7126e02a2115c09704560c4a1ccc5bb01ea286a189c19b062508ae11583dd03ee015c50483990f0908ae36a8057012e) (ReplayFast.packedGroup 6 0x86c07c80f501e203bc01880d112261a9c35884fd104a191431d85430b3a1ebc35c82f712e6036c23581898b1a15d44ac40d183e2078c0f281d50186063c33a87590b5a05c401bc18900a2156c29a807d006e0f24068418f83e2079406181e303aa0c0c0c786770b5a05c40d1c05102ce25bc14788be831f078c1d78a6082db1c2c33a87f481b70e0406d411780da03e40f880310126063c08b831f0faa07ac35e89130d76072429f81c701ce14d40b681e6832f0e041528304822f045c0c7c50f0b521af207fc50f0a6a06240f1406d8062024c03681cf01fd05de0c4853482db116445340ff8faa07540f586e90d7a052435d406d81fe089c2d987af127601b208bc1f1022e1f5209dc76b11f21d8208bc1d503d6029c35e86b300e21aea06ac393104a1d82036c06d0062035207fc06d0062066c06ac0d50fa9037e32b86550ad6180c00987391479036e238851a81ab075437481eb0d7a1ae451a86ba81731d8451a86cc80db01b40ba879e80db1e7c018819b033222d428b80ab12e60bdc0ea81f1070201b406d80df017a02e2055c50f0a2a1b6435e846f015502e61be80b8817b13ac42d40b980b2078c0c4851508de02e436c86bd015702ac3ba40b9817a1b3c05c86d4817b11bc05e80b90d6602ac3b240bd91b602ac35c40b98a8614d202cc1d503d6029c35e86b900b21aca036c1ff0b5a01b42d540b185ee296c3fa838108da146a038c53f1049017606e82a30fe901662a188248063005c27381cf09f219143cd805d044203c410f8059006218e43ec89350c761ebc2f0856b0b4e235428a852506f20e040bb844b015201bc03887a912c2209c10b86be80bb00c400b84e7039e13e431c87d9126a07dc33586dd11aa0de41c081fb002e139c0e784f90c761ebc4b9837b073100c600b84e7039e13e4322879b00620884078821f00b218e43ec89350c761ebc2f0856b11aa1454292837306f20e040bb844b0152203403781eb031e0702018c01709ce073c27c86390fb224d401881f903f618ec3d785e10c8a15ac3cd88d512e61ea41bc838100ba03d440680a912c207ac037882880bb25cc1138199101a02ac4b04031806203d40fc81fb002e139c0e784f90c761ebc2f086450ad623544b987a906f20e044068961015207ac40c403183f207ec00b84e7039e13e431d87af0c8a15ac3cd82270026066436386c311aa263428a402f806201aa013c02702ad00b6016801709ce00bc02e80a582da24d202ec05d077a005c273802f09f2235431c86450c760de41c087d90f361ebc10f822112e606640c980d501fe16542cb806d8cde16f2016c0a500da029400b84e7005a08aa052c68d0d12199400b84e7005e0e8c340807303ee1a14055868280e701cc3a787a90ca21f444ba801680e701cc39b870f0cf2005c273802f014a0e8a039c01709ce00bc05c406d83ee07c403680bd016100b6036802d0161017600b84e70a3a0854039805d0d21035e43d8750817b21ec35f40b994a2005a053c6e503d61ac202bc9d50c7100a60408318802f015c0e9801700ae12aa00bc0570eaa005c3b5802901721b5a014c05700ba00a43b5837d01f2147a00bc0570eaa1dcc05380d7002e0d0418f80570eaa02f43be82e70ee6045c3bc84ed07b61aec09d8a09012e015c3a1867d0e2600a43d489b30326192c32b85a70fb21e6c2938221032e02241bc82f506de18c40ef893281af005c02b8755017a1df40f886d711f6035a08bc25b084e20fa053c51d00ae0edc04b876105e600a41de80bd0e8619f438986bb01d207ac50481f70f5226cc0c9864b0cae19440cc85a70fb21e6c2b585e30a4e088449c83a10112158c2c885fb0c4a068c06081b50c8e01c408b835f0702029a0d1c2f303b6077c0b0800312b5062e44e86310366000a002c353086e092413e8007000a26a20b9c7f302e6050202bc0570fa905ce3f9804d03161ffa07dc19b0da9015e00b80fb0886284400b8029012603ec02a8a0303c200a402b874b0e9a068c50481eb0d5d03ee0b980fb13a2005a0b9c0170a3a078410a8555087a284407dc17301f614120b9c1e1002e147410a8555087a141c07dc017068e03ec0f080290d96015e28e80570c461f3207dc17303c2005c13180290126147410a80fb0d96095c3674173802e14740f08215094a15540b984370a0505ce00b8173088614740f08215094a155450880bd0e9e274c2c2875082e7078400b817306a6129428e82150499078600b8995041228240fb801711420d644df86d5002e22840f0819b043e16cc3d781fc8413005c450835903d61ad435c819b081a204435b41fd802e1ea42ae892d0edd078600b80290126015449685af0daa128436941d384d21b5a0d1c1f70cb224520cbc7b30442087c07880f5032615f42b185f702aa0e9440e41878a2a145c153836b0f1502d61bb8154815704c44524017802e02d424380aa82ff145428b8973054e15820aac47108c61632083c11101c503761bc82f5113902e601480dd0f6502d600b8773016a282405580b90eaa08543ea81c303dd02e600b80dd0e4e02f43be81f71356087c0c880b90ef204f421489e881bb02f43be851d012e13b41db8779027a10a40aa81a3096102d605580170ee6005c39380dd020e02d410480bd0efa055405c877882ab15c409e842907ba09e42084107802e))))) (q (q (q (ReplayFast.packedGroup 6 0x169c2f186030c8e03dc43b857d0af21b142fb859302a61b3450a8397073a000c060816303b9054e1be831f1056242c1d486d30da216bc49283db13e5051606a8023028a050e36786d506fa14f451c89c90a2e109421e86d10ca21b4c25386c481ab008c0f880d5028605140e4853f010614141ac8147894a1b34362839f05e61fb42db86d304a60c942358518828b008c36b41438dae14fc282835902771b5436686c505b227242db86d3057e1b4208fc53907a6126412340d58046292c36b406d848e0e3c3d54035875e13841998338804700040f8809310f6071c0e48083006a008c06a8261026e0c0c3bc83650ec21dac50a837d00de145c0df864b028e051409885810f4a1dcc1ef87268047072404185d70a16143404983dd0046129403680d5829204bc0df806f12de291c2c4886880db08542ab876b08ae03e41be8576804708540498023146a011e1f986b8804723ec2f3877d04f211e41728039004606fc08f806a806b07c400081c9006200d402384a50bae21ec049805f0ef2111c095813114f21dca02fc53f08ae0ecc04840479496011613c8446806b21ec01a8a350a7e161c52587770ebe17cc50f8725057e1dc201ac3bd038e175c285850d0bce1df41c982e1123a1aec0df838f048e051c0a183d30a5e0aa2000c037006200d40e780010dda07cc0fa803b89fa00c438a87470cfe191431d879b0f5e0bdc28b83810215000601a81f1027607cc0fa8001003f017c322863b0f361ebc17b851706fa0e04399870d0cee042a009c395008d000600080f50076073c009801592ca017a009c73f0cf61c442b1801309d213e431d87af05ee055428a4001839e00043cf40138eee21ec36a40018076073c000801309f218e431d85e90f5e006428b838103360bdc39f8152802713cc275873510f61b32000c03b039e0ebc29d847d00be191431d856b0f5e145c28a83810026000415b806c8003190c2e5863b0f5e19142b5831f039e05640cf80d5095a011411b8001046a15b400a826b003d056617b81538e220dea02fc1cf09f900ee0e784f30606024c2a18117104a14dc29a852d072a1254249873509f218e4322863b0bd21e6c3d780190a2e14541b9838108ba037c02f822701de18cc1b3803b008e1ac201dc0ef05da073c01d80478fa602f201dc047052e1b3401d802e81bf0ae44f0872e80bf0bb42a18191099e0bdc029830301be044402f86a70d621adc35680b107c60acc35a82450d51037e279863306ce0dec22086c2807b1b9c07c81cf006205640ba8153007a037c5224159839e25dc52385b282a70df407c81cf006216b44c185b30bfe1b6c4bb413b806e282208bc5430a6e14d41d987188217073c4b9837b12e21fd206ac1cf0c8a18ec3cd87af05ee285c4b687f5098625c201ac03501a903fe15f876281d71db407c837d0a2e1f9c32886550bc6180c1e382c701d61d8c1798a15060a01bc11d81bf0db221ec0a3814504c2141c13d836281d71db41be87470cfe085418f84070e520b442b185fb075224944cc806f04821f743ba40d5806202ae35e83f30db101c6018889b13fe15243bf80310db21b8421c81af0ee900d601b8a0903ea07cc0f880ab00e2085406a811701d60fcc36686cf0d8e19a450a80f906fa066c235806f0a2e06fc32b865502561674301816f01ee0b3401a40eb81260c0c075853d07e61b52075c1c7039214dc29a85030a0a26dc075840f06c60ee421e8295093d035610a80d50a7a03fc085811783de1f52085c3f30d9e03e41be87e7033611ac28b83950ca614ec30e890681ff1b543c2812f021503560e4853701a30cb42824071812601c429f80c38a6e0ecc3ff40ab8d76085404980ab0ed603e41be87e70a2e0e5432586510a6e14ec2f485e30aae12f425c84bf092a126436b87790606030c0e4876106ca098439a808305e60c941828253047609dc39340c38f2604bc19440ab80620c0c04980ab0ec2030c235819b0a2a192c32985e90c3a072436b808310f61cd441a8395120e14ea061c3bd07261df429b85350a5a126424983b3048e179c02882e1071e00ec1eb83670dae00be23c802e81570ef418f813b01aa11f40a9405d8a2a19442f186570b3a03d4044857300b205ac0cb895880b305840ae800300b900de0f8803700b21d0c05580310e8e14fc35581eb01fd016601b81f100b202ae39980f9100e24f202cc0310e8e0ae415d81cf00b21cbc28782bd056e20942a1806d8e7e066c23584b310a218a202cc4eb10b2278201bc11700da0864018803709fa18ec3d780aa806f045c0368219043603e407a80f103aa07c40188059063e13ac27c86390c7617a43d7801905ee25cc06d85ad02e205e401b81eb0d7a1a9c2de85f5074e02f40418820806f13ac27c863b0f5e036c4b982f70c8a167407a8031006e1c540c786bc806f078c27584f90c761ebc06d897305ee19142ce80f901ea00dc48986a70b1a15d40b3895911ea087201bc1e503c603bc18180c30346079406181e301de00da02cc11700da086410d80f901ea03c40ea81f1006203440f580590d4e199c27e846b0b5a191431d81790b3a1ebc17b897301b60622068c11700da086410d80f503e200c40f1815901a21c5435e84fd0c8a18ec2ce87af05ee25cc06d818f8b1a15d44ac846f12fa1dd2068c1f103c6056408b806d0432) (ReplayFast.packedGroup 6 0x1c543a3867f0126011418685870ef61b24394825300be0a843ba405f803200c43c0822d026210e409b81bf00de017c2d885b30f4a1784343840880bf006401880030efe00043c1405d803200c43c0834300061dfc38a87470cfe024c28380450db20c3451888930dc21dd4437877a800700640188781003200c4001815d0ed9000e00c80310005014e23787b4808b0004308860b0f361944038403782ba000412084fd133218f4322863b0c860e043cd87af0b96088452d80f50ba215642e085d904b20b6c1354035800213a41ed802f09f203c407a86390c8a18ec3d2879b0f5e087c08780b0805f00043d040198002024c00c802f006a052429f853d0d9e1b5407c89bc806b00640e780010d7619f43a180e903d6282401b876b01f20df401a40378032073c35d80e903d6282401887130e8619f436b802f000208541de839300be26f423580f101ea028428a86570b3a011439380370dae175c12380e9075e1e4c02980cb0991011628a86510bc60374022838105a9014e1a088fc808b1454328860b0bc61c4c3a1867d024a1dcc1f887790fee269a017c0190002024c017804502921b3c07c89bd028501160178019039e000435d867d0e861dac07480f906fa07ac50480358fce145c32b86510f36178c11186470332064c01a806f099100d628b864b0b4e037444e84db03b2036431b402f80320004049802f0292141444d8359027626f404d8146805f00640e780010606024c36b86bb0cfa1d0c38980e903d6175c504802f0efa26f4235819b01e2145432b859d006a00de3b0891d05e606fc02e812b02b605a201ac247075e1e4c4d3847d076a14cc28585e7071e0b8c1e9402f8d76175c1238045005e24741c78387019a06fc2f3803709260bb40d580350f2901161d780bd0f2500be07f83ad0766014423c82ed0c660d9c0858441005e124c31682b10bcd00f64ab82968073109451c40378bce11442858116804710f451c40198032008c3508a350d7200dc01e86b312260df401c403d865e1adc278853f0b0e287c35482bf0d6900de51a86b900021ac41128a4b0d66244c1be85b910ed008e00c8001006e0c7c3d98045007a00dc18f888103d6282400087b3008a0bcc29f850506b2008c33486c30d8e1b542358147010a0302011c53f0046287c029805991b6066c0754053863e1dc439287770be60afa022c4a50a7a28d451c86cf087a04ea01bc0010f6600dc3678a35007b0c4c3b4403789e6292c29f80b90d9a1d7c50f85870eb606bc38e40198032047a01ac14d00d500660008045007a0114000803509d613e431c86450c7617a43cd856b0bc21ebc110821f0a2e0e0418f803701ea03c417b801912e6064c1bd80a9046e025446e403583d60114000803506261d7c0008159062619ec36a873f0e22175c3c9805300b2145446d8089826224a201ac04502ba029c01a87590d9e175c3c9805302ba19dc399870d00b21454237876502622a0a02cc0010c96195c32885a70f36178c3e88221043e24e427c819309aa134c044805903ad00d62a180350422054c22883af0a620bb4366810b0f2a11e438e84350852132c3ae873508ba0c2a01ac543012600d436680f7018500d62a1852d075e209406a850b006a24c2053c1eb02ba1b9c0538543075e054c0a285368183000428a864b0cae19442d3879b0bc6088410f893901ea064c044859100b2075c0ed84d509b203041bc818a817b150c05e415986261baa08fc159023d057600087b282b30004440803d8d4e199c35584fd0c8a18ec3cd87af0442087c078803c82ab24fc1104153841e114412387ab06e6238a08fc0e90d7502f612387ab00da0e1c2f3850b0179042e220879481ff251c1b383d080e3088410f80f100e103ae4dd821e817b14cc2498297071e252a038c96d05ee130a02fc19b0725011e3cd87af043e00f606d82f706f500ee02f81c88073024c0a4819b08d61faa01bc2bb01bd008e29f89d2803f109446240158e5e05b2000c1f1006200dc00086ed03e607d400a8781039e00ea00ac0310606024c0e380eb0392020c01880030efe01c43b182f308d6145432585e90db221ec2c3877b0d9228843944003914206e416c854913921ca43bd889b01fe1dd2000c001002a000a000c0010006008c0f981f5003d008e0008003006e19ac36f803c80030004009c0470da9000600081f10006142c2868037002607cc0fa82970072073c14c802309fa191431d879b0f5e0bdc35386670d56042a011c0f70a86073c26f8303012603541ca852f0046073404180bd0d99008e27980230866047636686d109d61e3a07bc543039e13cc285850d06060854049887b0e6a175c27c863b0f5e145c28a837308ba03dc08e82e105ce1ab41b38706823b150c29c811f07a60f3421d811d030a0d9c220862c81ef0ecc2978479090100e60e7850b0a1a00d414b80f70d4100d62a183af0a72126424a803507ba023c285850d08f20a5c1768543075e14e424a8035010603dc11e8039037e17e403787be8027150c0e7847b028a1b94351801301a9051623d86a301ef150c1d780d585c20e3c08f405f8bae017a011c38f05c20d9c1eb8247030204fc15484cb08ea1122001c037141207d40f980010a16143401180d5028a1b5c25280310d9e1b1c3618669126203e41be87e70532145c32586510caa)) (q (ReplayFast.packedGroup 6 0x25ac2a085fd0e8e1f6449a4163857a0ae415b843f08721cfc39b816188ca0f6c25b415d8e8614fc2a6815b8e8e005c3794159857a0ae415b83db0482277a0a9c3db0295053e2f487a50642135c0a5414d919a2384190414b85720af4202414989f22354322863b06ee0dfc3cd87af10760dea09cc3db0032193c20285d102fa04e20a3c08d024104be05d80bf025e295a023c29b0486011c16b40eb835a03aa0a2c5651275040e03a81ee806700c4081803304b9050e05f88d10402041a09ac135062105061248028803b007445d413f813602f41fd40e786a60c6203cc54b09fe039a02cc37d0482119403c84d700b104f6273801680db18fc036413b8cc601b2031c06300d904962008172806300c40364039807201b2091c50100d904862b8806c823f1e5c0364117901601b2088c40105a5043e1fb806c82170cdc0364025804a01b2083c87b00d9040e3c4806c81ff100430a40f78ff201b207ac74100d903c6396806c81db127403640eb85d601b2074c83900d9039e484806c81c7205c03640e1905601b206ec49b00d90366441806c81af274c03640d581da01b2067ca2f00d90336251806c8197244403640c991d601b2063c13f00d9031612d806c8187125c03640c1892201b205fc13d00d902f620f806c817710a403640b5884601b2058c42d00d902b6215806c8153109c03640a7882601b2050c49500d9026e1f2806c812b100413040918802097a047c41d00d90226212806c810b1fb4036407986fa02ba038c35313d901be1a38504801b07a4006884880db26440df812f0da500b6001802c80d72834459400186060004016402f829200ba034c517016a1452031c3e50ba5013e0b0804e80bf0bec17c823904660faa005c00b0e021e8c360405d8656097200fc06304f5002e00588570fa9002e3ea870103de14f4536878d00161bdc509806900fe1bc437e81bf08de1ea409586510c16048c37f8425149e1be43a4805e80171c040f7853d0f1a29dc1be805d00161be432884070bc61bc414f86fd10c6288c00f400b8016145c034837d0ded01a604087dc80bf0e6c32587d9104607c41e186ff10f61b0202ec78d04ae29b202cc88f0a25011e2df85da808b005c27386390c8a18ec3ec879b0f5e149c292821f0a2a12a40c3403b919613d200fc46f0ddd006623f80ac80230d2c518400b8f521bf2003c07f037e0044022831b026a0c7444382ff05fa06f40f58a01000e002c01d801906a609e4024811c803301fc00881bd03d6011418e831b05fe06fc003800b00760bf412e8019003d00ee059803b016d007e17e8369003e01640488107019d007e081881501ce033a00cc07f037e0044022831b026a06f400582ff05fa0c740f5801906ae007c06780e7102a0312022c07f017500ee42e80ce802300ec008830f110a03241b98a0100fe06fc4438007017e0124471403b87220e240088297061e0bf444280c903d60e3403f84c9110e06fc2828507000e04d429e80bf08ee1fcc01d845b027e059201dc17b02960502008c391071201fc02382970a16017c2728455110e1b5c44381bf00220c6419e835700761fcc0a0804d041e0112023c3890722011c02f8296808f01fc1838a0106e60e241c8804709e6145c149865109d21cd43e8833f09fa073c34c40478776017c02386fe80b7038404840498d82073c341401f80ba0bfc27181c300fe280402d81bd037e1fcc06480c70022007c09080e101c5007e02480690282059400f84770566116c14b405f8a16276202ec07f037a06fc0648a5480b30bfc0624055826210d40ab40478c7a2362022c53b0a7e0ee201bc4eb112100d60018035006e1d34017800300aa011201bc543000600bc3a9846b042a29fc28a86570ca21e6c3e88047043d00d60178003006a1d2c27584f90c761ebc322879b00b21d3401b893b0ea5016600187090ce61cac049894f12ee07c40ba81990392039c02c86e3127201e202cc50f02ee181201ac02f0006175c3c980590e9a015428a846b006a1d4a02cc0030bae08541d780370ea6115c53f836c80ab000c32b86510f361f444a7804789f207c427480d6806b11740328034806f000c10a80370e9613ac27c863b0f5e0116357807d0a2a209c01a40378bae0ebc3c98957008a00dc0f78784806f044403680370f550116287820c806f0e1c4a6402f805e00dc350403b8dea1fca01bc269005e000c3574031827a1cf2017c02f006200dc368846f00061b2c03f81bf003204ac367884b0336145436a86511472182c212826c806f000c15a86ca806300bc0188089146a236a01ac46f0e9d00c60e1802f146a00bc0448003042a024c3a98a7f0062212c3a6403194961d4c02c81f1007500be36b800303861d5200cc53f1119000e01880190db200bc0018774805f00640188001039e1e0404986d9038a015439481af0efd000e04486bc8003006401886d9003200c400186bd000208543c281eb005e13ac2f887630ae221ec09e808f042604bc1898035030622c40a7402f800600c400c87150e8e19fc00084f9005e191431d80f1008d00d6018801900061af438a87470cfe0c7c0448775006a00da001c01900621b640188019008a1db407c8003000208842d987af0f0200c400c876d042a0df42aa851b1126140a022c01900621b6400c80310f0201743b180030efe) (q (ReplayFast.packedGroup 6 0x6c44b3405d80de1cbc281843d086e02b439f873709e20582014c0050e560ae415b816504821344278891700da119439f400585760ae40408029000a1c5c044872f00ba1d0c03d868d017a140c0b4832701f20adc13880990d8e24f4041814f0bf902f6040805d0e8602760b186c680f700a4002871701121cbc040805d0e860aec15c82b706ae01ec04e82f10bda19c42b3409d80f60d5c183408980ba1d0c19e80810d8e058c2834081800a01743a18287050a0a0c0218041007e02044b08089013602f404e872f04ba13bc05387470a0e140c09a852b09c9027602e8a4f0e85022614382850506010c020803f09da0272040c05d0e860a1c14282830086010401f80950e7e020427687470a7a13c43fd80148103025439f805d0e8602040444095857a0adc20d408980ba1d0c14382850506010c020803f0112293c00a408980ba1d0c27780390e8d020615e82b70112106c39f400580ba1d0c1a98287050a0a0c0218041007e02040648961019e025400240c980ba1d0c1a981230192017407387428103032402e874301c2020439b80e782c2284c39f408185fa01743a182490102039a070c05d01c21d0a064c05d0e860d4c14382850506010c020803f0282005407786f3002e03243a3414189e2048e056850681df01743a180710e8e13b4070405d850e0a141418043008200fc02e84e70139017615c82b701de1c5c27a805d0c8608ec31740ef84960172064c0070d55017601482bb05720adc27a86390c8617a430183c106e61aac03f831b05e20bf4190872e80530aec15e82b7005200c402e817703061d1c0e2873e80bb0a1c14282830086010401f805d013b1d1c003880c80bb1bcc014803109ce055449a40318e8605e40b8815a8053061404e80d901de1cdc014818f0e8e074449a402982461cfc04e80d901de1cdc3978029030205bc02e868d00621c5a014c72f013a036406480290e2d0326091873f013a03640778737033e050437981d909ee029431c87470f4a065c0a980c908f21b1a0a0c09d01b203bc39b82bd057205041ed84050c36185c2f7865f126a1d1c15d82b912a60c9a0a0c1230e7e050c3634123813a0364077873700770af415b8465007612ba08bc2bd05720adc27a86390c8619043d285cb0c3a1cec13583fd095d03be14886c681b30a1c14282830086010401f84e709d607843a3409d81de02740ab80d902820a5a06cc09d01b203bc09189570e8e139c08b414185fe06e44d741238fde1d0a06cc09d01b214143a140d98e6e03641ed84e902961e941ba40d981de02740ab812301b202a40cf87430386028c1b981b9052e0abc06e80c100ce1cbc262853909d611743a384611269048e077809d02ae0a1c14282830086010401f81230e86050427384eb0e8e00544ab80a1076a0a5a0a0c717013a0a1c14282830086010401f8141002a279c077809d02ae0dcc0dc829712ae1d1c429893482af062c0c481c28283027407781230e8600a627a82bb05720adc014409d81de05cc0da818102de1d0c397868d0e2e097427581410e6e00c604e88cd0c721f6449a874700621b1a04ec4eb05760ae415b814f02a6170c31c861b04e213ec2f7809c82830ae415b8141029e170c31c86c704e2024c21a81310036073c0ab81a90de5050627580cd023f1d1c08bc5d5126903be077872f0282077c3a184eb022e05bc27a825d0c72053c08f86c6822f03bc0a081df0e861cbc27582bb05720adc0f481170e2e13d4014c6390c8617a42e5832104d60bc411d802883d303bc39781e9029e189a0f4c73f057a0adc23584ae82831cdc0a0818583be1d0a0a0c73f08ca03bc39782bd056e12bc31587d1119903be39f8185036a0bf414382850506010c020803f0f8a03bc04884e902c205044b04161857a0ae415b816081df1cfc0c281e90e8e03bc37980f50d8d07a615d82bd056e0716273846b0f8d03be0c282bb057a03bc3a3813d0a46055632f87d103b21732077c1b501de06140ec8155036a0bf40f885370a16143414b8189135d06163fd874281df03bc0e281850d55079e0ba850483cb05ec282414d85e605320f1c5e906e9053e27882bb0572053a0f0c18f0029059615d82b9056e05920efc1730a09077637980030d19076e042896081fb0ae415b824104d603f427a41d9839e1b1c444868c811713c404540798a8201e20b1c1630161075e27883ce812713c427d402f812600ba000c001012f04f404b41d3877a0ee2051c3d5014507361e980a2838b0f4405141c3879a028a0e0c3d70145046e08d80a28213042405141bd8756028a0dcc3850145046608c80a2836b0cec05141b3868a028a0d7c341014506b61ad80a283470ba4051419f85ce028a0ccc3b10145065e1d980a283270eb4051418f875e028a0c5c2e1014506261c580a2830f150c0514185871a028a086c10d0145060e2a780a283030d44051417b86ba028a0bcc54d014505de2a380a282eb0d0c0514173869e028a089c113014505c629f80a282df0d34051416d805a1caa0aec37d12d503e6279815d01460aec15e85c30b8e1f64300852301f224f20b5c359014505961798a2a8107020c0b2872a810702c415d82b9149e1cbc0b48327010604820b4c4f302ba028c2f487c90bfa197c49e893501f303e40b3c7470a821bca0b2c4f302ba028c001837d0de6) (ReplayFast.packedGroup 6 0x1b2c01a806500cd01ae21a86ca80d310c451c406380be1d5c03d805f0eae08140e3804303520694469405f8d96017c02a8755001a010c276851d026210d450781a900c61174422406387f2131c0c683e680bf1b2c006805f026210d403783fe8083073c020405f801a1bdc00b86cb026201a437b806b002d010e0218691107a0032021c00d0d96035c3aa8043039e00c437b4043801a1b2c0988063008601cc3ab80cd014200d41da86f700be0972039c00d0d96035c3aa813100c601ae22e899a80bf003404d843300be11cc4a6850d01aa03b4075405f81420334047827501c50036043874f00be1d5404486f7001a01cc0354089810e003409786ca80e7073c365869100e61d5c019ca530242023401940878e9e017c51b87548107193428a407b930a297202fc4f3001a015437b80170eae013e51a86ca808f110c0b58508801b017c3aa874f0ea6119c0418757001a1b8c49d864b0ca2194c3d287d90c161b2c06b83db090627bc445892707da013c4d0819d04ca0a6c12a8046801b01ec00686f68107017c3aa807b0dee263c04184430d95020e03d86f70e9e1d4c233871b01060b3c44b81910d5e07b4103402987b600a41ce81d6810701ec37b805f0eaa079c4f6817b0d96175c4a88205034d01ee02f8755002e1d5c03d8691005e1b2a03dc74f00be1d543a9850502f60d5438d863512c618a202fc7530d961d3c041893b0ca21f4427a805f09ce01ec37b4083820e0206274814480f708143ab403d89ce13a43ab895d040a00f40804069839e06fc03b869080cf0b7c348405f91b222bc46681cf0d961d2c0a3869080bb04f429340518212046c0284055909a10fc365404388e611d44a64041907a1a42010c021016d00fe0f68113040500f606381c6800b00140a4403b800a04e2015c00500d100a6002805e804b00140bf401f800a03ca00dc0050b79005624281950969002627483f4800b00a43a1800909d2020c0148743001213a415c82bb000a1cac00a814d0e5d00560148743001213a400a8199031e1d1c49a86610c32006c00f86f280370024143803f00860a0c142804100521d0c274815312c21b1c00d81a100561c5a00ac0150e2e009437986c700370a1c01f804305060a1402080050e5600a43a1800909d205644b082bd05720adc098805d0e7e283c0d4813700aa102c00d88030c35009600480050e56005404880030d1a06cc47b401f800a05b200ac1af004a001439586c7053a1a3400186f3002a151410088e4802b068c08d80a2801300ec39b8009012a1cfa004c03b0e6e00a43a180050e560ae415b80150e2e090413585c30fb200243a384e71269002615b803b0e6e005438b80050e56090415c826b0b8617a401e80090102062c050801e807b00a43a180050e560aec39784eb01bd007e012818f076a00f200ac0090102067a004c009002a007c03d8716803f005401d801f0e6d0056033800900761cdc01280290e86001439582b9056e134427380150e8e1c5c050824104de245a033c03b0e6e00940148743000a1cac15c82b701521c5c120826b010217142f0801f09a2134c27380d9122e0c143a3845d06e602840e687310995007e0148743000a03f439540098102002405d86c6801308ec01d8025000a1cac00f824f0012022404384cd00ce06b434680030de606a43634067804a00a43a180050e560aec15c827f018a1cbc27582f313c217ac3e485e10cbe0c1449a83730e8e070c0e0819300ce03dc14b4087800a1cac0508453010d022601280050e56131407880c1010f1d1c14b8511037a0c0406281af0661007e01d8737004a00a43a180050e560aac15684c5099e0284061874709ce144407e8717035e070407281c2802b02a401280290e860a1c14282830086010401f84e709d61d1c00a80a1018a03741da80e9052e114416e801f055101ee041819f015200a43a180050e560aec03d81e301bd01ee06281af04ed01be007882680770014395803b0de6000c34688730d8d00ee3638031816a04c443c8107017e08a40a8402580521d0c0378087004a05dc08f4025805201bc043807b0e7e00c438b86f30aa2001439580030d1a0a1c01f804305060a1402080290e8600ec4b082bb004a037c2f486390d8e236405f8800804b0a1c01f804305060a1402080290e8600ec4b082bd0572023401288d90c7222e40e5408780de020e0148743000a1cac043815c80df00c438b80050e5601bc014874309d20a1c01f804300820a0c14284eb002a03142738747000a1cac0d780d902ee23dc0ee403180521d0c002872b050e0a141418043008200fc018808309ce13ac3a3801502ee1bcc001868d03660a72041c03100521d0c002872b050e0a141418043008200fc07e896100f61cfc02e81310d8d01ee0148743000a1cac0c381830e8e1bcc04b80a480bb00a408b8742806300a43a180050e56057430087d109ea1b1c0148743000a1cac0ae85ff0bc20df414382850506010c020803f05760adc27482ef13ee258422e809b026202d41fc402980f6027402e871709e60a1c14282830086010401f8081006214140ba872f09e200a40ed4081800a01bc395407b89e600143958503006201be1be87e512d50176037805d000a1cac43585070d1a0d1c001851102cd01be002872b09e60174018837d087a10dc39f873708ca)))) (q (q (ReplayFast.packedGroup 5 0x2c42786b504e6267200ec027087e1294006800b0a960072013c4a5001a21340054019894a00340058019094a003400586a903da27343624023894a003402b800a803b00fc3504019887a2132006c00d09e6005c055400d946a01a4368853d001a00e4282834b146a009c0118019003a13cc05c86c5005604ac014850f0376040c0df402986fa00a2013c00d0a7a1eb4027400d8a7a009c006853d094a0074005802700720064011804d1392014c02240278a7a1e8c03687fb0249006600c8026809b1a2c001871a804f129400e800b0a7a079402689c900da14140ef804502ea009c237800310de1a4c30382f30115013629e81e5094a0074005868b0006077c006401982d6006200eca3909760072015c4c10c1e172c30385e90482094c18482f307c605ec13583bf0df5007600e8205146a14f40e4805912aa015c29e805b0932234a00ec2050a7a00ac031804d0932218400e405b81a208ba02cc95100b6240425d850280a3000c3524045808a1d3a014c2f307b60904014866c808b014437e402b820a08c200fc0bf017627a2002c0170b9a011431d87af0c8a1e6c09e80050056007c11340458c721f6409981f90089014600186968097139c0e781f711aa28741b980508043023403a8020808f114c053403b813e23c2014c4f104a617a43d289a507c5007629c80890a69006629e8382802b1a9c35a805f0d76119400a8179008e079c06b86a90d620f6c07f825303be1abc20c824110de0bcc3038917015e1ef43d282cb06f204a401d401580be1ad423286bb0d4e199c02c858f0c96194432985e90f4a171c305861d00961af42a080711452035c3fd86a90d020f6c07f8a790d620fb41678253025a08fc00a8019003a00a2025c58f0c961f643d2809103e2012a048c15f104602c452786b080b31ad423286af06fa016428986a9044a192c3288655088621cc2f485e30c06263c34083230d79017e35a805f108d014617e81b5062d002600485d700a1012e083804b038d023e0bc8502811314340e940518306014411840878366018203dc01b148501ce4c48a4480df05ec0b8850480d71ac412b86bc80cf05f4247406582221af2031c183023208c202fc4e709d203d435e40578a9601b2021c19f021a06b40e0404188de146a01ec17b146100d6049825300ad003600686af006a18343484035806a009c3a9846b007a1bdc0e788ac807b00d435780270ea607b401e8144806b1d540068a1f0d95009e006802713921d52013c0630dee017c3ab800d006a073c3658691026210d416f81ab004d00d601a845d116e010a01ac00d00d6003403186f70a061d54020805f0eae) (ReplayFast.packedGroup 4 0x3c0c08011015600560038000802319a43618004801f003c36680110da213ac421400f80221b4410a8049001e0cfc0d983490d960df43628241080613d426980728023085441e8048801f0854024807700c21b3427584f50c761ebc3ee87a90da100360f6800180021a82004c4a5019a00dc03380348003000413486ae8003000400481270d02014435080310029000600686a500061a0400486b90d42000401986bc801b1a8435c81a9003e002600686bb0106002435280030d0211bc41e86b48013003435d800f13fa0022007c46f0d6a1f74008846f0d6a11ac35c845d036e003c1ff84350d41004623787db0d69002635e800d0d76002404086b88013003435d86a1040a06a4004400d8d42003435284f3002e1af401788730d010036006800b002a1ae2006c00d002210e40474011803200443574019801a10e44c781310016293c4e780191432019200cc09b019e021403c8047019500460068439131e1af400586b902620df403582570a2e004411286510caa1a0416785c70bc6180c43b8019021e04fc128823b00750066235828c801b10e400586b909e61a9400b86bd005e1a0401e886d0fd21aa435782cf06fa066c08a400b894a0034005801900aa2804252800d0016152c3d186a08033008c013801d00a60062013c4a5001a)) (q (ReplayFast.packedGroup 3 0xa72004c00b003e000c3418009001e207c31d8303107a0062004c00b09d60c7c00f80030d060c0c01680ab001e1b0c27c86390c8a18ec2d385e90f4a1e6c3d7897305ee036c00d862100021ba449d811d0f22004c1b9818700861b1412e80cd00120f8c26c80d300f5002e005801f0dae005c00180ab00de1a0a005c6d70016004c235837d0a361944305801d0d8a003436080030d0621ac09d84370da221f4433401d8dae002c009846b06fa146c329861d003a007e00686c0803b1b5c005801308d603ec46b40198f5e1b2c368837d0081004600886cb005a003c055800100ea02cc3ee86d1146e0474010810a8023) (q (ReplayFast.packedGroup 2 0x1ba400186cb000a003436080170156075400381ee800b001436684eb000207b4360800f0dd2000c36586c309f218e431d87d90f5e001c055891503ee01741d08024800b00040f686c1001e1ba400186cb00fe19a436180090156012c00280870d05002600180150d95000e00f800900161b3400186830022) (ReplayFast.packedGroup 0 0x3110e01f400040038faa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2149585 : (runProg 6 (evenMask 217) (s2149585,get4 s2149585 0) p2149585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h20 h22 h30 h44 h52 h58 h61 h62 h64 h66 h90 h91 h92 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2149585 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u91 Z1584 91),Z2594,Z3760⟩,⟨(R u90 (R u66 Z486 66) 90),Z1870,Z2808,(R Z3939 u14 14)⟩,⟨Z787,(R u121 Z2102 121),(R (R Z3099 u122 122) u123 123),Z4075⟩,⟨(R u71 Z1161 71),(R u62 Z2346 62),Z3413,Z4166⟩⟩,⟨⟨(R u66 Z178 66),(R (R Z1629 u30 30) u64 64),Z2676,Z3820⟩,⟨Z558,(R u37 Z1909 37),Z2856,(R (R Z3960 u14 14) u20 20)⟩,⟨Z809,(R Z2191 u44 44),Z3231,Z4108⟩,⟨Z1213,Z2394,Z3583,Z1213⟩⟩,⟨⟨(R u7 Z315 7),Z1726,Z2692,Z3862⟩,⟨(R (R Z621 u5 5) u14 14),(R u101 (R u71 Z1997 71) 101),Z2900,(R Z3984 u20 20)⟩,⟨(R (R Z966 u67 67) u81 81),Z2254,Z3297,Z4125⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R Z2456 u44 44) u64 64),Z3645,(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1817 u67 67) u97 97),(R u62 Z2758 62),Z3884⟩,⟨(R u71 Z736 71),Z2051,(R u121 Z2940 121),Z4055⟩,⟨(R u22 Z1032 22),Z2270,Z3324,Z4144⟩,⟨(R Z1494 u89 89),(R u57 Z2499 57),Z3708,(R Z1494 u89 89)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u91 Z1590 91),(R Z2618 u52 52),Z3776⟩,⟨(R Z519 u27 27),(R u37 Z1885 37),Z2817,Z3946⟩,⟨Z794,(R (R Z2141 u44 44) u58 58),(R (R Z3104 u92 92) u122 122),Z4085⟩,⟨(R u71 Z1171 71),Z2362,Z3433,(R u71 Z1171 71)⟩⟩,⟨⟨(R u66 Z182 66),Z1634,Z2680,Z3827⟩,⟨(R Z570 u44 44),(R u101 Z1934 101),Z2863,(R Z3968 u14 14)⟩,⟨(R u1 Z825 1),Z2200,(R (R Z3235 u61 61) u64 64),Z4113⟩,⟨Z1226,Z2408,Z3593,Z1226⟩⟩,⟨⟨(R u71 Z321 71),Z1752,Z2697,Z3868⟩,⟨Z694,Z2022,Z2908,(R Z3989 u20 20)⟩,⟨Z1003,Z2258,Z3307,Z4131⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2464,Z3656,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z369 71),Z1831,(R u62 Z2767 62),(R Z3899 u20 20)⟩,⟨(R u71 Z748 71),Z2055,(R u57 Z3001 57),Z4059⟩,⟨(R (R u22 Z1098 22) u30 30),Z2274,Z3337,Z4149⟩,⟨(R u90 Z1527 90),(R u121 Z2525 121),Z3716,(R u90 Z1527 90)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u91 Z1598 91),Z2632,Z3783⟩,⟨(R (R Z541 u67 67) u73 73),(R u101 Z1895 101),Z2833,Z3951⟩,⟨Z799,Z2145,(R u121 Z3149 121),Z4095⟩,⟨Z1182,Z2373,Z3443,Z1182⟩⟩,⟨⟨Z186,(R Z1657 u92 92),Z2684,Z3833⟩,⟨Z576,(R u101 Z1941 101),(R (R Z2881 u52 52) u64 64),(R Z3972 u14 14)⟩,⟨(R u90 Z905 90),(R Z2217 u123 123),Z3257,Z4117⟩,⟨(R Z1232 u86 86),Z2415,Z3614,(R Z1232 u86 86)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1765,(R Z2722 u61 61),Z3876⟩,⟨Z704,Z2029,(R u57 Z2920 57),(R Z3993 u20 20)⟩,⟨(R Z1018 u92 92),Z2262,(R Z3312 u126 126),Z4135⟩,⟨(R (R (R Z1416 u20 20) u26 26) u27 27),Z2484,Z3665,(R (R (R Z1416 u20 20) u26 26) u27 27)⟩⟩,⟨⟨Z444,(R (R Z1843 u44 44) u52 52),(R u62 (R u22 Z2773 22) 62),Z3918⟩,⟨Z764,Z2064,(R u57 Z3013 57),Z4067⟩,⟨Z1129,(R u101 Z2304 101),Z3372,Z4154⟩,⟨Z1553,(R (R Z2565 u52 52) u58 58),Z3746,Z1553⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1612,(R Z2645 u123 123),Z3789⟩,⟨Z551,Z1905,Z2841,Z3955⟩,⟨Z803,(R Z2167 u122 122),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),Z4104⟩,⟨(R u22 Z1196 22),Z2385,Z3501,(R u22 Z1196 22)⟩⟩,⟨⟨(R u66 Z286 66),(R u37 (R u1 Z1677 1) 37),Z2688,Z3858⟩,⟨(R Z595 u92 92),(R u37 (R u7 Z1971 7) 37),Z2890,(R Z3976 u14 14)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z2222 u123 123),(R Z3262 u123 123),Z4121⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2430,Z3618,(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩⟩,⟨⟨(R u7 Z342 7),Z1791,(R u101 Z2742 101),Z3880⟩,⟨(R u7 Z720 7),Z2034,(R u57 Z2927 57),(R Z3998 u20 20)⟩,⟨Z1023,Z2266,Z3318,Z4140⟩,⟨(R (R Z1470 u30 30) u61 61),Z2488,Z3689,(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R u66 Z481 66),Z1866,(R (R Z2804 u86 86) u126 126),Z3927⟩,⟨Z777,(R u57 Z2076 57),(R (R (R Z3075 u44 44) u58 58) u64 64),Z4071⟩,⟨(R u7 Z1143 7),(R u62 Z2335 62),Z3384,Z4159⟩,⟨Z1562,(R Z2589 u122 122),Z3756,Z1562⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u91 Z1585 91),Z2606,Z3762⟩,⟨Z493,(R u37 Z1873 37),Z2811,(R Z3940 u20 20)⟩,⟨Z788,Z2117,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4076⟩,⟨(R u71 Z1163 71),(R Z2351 u14 14),Z3424,(R u71 Z1163 71)⟩⟩,⟨⟨(R u66 Z179 66),(R (R Z1630 u30 30) u64 64),Z2677,Z3823⟩,⟨Z560,(R u37 Z1910 37),Z2858,(R Z3964 u14 14)⟩,⟨Z810,(R Z2193 u44 44),(R (R Z3232 u61 61) u64 64),Z4109⟩,⟨Z1215,Z2401,Z3586,Z1215⟩⟩,⟨⟨(R u7 Z316 7),(R Z1734 u2 2),Z2693,Z3863⟩,⟨Z628,(R u101 (R u71 Z1999 71) 101),Z2903,(R Z3985 u20 20)⟩,⟨Z997,Z2255,Z3298,Z4126⟩,⟨(R u91 Z1384 91),(R (R Z2458 u44 44) u64 64),Z3652,(R u91 Z1384 91)⟩⟩,⟨⟨(R u71 Z366 71),Z1818,(R u62 (R u22 Z2762 22) 62),Z3885⟩,⟨(R u71 Z739 71),Z2052,(R u121 Z2942 121),Z4056⟩,⟨Z1041,Z2271,Z3328,Z4146⟩,⟨(R Z1495 u89 89),(R u57 Z2503 57),Z3710,(R Z1495 u89 89)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u91 Z1591 91),(R Z2619 u52 52),Z3778⟩,⟨(R u91 Z525 91),(R u37 (R Z1888 u5 5) 37),Z2824,Z3948⟩,⟨Z795,(R Z2142 u58 58),(R u121 Z3142 121),Z4087⟩,⟨(R u71 Z1172 71),Z2366,Z3434,(R u71 Z1172 71)⟩⟩,⟨⟨(R u66 Z183 66),Z1647,Z2681,Z3828⟩,⟨(R Z571 u44 44),(R u101 Z1936 101),Z2869,(R Z3969 u14 14)⟩,⟨Z864,Z2201,Z3239,Z4114⟩,⟨Z1227,Z2409,Z3608,Z1227⟩⟩,⟨⟨(R u71 Z322 71),(R u66 Z1753 66),(R u37 Z2703 37),Z3873⟩,⟨Z697,Z2023,Z2909,(R Z3990 u20 20)⟩,⟨Z1006,Z2259,Z3308,Z4132⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2471,Z3658,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨Z386,(R (R Z1839 u44 44) u52 52),(R u62 (R u22 Z2768 22) 62),Z3907⟩,⟨(R u71 Z749 71),Z2056,(R u57 Z3002 57),Z4061⟩,⟨(R (R u22 Z1100 22) u30 30),(R u37 Z2278 37),Z3339,Z4150⟩,⟨(R u90 Z1532 90),Z2541,Z3718,(R u90 Z1532 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1603,(R Z2641 u123 123),Z3784⟩,⟨Z546,(R u101 Z1896 101),Z2834,Z3952⟩,⟨Z800,Z2158,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4097⟩,⟨(R u22 Z1184 22),(R Z2376 u126 126),Z3446,(R u22 Z1184 22)⟩⟩,⟨⟨Z187,(R Z1658 u92 92),Z2685,Z3835⟩,⟨Z579,Z1957,(R Z2883 u64 64),(R Z3973 u14 14)⟩,⟨(R u66 Z906 66),(R Z2219 u123 123),(R Z3258 u123 123),Z4118⟩,⟨(R u57 Z1253 57),Z2418,Z3615,(R u57 Z1253 57)⟩⟩,⟨⟨Z334,Z1773,(R u101 Z2729 101),Z3877⟩,⟨(R u7 Z707 7),Z2030,(R u57 Z2921 57),(R Z3994 u20 20)⟩,⟨(R Z1020 u92 92),Z2263,(R Z3313 u126 126),Z4136⟩,⟨(R (R (R Z1418 u20 20) u26 26) u27 27),Z2485,Z3666,(R (R (R Z1418 u20 20) u26 26) u27 27)⟩⟩,⟨⟨(R (R (R Z461 u2 2) u14 14) u26 26),(R (R Z1844 u44 44) u52 52),Z2780,Z3921⟩,⟨Z768,(R u57 Z2067 57),Z3052,Z4068⟩,⟨(R u7 Z1135 7),Z2329,Z3373,Z4155⟩,⟨Z1555,(R Z2566 u58 58),Z3749,Z1555⟩⟩⟩,⟨⟨⟨Z141,Z1614,(R Z2646 u123 123),Z3791⟩,⟨Z552,(R u37 Z1906 37),Z2843,Z3956⟩,⟨Z804,(R Z2168 u122 122),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z4105⟩,⟨(R u22 Z1197 22),Z2388,Z3531,(R u22 Z1197 22)⟩⟩,⟨⟨Z288,Z1712,Z2689,Z3859⟩,⟨(R Z596 u92 92),(R u37 (R u7 Z1973 7) 37),Z2892,(R Z3977 u14 14)⟩,⟨(R u91 Z948 91),Z2250,(R Z3263 u123 123),Z4122⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2432,Z3619,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z1799,Z2748,Z3881⟩,⟨(R u7 Z722 7),Z2035,(R u57 Z2928 57),Z4050⟩,⟨(R u22 Z1025 22),Z2267,Z3319,Z4141⟩,⟨(R (R Z1471 u30 30) u61 61),(R u57 Z2490 57),Z3691,(R (R Z1471 u30 30) u61 61)⟩⟩,⟨⟨(R u90 Z482 90),Z1867,(R (R Z2805 u86 86) u126 126),Z3931⟩,⟨Z778,(R u57 Z2080 57),(R (R (R Z3076 u44 44) u52 52) u58 58),Z4072⟩,⟨(R u7 Z1145 7),Z2340,Z3385,Z4161⟩,⟨Z1563,(R Z2591 u122 122),Z3757,Z1563⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u91 Z1586 91),(R Z2615 u52 52),Z3763⟩,⟨Z497,(R u37 Z1879 37),Z2813,Z3944⟩,⟨Z790,(R (R Z2138 u44 44) u58 58),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4078⟩,⟨(R u71 Z1165 71),Z2356,Z3425,(R u71 Z1165 71)⟩⟩,⟨⟨(R u66 Z180 66),(R Z1631 u64 64),Z2678,Z3825⟩,⟨(R Z568 u44 44),(R u37 Z1912 37),Z2859,(R Z3965 u14 14)⟩,⟨(R u1 Z814 1),(R Z2194 u44 44),(R (R Z3233 u61 61) u64 64),Z4110⟩,⟨Z1217,Z2404,Z3587,Z1217⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1750,Z2695,Z3864⟩,⟨(R (R Z651 u69 69) u73 73),(R u101 (R u71 Z2000 71) 101),Z2906,(R Z3987 u20 20)⟩,⟨Z999,Z2256,Z3299,Z4127⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R Z2460 u44 44) u64 64),Z3653,(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩⟩,⟨⟨(R u71 Z367 71),Z1819,(R u62 Z2764 62),Z3895⟩,⟨(R u71 Z740 71),Z2053,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4057⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),Z2272,Z3331,Z4147⟩,⟨(R Z1496 u89 89),(R u121 Z2516 121),Z3712,(R Z1496 u89 89)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u91 Z1592 91),Z2620,Z3780⟩,⟨(R u91 Z529 91),(R u101 Z1889 101),Z2829,Z3949⟩,⟨Z797,(R (R Z2143 u44 44) u58 58),(R u121 Z3143 121),Z4089⟩,⟨(R u71 Z1174 71),Z2368,Z3437,(R u71 Z1174 71)⟩⟩,⟨⟨Z184,(R Z1654 u92 92),Z2682,Z3829⟩,⟨(R Z572 u44 44),(R u101 Z1937 101),Z2875,(R Z3970 u14 14)⟩,⟨(R u22 Z871 22),Z2203,Z3246,Z4115⟩,⟨Z1228,Z2411,Z3610,Z1228⟩⟩,⟨⟨(R u71 Z330 71),(R u66 Z1758 66),(R u37 Z2712 37),Z3874⟩,⟨Z698,Z2025,Z2910,(R Z3991 u20 20)⟩,⟨Z1012,Z2260,Z3309,Z4133⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2482,Z3661,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u1 Z389 1),(R Z1840 u44 44),(R u62 Z2770 62),Z3909⟩,⟨(R u71 Z751 71),Z2057,(R u57 Z3010 57),Z4064⟩,⟨(R (R u22 Z1101 22) u30 30),(R u37 Z2281 37),Z3351,Z4152⟩,⟨(R u90 Z1538 90),(R (R Z2562 u52 52) u58 58),Z3719,(R u90 Z1538 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1606,(R Z2642 u123 123),Z3786⟩,⟨Z547,(R u101 Z1901 101),Z2837,Z3953⟩,⟨Z801,(R Z2164 u122 122),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),Z4101⟩,⟨(R u22 Z1186 22),Z2382,Z3469,(R u22 Z1186 22)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),(R u37 (R u1 Z1666 1) 37),Z2686,Z3837⟩,⟨Z581,Z1958,(R (R Z2884 u52 52) u64 64),(R Z3974 u14 14)⟩,⟨(R u90 (R u66 Z910 66) 90),(R Z2220 u123 123),(R Z3259 u123 123),Z4119⟩,⟨(R u57 Z1254 57),Z2420,Z3616,(R u57 Z1254 57)⟩⟩,⟨⟨(R u7 Z338 7),Z1787,(R u101 Z2738 101),Z3878⟩,⟨(R u7 Z713 7),Z2031,(R u57 Z2922 57),(R Z3995 u20 20)⟩,⟨(R Z1021 u92 92),Z2264,(R Z3314 u126 126),Z4137⟩,⟨Z1447,Z2486,Z3668,Z1447⟩⟩,⟨⟨(R u90 Z478 90),Z1845,Z2791,Z3923⟩,⟨Z775,(R u57 Z2070 57),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z4069⟩,⟨(R u7 Z1137 7),Z2330,Z3380,Z4157⟩,⟨Z1556,(R (R Z2567 u52 52) u58 58),Z3752,Z1556⟩⟩⟩,⟨⟨⟨Z159,Z1623,Z2674,Z3801⟩,⟨Z554,(R u37 Z1907 37),Z2850,Z3957⟩,⟨Z805,(R Z2169 u122 122),Z3211,Z4106⟩,⟨(R u22 Z1198 22),Z2389,Z3534,(R u22 Z1198 22)⟩⟩,⟨⟨(R u7 Z304 7),Z1723,Z2690,Z3860⟩,⟨(R Z597 u92 92),(R u37 (R u7 Z1974 7) 37),Z2893,(R Z3979 u14 14)⟩,⟨(R u91 Z952 91),Z2252,Z3295,Z4123⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2435,Z3620,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1813 u67 67) u97 97),Z2753,Z3882⟩,⟨(R u7 Z723 7),Z2049,(R (R (R u57 Z2929 57) u58 58) u61 61),Z4051⟩,⟨(R u22 Z1028 22),Z2268,Z3321,Z4142⟩,⟨(R (R Z1472 u30 30) u61 61),(R u57 Z2493 57),Z3696,(R (R Z1472 u30 30) u61 61)⟩⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z1868,Z2806,Z3933⟩,⟨(R Z779 u14 14),(R u121 Z2093 121),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4073⟩,⟨(R u7 Z1148 7),(R u62 Z2341 62),Z3386,Z4162⟩,⟨Z1569,(R Z2592 u122 122),Z3758,Z1569⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z1588,(R Z2616 u52 52),Z3775⟩,⟨(R Z514 u27 27),(R u37 Z1880 37),Z2815,Z3945⟩,⟨Z791,(R (R Z2140 u44 44) u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4082⟩,⟨(R u71 Z1167 71),Z2359,Z3427,(R u71 Z1167 71)⟩⟩,⟨⟨(R u66 Z181 66),(R (R Z1632 u30 30) u64 64),Z2679,Z3826⟩,⟨(R Z569 u44 44),(R u37 Z1913 37),Z2862,(R Z3966 u14 14)⟩,⟨(R u1 Z823 1),(R Z2195 u44 44),(R (R Z3234 u61 61) u64 64),Z4111⟩,⟨Z1225,Z2406,Z3589,Z1225⟩⟩,⟨⟨(R u71 Z320 71),(R u66 Z1751 66),Z2696,Z3866⟩,⟨Z692,Z2011,Z2907,(R Z3988 u20 20)⟩,⟨Z1000,Z2257,Z3300,Z4130⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R (R Z2461 u44 44) u64 64),Z3654,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z368 71),Z1822,(R u22 Z2766 22),(R Z3897 u14 14)⟩,⟨(R u71 Z742 71),Z2054,(R u57 Z3000 57),Z4058⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2273,Z3333,Z4148⟩,⟨(R Z1499 u89 89),(R u121 Z2519 121),Z3713,(R Z1499 u89 89)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u91 Z1597 91),Z2627,Z3782⟩,⟨(R u91 Z538 91),(R u101 Z1892 101),Z2830,Z3950⟩,⟨Z798,Z2144,(R u121 Z3144 121),Z4091⟩,⟨(R u71 Z1175 71),Z2370,Z3439,(R u71 Z1175 71)⟩⟩,⟨⟨Z185,(R Z1655 u92 92),Z2683,Z3830⟩,⟨Z574,(R u101 Z1939 101),(R (R Z2880 u52 52) u64 64),(R Z3971 u14 14)⟩,⟨(R u90 (R u66 Z904 66) 90),Z2205,Z3251,Z4116⟩,⟨(R Z1229 u86 86),Z2414,Z3613,(R Z1229 u86 86)⟩⟩,⟨⟨(R u71 Z332 71),(R Z1759 u97 97),(R u37 Z2716 37),Z3875⟩,⟨Z700,Z2028,Z2911,(R Z3992 u20 20)⟩,⟨(R Z1017 u92 92),Z2261,Z3310,Z4134⟩,⟨Z1413,Z2483,Z3663,Z1413⟩⟩,⟨⟨Z440,(R (R Z1842 u44 44) u52 52),(R u62 (R u22 Z2771 22) 62),Z3911⟩,⟨Z758,Z2061,(R u57 Z3011 57),Z4065⟩,⟨(R (R u22 Z1102 22) u30 30),(R u37 Z2291 37),Z3353,Z4153⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z2563 u52 52) u58 58),Z3722,(R (R Z1550 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1611,(R Z2644 u123 123),Z3787⟩,⟨Z549,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2839,Z3954⟩,⟨Z802,(R Z2166 u122 122),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),Z4103⟩,⟨Z1191,Z2383,Z3470,Z1191⟩⟩,⟨⟨(R u66 Z284 66),(R u37 (R u1 Z1672 1) 37),Z2687,Z3854⟩,⟨(R Z593 u92 92),(R u37 (R u7 Z1962 7) 37),(R (R Z2885 u52 52) u64 64),(R Z3975 u14 14)⟩,⟨Z917,(R Z2221 u123 123),(R Z3260 u123 123),Z4120⟩,⟨(R u90 Z1331 90),Z2427,Z3617,(R u90 Z1331 90)⟩⟩,⟨⟨(R u7 Z341 7),Z1788,(R u101 Z2740 101),Z3879⟩,⟨(R u7 Z714 7),Z2033,(R u57 Z2926 57),(R Z3996 u20 20)⟩,⟨(R Z1022 u92 92),Z2265,(R Z3316 u126 126),Z4139⟩,⟨(R (R Z1469 u30 30) u61 61),Z2487,Z3670,(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z1865,(R (R Z2801 u86 86) u126 126),Z3925⟩,⟨Z776,(R u57 Z2074 57),(R (R (R Z3074 u52 52) u58 58) u64 64),Z4070⟩,⟨(R u7 Z1139 7),(R u62 Z2332 62),Z3382,Z4158⟩,⟨Z1557,(R Z2588 u122 122),Z3754,Z1557⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),(R (R Z1628 u30 30) u64 64),Z2675,Z3806⟩,⟨Z557,(R u37 Z1908 37),Z2855,Z3959⟩,⟨Z807,Z2170,Z3230,Z4107⟩,⟨Z1202,Z2392,Z3582,Z1202⟩⟩,⟨⟨(R u7 Z306 7),Z1724,Z2691,Z3861⟩,⟨(R Z598 u92 92),(R u101 (R u71 Z1988 71) 101),Z2894,(R Z3983 u20 20)⟩,⟨(R u91 Z961 91),Z2253,Z3296,Z4124⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2437,Z3635,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1814 u67 67) u97 97),(R u62 Z2755 62),Z3883⟩,⟨(R u7 Z725 7),Z2050,(R u121 Z2939 121),Z4054⟩,⟨(R u22 Z1030 22),Z2269,Z3322,Z4143⟩,⟨(R Z1473 u61 61),(R u57 Z2497 57),Z3707,(R Z1473 u61 61)⟩⟩,⟨⟨(R u90 Z485 90),Z1869,Z2807,Z3937⟩,⟨(R Z780 u14 14),(R u121 Z2096 121),Z3095,Z4074⟩,⟨(R u7 Z1149 7),(R u62 Z2343 62),Z3390,Z4164⟩,⟨(R Z1579 u27 27),(R Z2593 u122 122),Z3759,(R Z1579 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2149585 ok2149585)
