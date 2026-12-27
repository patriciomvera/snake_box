import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408153) (lf 155653) (lf 155653)) (lf 123705863938201) (lf 12953542831) (lf 1843297)) (node (node (lf 11678236816) (lf 3195205) (lf 11678236816) (lf 11678236816)) (lf 127005875298467) (lf 114912455614661) (lf 1925227)) (node (node (lf 117110136316053) (lf 3309935) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 48933972369477) (lf 1080995317913796782)) (node (node (lf 981886983952621714) (lf 138550948364346) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437512780695877238806) (lf 6107586587) (lf 139104060407996))) (node (node (node (lf 10000343173) (lf 3522847) (lf 10000343173) (lf 10000343173)) (lf 2886000675) (lf 1144019870952112302) (lf 6913040483)) (node (node (lf 14026940553) (lf 3178833) (lf 14026940553) (lf 14026940553)) (lf 58827831861283) (lf 7315529805) (lf 1941613)) (node (node (lf 10256632915856673923090) (lf 3187075) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16174686381) (lf 990909030104334484) (lf 1007715)) (node (node (lf 103914386137229) (lf 1966192) (lf 103914386137229) (lf 103914386137229)) (lf 9224218816401005428890) (lf 53332555767837) (lf 8389533793))) (node (node (node (lf 84122371432581) (lf 3457327) (lf 84122371432581) (lf 84122371432581)) (lf 55528894275619) (lf 55531042054213) (lf 1603336999258325028)) (node (node (lf 10403111059) (lf 3539287) (lf 10403111059) (lf 10403111059)) (lf 59926672416811) (lf 8707854109071898083468) (lf 139104396091627)) (node (node (lf 48930482233353) (lf 3539327) (lf 48930482233353) (lf 48930482233353)) (lf 12282405043) (lf 1777753) (lf 8523800631)) (node (lf 10805829783) (lf 68723839311917) (lf 123709890928845) (lf 3350935))) (node (node (node (lf 95117487743109) (lf 3178809) (lf 95117487743109) (lf 95117487743109)) (lf 15369412773) (lf 1630279) (lf 13208400242012120989734)) (node (node (lf 46732801155093) (lf 3506533) (lf 46732801155093) (lf 46732801155093)) (lf 8707655931444491223180) (lf 1008921229187940496) (lf 9298240007367613317292)) (node (node (lf 32437673631771) (lf 131952938975276) (lf 32437673631771) (lf 32437673631771)) (lf 11363446580124630417428) (lf 119311441666201) (lf 16980599003)) (node (lf 53328528777241) (lf 106115557138605) (lf 53332690001951) (lf 3211535)))) (node (node (node (node (lf 1335443) (lf 3522841) (lf 1335443) (lf 1335443)) (lf 106113677861009) (lf 12953510047) (lf 123710025212121)) (node (node (lf 3288473613) (lf 3408201) (lf 3288473613) (lf 3288473613)) (lf 1368229) (lf 14564270277) (lf 7449960491)) (node (node (lf 117110136283269) (lf 3457393) (lf 117110136283269) (lf 117110136283269)) (lf 35737416605713) (lf 12544182333624451366932) (lf 7584211053)) (node (node (lf 51129505521685) (lf 139650862661696) (lf 51129505521685) (lf 51129505521685)) (lf 100617260679318) (lf 14832853147) (lf 8523735135))) (node (node (node (lf 13221601413) (lf 3522851) (lf 13221601413) (lf 13221601413)) (lf 11476967587) (lf 1144016572148727966) (lf 6913024035)) (node (node (lf 7674638256168252833928) (lf 3342675) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129204361732267) (lf 6241755149) (lf 59930565189677)) (node (node (lf 118207768879251) (lf 3391869) (lf 118207768879251) (lf 118207768879251)) (lf 12953460881) (lf 103367511432038939215151174) (lf 811059)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 68725718556749) (lf 1729451534465237088))) (node (node (node (lf 10268844169) (lf 3375413) (lf 10268844169) (lf 10268844169)) (lf 55528894275589) (lf 46734412128261) (lf 130307497681093)) (node (node (lf 1220629) (lf 3244383) (lf 1220629) (lf 1220629)) (lf 59926672416781) (lf 62128917192777) (lf 139104396091621)) (node (node (lf 84628054252200188107210760) (lf 1245208) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12550856883) (lf 53332287348809) (lf 13798732086115580952630)) (node (lf 1302683) (lf 68723570810909) (lf 123709890863261) (lf 3457285))) (node (node (node (lf 95118293049477) (lf 3440955) (lf 95118293049477) (lf 95118293049477)) (lf 8412526040113556504708) (lf 127008023060679) (lf 15503777959)) (node (node (lf 46732801122309) (lf 3424615) (lf 46732801122309) (lf 46732801122309)) (lf 3288719403) (lf 6107603027) (lf 62129856897071)) (node (node (lf 10404224882845128286226) (lf 100067638165556) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 99517816152213) (lf 123709622395033) (lf 17114816699)) (node (lf 35736342700049) (lf 139101174472877) (lf 12913288357932669026334) (lf 3326223)))) (node (node (node (node (lf 1409359877) (lf 3326235) (lf 1409359877) (lf 1409359877)) (lf 7084274890716363292816) (lf 12550856879) (lf 123710025113761)) (node (node (lf 5436088337) (lf 3162443) (lf 5436088337) (lf 5436088337)) (lf 1351817) (lf 181426532859980) (lf 15906726115)) (node (node (lf 1237015) (lf 3424627) (lf 1237015) (lf 1237015)) (lf 11879702701) (lf 119311307530389) (lf 16175194349)) (node (node (lf 85837127663780156267462668) (lf 126458199326806) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 35737953542169) (lf 9224371956933029675162) (lf 17114718431))) (node (node (node (lf 7231862348606289805445) (lf 3227943) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12013854883) (lf 12953559217) (lf 15504007331)) (node (node (lf 1812127763) (lf 3473749) (lf 1812127763) (lf 1812127763)) (lf 102816082649251) (lf 14832771277) (lf 62129722662957)) (node (node (lf 100615985488019) (lf 3506557) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 119311441748119) (lf 2056403)) (node (lf 8117414155484147122316) (lf 68723570860085) (lf 105180088500219139439820828) (lf 3195139))) (node (node (node (lf 900803498022609028) (lf 3506485) (lf 900803498022609028) (lf 900803498022609028)) (lf 15369281699) (lf 117111747322053) (lf 1062975421309026468)) (node (node (lf 29139004465171) (lf 3408225) (lf 29139004465171) (lf 29139004465171)) (lf 90673421184014633310388236) (lf 12396716473473078755344) (lf 132507057627309)) (node (node (lf 88520954929289) (lf 105563585773596) (lf 88520954929289) (lf 88520954929289)) (lf 12550824083) (lf 53332287332377) (lf 8389615707)) (node (lf 1826975) (lf 106115557187741) (lf 139103053717661) (lf 3522821))) (node (node (node (lf 918828891648401540) (lf 3350935) (lf 918828891648401540) (lf 918828891648401540)) (lf 56628540203047) (lf 1646665) (lf 1892581)) (node (node (lf 99516339626131) (lf 3359083) (lf 99516339626131) (lf 99516339626131)) (lf 11142328842871013457958) (lf 12470404365078758055954) (lf 13503584176538450182190)) (node (node (lf 102815008792731) (lf 1474612) (lf 102815008792731) (lf 102815008792731)) (lf 99517749035156) (lf 1008925627771322520) (lf 8389615709)) (node (lf 87046201075363972919820304) (lf 139100905971869) (lf 140202833862871) (lf 3391763)))) (node (node (node (node (lf 4630618117) (lf 3473693) (lf 4630618117) (lf 4630618117)) (lf 8265006124671624741008) (lf 17114292383) (lf 1013431976714698912)) (node (node (lf 11879456909) (lf 3293515) (lf 11879456909) (lf 11879456909)) (lf 32438613270563) (lf 15705260236) (lf 16040943787)) (node (node (lf 47830836387863) (lf 3228023) (lf 47830836387863) (lf 47830836387863)) (lf 16174686383) (lf 121510330671253) (lf 1007735)) (node (node (lf 103914386186381) (lf 1835104) (lf 103914386186381) (lf 103914386186381)) (lf 11585104750433446281258) (lf 68725718605909) (lf 8523849793))) (node (node (node (lf 40133852209157) (lf 3440941) (lf 40133852209157) (lf 40133852209157)) (lf 8338730055520019054755) (lf 1613893) (lf 59930162520101)) (node (node (lf 10134659219) (lf 3408215) (lf 10134659219) (lf 10134659219)) (lf 1053944579064422562) (lf 13758931085) (lf 68726792429613)) (node (node (lf 963857191877664914) (lf 3408255) (lf 963857191877664914) (lf 963857191877664914)) (lf 3959873587) (lf 999917878962176150) (lf 1728691)) (node (lf 6375596059) (lf 35738221977645) (lf 123709890977949) (lf 3260675))) (node (node (node (lf 42334217805837) (lf 3424567) (lf 42334217805837) (lf 42334217805837)) (lf 12148121765) (lf 1026937276964864197) (lf 13208400242012121219142)) (node (node (lf 29139004497941) (lf 3375461) (lf 29139004497941) (lf 29139004497941)) (lf 130304812884133) (lf 132506252353737) (lf 139104127393965)) (node (node (lf 972861642219094152) (lf 139648446742556) (lf 972861642219094152) (lf 972861642219094152)) (lf 31339638579221) (lf 119311441764553) (lf 8255135803)) (node (lf 53328528793629) (lf 139100906021045) (lf 9298154428528259072156) (lf 3178765))) (node (node (node (lf 148437157003280) (lf 3473729) (lf 148437157003280) (lf 148437157003280)) (lf 12282290339) (lf 12101424440460528091144) (lf 1974501)) (node (node (lf 99516339658901) (lf 3539307) (lf 99516339658901) (lf 99516339658901)) (lf 1433771) (lf 14698602707) (lf 140203907735727)) (node (node (lf 120407194820755) (lf 131953610063926) (lf 120407194820755) (lf 120407194820755)) (lf 31339772698647) (lf 8255152219) (lf 139105000063196)) (node (lf 123705863954585) (lf 9298023808194401697948) (lf 140202699579551) (lf 3227927))))) (node (node (node (node (node (lf 141839281831940) (lf 3424537) (lf 141839281831940) (lf 141839281831940)) (lf 106113677893777) (lf 12953542815) (lf 6510338129)) (node (node (lf 1187857) (lf 3227973) (lf 1187857) (lf 1187857)) (lf 1035927981531652258) (lf 14027399367) (lf 7449976939)) (node (node (lf 99516339626117) (lf 3342703) (lf 99516339626117) (lf 99516339626117)) (lf 35737416622125) (lf 51132995510293) (lf 1144046262788374702)) (node (node (lf 1286173) (lf 139650460008506) (lf 1286173) (lf 1286173)) (lf 12282388647) (lf 14967087323) (lf 2089087))) (node (node (node (lf 13221568645) (lf 3178785) (lf 13221568645) (lf 13221568645)) (lf 6644129827) (lf 1144019870952112286) (lf 7181475939)) (node (node (lf 11879587985) (lf 3211601) (lf 11879587985) (lf 11879587985)) (lf 10994736874783114616866) (lf 6241755205) (lf 62129722712165)) (node (node (lf 10256777031044749778962) (lf 3219847) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 106114751766673) (lf 990910679573102740) (lf 1007699)) (node (node (lf 121506572181645) (lf 2064508) (lf 121506572181645) (lf 121506572181645)) (lf 1548349) (lf 68725987057741) (lf 8389533761))) (node (node (node (lf 9731907717) (lf 3506479) (lf 9731907717) (lf 9731907717)) (lf 29140078338053) (lf 46734143692805) (lf 13134568224772871192612)) (node (node (lf 12013723795) (lf 3244381) (lf 12013723795) (lf 12013723795)) (lf 24741897609229) (lf 1712209) (lf 132507057873069)) (node (node (lf 84628054144109948558278664) (lf 3211649) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12550840499) (lf 53332287348821) (lf 7986798679)) (node (lf 1319071) (lf 68723839311901) (lf 139103322218709) (lf 3375365))) (node (node (node (lf 112709673787525) (lf 3277113) (lf 112709673787525) (lf 112709673787525)) (lf 15369281669) (lf 56630687899719) (lf 16040911075)) (node (node (lf 29139004465157) (lf 3539301) (lf 29139004465157) (lf 29139004465157)) (lf 8707709976289488486540) (lf 1080978823225868432) (lf 1957999)) (node (node (lf 32437539397651) (lf 1409068) (lf 32437539397651) (lf 32437539397651)) (lf 11363464594523139899412) (lf 123709622493385) (lf 16980598971)) (node (lf 35736342732817) (lf 106115557138589) (lf 69825364451415) (lf 3244303)))) (node (node (node (node (lf 10872832132) (lf 3195163) (lf 10872832132) (lf 10872832132)) (lf 123705863905425) (lf 17114341559) (lf 123710025212113)) (node (node (lf 2214731785) (lf 3424585) (lf 2214731785) (lf 2214731785)) (lf 11879637129) (lf 14564335817) (lf 7181459499)) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62126769446957) (lf 12544200348022960848916) (lf 62129856946257)) (node (node (lf 85835946946058649289785356) (lf 1638472) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35737953558581) (lf 14967070931) (lf 14093884496544902529118))) (node (node (node (lf 11074183301) (lf 3178789) (lf 11074183301) (lf 11074183301)) (lf 12013838499) (lf 1581121) (lf 15772459235)) (node (node (lf 1204243) (lf 3375445) (lf 1204243) (lf 1204243)) (lf 102815948431523) (lf 7315496973) (lf 68726792478765)) (node (node (lf 100615985504407) (lf 3416479) (lf 100615985504407) (lf 100615985504407)) (lf 16174817457) (lf 103367511432038939215151126) (lf 679987)) (node (lf 8117288054694580748428) (lf 68723839311931) (lf 51132995575837) (lf 1729450434148171840))) (node (node (node (lf 110511187435657) (lf 3391797) (lf 110511187435657) (lf 110511187435657)) (lf 10773348923200854310916) (lf 55531042021381) (lf 125909316706469)) (node (node (lf 15944596496403) (lf 3277151) (lf 15944596496403) (lf 15944596496403)) (lf 59927477723173) (lf 53331750363153) (lf 132507057823949)) (node (node (lf 84628054252200188107194376) (lf 94568469331996) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12282388643) (lf 53332287348761) (lf 2056315)) (node (lf 14966579355) (lf 68723570745373) (lf 139103322218653) (lf 3482023))) (node (node (node (lf 112710479093893) (lf 3473723) (lf 112710479093893) (lf 112710479093893)) (lf 1368103) (lf 14362935495) (lf 131407143526599)) (node (node (lf 86321931657363) (lf 3457383) (lf 86321931657363) (lf 86321931657363)) (lf 3154468903) (lf 5704933395) (lf 69826438324327)) (node (node (lf 10404368998033204142098) (lf 102266661453876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996881045) (lf 1008925627905638600) (lf 16846250171)) (node (lf 53328528744465) (lf 139101174472861) (lf 123710025195735) (lf 3440913)))) (node (node (node (node (lf 2483101701) (lf 3375389) (lf 2483101701) (lf 2483101701)) (lf 8264866511433774596240) (lf 12550856863) (lf 123709890961617)) (node (node (lf 82209907429036952849055752) (lf 3195211) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 96768164659336) (lf 1794253) (lf 15906726059)) (node (node (lf 30238247673875) (lf 3473779) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783085) (lf 121510330785941) (lf 132507192107217)) (node (node (lf 85837127663781805736230924) (lf 131955757547606) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1405154423445291032) (lf 1810525) (lf 140204511707358))) (node (node (node (lf 1122313) (lf 3260711) (lf 1122313) (lf 1122313)) (lf 15235080355) (lf 12953559201) (lf 15772442787)) (node (node (lf 5570224147) (lf 3490133) (lf 5570224147) (lf 5570224147)) (lf 837765199746654370) (lf 15906513101) (lf 68727060930605)) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (lf 3959857203) (lf 122609976631495) (lf 2056371)) (node (lf 8117414157133615890572) (lf 33539064438813) (lf 105181121531399715726917660) (lf 3219847))) (node (node (node (lf 1155085) (lf 3522869) (lf 1155085) (lf 1155085)) (lf 99517413499043) (lf 125908377247941) (lf 1892455)) (node (node (lf 46731190509587) (lf 3490145) (lf 46731190509587) (lf 46731190509587)) (lf 90673421238059478307602444) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 88520954912905) (lf 116558702215196) (lf 88520954912905) (lf 88520954912905)) (lf 6863008549520194945170) (lf 48933972287513) (lf 8389615675)) (node (lf 1318945) (lf 139101174472891) (lf 139103053652125) (lf 3547567))) (node (node (node (lf 918828892453707908) (lf 3375425) (lf 918828892453707908) (lf 918828892453707908)) (lf 1324087980348203042) (lf 40136939708425) (lf 16175128777)) (node (node (lf 117108525670547) (lf 3391851) (lf 117108525670547) (lf 117108525670547)) (lf 11879702699) (lf 14430150867) (lf 140203907735787)) (node (node (lf 120407194837147) (lf 138550545711156) (lf 120407194837147) (lf 120407194837147)) (lf 846776247694688404) (lf 1794139) (lf 14020088513050138345532)) (node (lf 88521357631641) (lf 139100905906333) (lf 123710025162911) (lf 3424531)))) (node (node (node (node (lf 2483200005) (lf 3490077) (lf 2483200005) (lf 2483200005)) (lf 8265006124671490523280) (lf 17114259631) (lf 1013431976446263456)) (node (node (lf 14026940557) (lf 3342667) (lf 14026940557) (lf 14026940557)) (lf 58827831877675) (lf 1679437) (lf 15772442795)) (node (node (lf 47832447000599) (lf 3252619) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607919) (lf 990910679573217476) (lf 974947)) (node (node (lf 121508719730843) (lf 1867876) (lf 121508719730843) (lf 121508719730843)) (lf 11585104750433446281242) (lf 51133398294557) (lf 8523751521))) (node (node (node (lf 40133852274697) (lf 3457325) (lf 40133852274697) (lf 40133852274697)) (lf 1351717) (lf 46734412161093) (lf 59930162274341)) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (lf 1417261) (lf 15906611405) (lf 59930162339885)) (node (node (lf 963870386419859607) (lf 3441023) (lf 963870386419859607) (lf 963870386419859607)) (lf 3691405331) (lf 972895731106496662) (lf 137454121795762)) (node (lf 6375596055) (lf 35738221977629) (lf 139103053766869) (lf 3285391))) (node (node (node (lf 9887797112474236461060) (lf 3473719) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11611185285) (lf 954875284611965060) (lf 13208400242012121219110)) (node (node (lf 46731190542357) (lf 3391845) (lf 46731190542357) (lf 46731190542357)) (lf 130303739076749) (lf 123709085524113) (lf 9298240007368016167084)) (node (node (lf 972865490711134344) (lf 98967589650476) (lf 972865490711134344) (lf 972865490711134344)) (lf 31339638464533) (lf 119311441764505) (lf 114248139091603012690067514)) (node (lf 35736342749209) (lf 103916399599773) (lf 1826911) (lf 3195149))) (node (node (node (lf 1302673) (lf 3522881) (lf 1302673) (lf 1302673)) (lf 15503515811) (lf 12101460469257547055112) (lf 1876169)) (node (node (lf 117108525703317) (lf 3309933) (lf 117108525703317) (lf 117108525703317)) (lf 16040452267) (lf 14430134419) (lf 140203773485287)) (node (node (lf 837756402579759250) (lf 1490998) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437512781245968695334) (lf 6241869851) (lf 139105000063164)) (node (lf 123708011454623) (lf 9298023808194401632412) (lf 1008928926708973726) (lf 3277079))))) (node (node (node (node (node (lf 1204357) (lf 3473689) (lf 1204357) (lf 1204357)) (lf 123705863938193) (lf 17114341563) (lf 6510321753)) (node (node (lf 1140957193) (lf 3260743) (lf 1140957193) (lf 1140957193)) (lf 11879637157) (lf 14564270279) (lf 7315742763)) (node (node (lf 117108525670533) (lf 3375473) (lf 117108525670533) (lf 117108525670533)) (lf 62125695688749) (lf 12544200349672429731908) (lf 1144045712696983726)) (node (node (lf 18143888236557) (lf 1572928) (lf 18143888236557) (lf 18143888236557)) (lf 12282388631) (lf 14832853203) (lf 8523833455))) (node (node (node (lf 10000375941) (lf 3359011) (lf 10000375941) (lf 10000375941)) (lf 87650737709102135901454371) (lf 1144019870952046750) (lf 6778806307)) (node (node (lf 14027071633) (lf 3227987) (lf 14027071633) (lf 14027071633)) (lf 96218878664867) (lf 7315497029) (lf 62129722712109)) (node (node (lf 10256777044239291965458) (lf 3277179) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 132504104607917) (lf 1761367) (lf 1007667)) (node (node (lf 121508719730837) (lf 2080894) (lf 121508719730837) (lf 121508719730837)) (lf 35738222026805) (lf 53332555702301) (lf 8389402689))) (node (node (node (lf 10268778629) (lf 3178801) (lf 10268778629) (lf 10268778629)) (lf 55528894341157) (lf 55530236715013) (lf 1603340847750348836)) (node (node (lf 14161207443) (lf 3277149) (lf 14161207443) (lf 14161207443)) (lf 59926403964965) (lf 53331750395977) (lf 139104127639781)) (node (node (lf 84628054252200188107210772) (lf 3244417) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12148170915) (lf 48934106603593) (lf 7986798647)) (node (lf 14966595743) (lf 33538661785629) (lf 123709890928797) (lf 3424517))) (node (node (node (lf 95118293082253) (lf 3359035) (lf 95118293082253) (lf 95118293082253)) (lf 99517413499013) (lf 179226167279687) (lf 15504007335)) (node (node (lf 46731190509573) (lf 3359079) (lf 46731190509573) (lf 46731190509573)) (lf 8707709974640019669132) (lf 1728595) (lf 62129856929895)) (node (node (lf 50031738724379) (lf 138550008840236) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608667668) (lf 123709622493337) (lf 17114816747)) (node (lf 53328528777233) (lf 139101174472885) (lf 52232909938719) (lf 3260687)))) (node (node (node (node (lf 1089541) (lf 3244315) (lf 1089541) (lf 1089541)) (lf 123708011454617) (lf 17114341551) (lf 123710025179345)) (node (node (lf 3288473609) (lf 3457353) (lf 3288473609) (lf 3288473609)) (lf 11879620745) (lf 7969930299079227113608) (lf 109412288176133265261609002)) (node (node (lf 7822122132367603810436) (lf 3359091) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62125695672337) (lf 12544200349672429617172) (lf 7584210993)) (node (node (lf 85837127537679366701088780) (lf 123159530176596) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 31339772813337) (lf 16846151899) (lf 17114816751))) (node (node (node (lf 13221666949) (lf 3227941) (lf 13221666949) (lf 13221666949)) (lf 15235063971) (lf 4362543153) (lf 15369789603)) (node (node (lf 1543675923) (lf 3391829) (lf 1543675923) (lf 1543675923)) (lf 129204227498147) (lf 100344827939109294114897932) (lf 68727060930661)) (node (node (lf 118208171548823) (lf 3441021) (lf 118208171548823) (lf 118208171548823)) (lf 16174686353) (lf 103367511405016791359471638) (lf 13651140118577370775602)) (node (lf 8117414157133615939732) (lf 33539064504365) (lf 68725718556701) (lf 3162371))) (node (node (node (lf 13490069641) (lf 3424565) (lf 13490069641) (lf 13490069641)) (lf 11611185315) (lf 11953940561512800755716) (lf 15906676901)) (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (lf 59926403915789) (lf 62127843385361) (lf 139104396091597)) (node (node (lf 88520954929301) (lf 98966515908636) (lf 88520954929301) (lf 88520954929301)) (lf 12282388627) (lf 48934106505241) (lf 8523849851)) (node (lf 1302679) (lf 106115557187765) (lf 139103053717709) (lf 3490053))) (node (node (node (lf 112711552966797) (lf 3506491) (lf 112711552966797) (lf 112711552966797)) (lf 56628003266595) (lf 15436677319) (lf 1071983720075411622)) (node (node (lf 99516071190675) (lf 3506535) (lf 99516071190675) (lf 99516071190675)) (lf 7449468971) (lf 6107619411) (lf 69826438291503)) (node (node (lf 10404369013426501148690) (lf 105565196386356) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103366241173668) (lf 977398781112287384) (lf 16846119099)) (node (lf 53330676293657) (lf 103915996946589) (lf 140202833862875) (lf 3490065)))) (node (node (node (node (lf 4630585349) (lf 3391773) (lf 4630585349) (lf 4630585349)) (lf 8265006124671624773784) (lf 17114292407) (lf 1013431976714764496)) (node (node (lf 9731940489) (lf 3244363) (lf 9731940489) (lf 9731940489)) (lf 1400875) (lf 1925325) (lf 16040943843)) (node (node (lf 47830433718291) (lf 3506547) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849709) (lf 117112149942421) (lf 132507057660081)) (node (node (lf 103914654638235) (lf 1753174) (lf 103914654638235) (lf 103914654638235)) (lf 1531963) (lf 53332555817045) (lf 8523849841))) (node (node (node (lf 13745036271621) (lf 3309863) (lf 13745036271621) (lf 13745036271621)) (lf 12013887651) (lf 106115557105825) (lf 1053968771944571042)) (node (node (lf 5570256915) (lf 3539285) (lf 5570256915) (lf 5570256915)) (lf 1053937981860438178) (lf 14832738501) (lf 62129722466349)) (node (node (lf 118209782210711) (lf 3359103) (lf 118209782210711) (lf 118209782210711)) (lf 3557187619) (lf 122609976533143) (lf 1859795)) (node (lf 1302559) (lf 68723570860077) (lf 123709890978005) (lf 3227907))) (node (node (node (lf 24740957921293) (lf 3359031) (lf 24740957921293) (lf 24740957921293)) (lf 125905692565667) (lf 117111747289221) (lf 61029808365607)) (node (node (lf 46732801122323) (lf 3514795) (lf 46732801122323) (lf 46732801122323)) (lf 130304812916909) (lf 123709085556881) (lf 139104127590573)) (node (node (lf 720660063086346376) (lf 1277980) (lf 720660063086346376) (lf 720660063086346376)) (lf 1482805) (lf 53332287234073) (lf 8523833403)) (node (lf 18144022470681) (lf 103916399665325) (lf 8265136760400524181660) (lf 3178761))) (node (node (node (lf 253969) (lf 3408193) (lf 253969) (lf 253969)) (lf 1324114368627269666) (lf 48933166964745) (lf 1974503)) (node (node (lf 117110136283283) (lf 3441003) (lf 117110136283283) (lf 117110136283283)) (lf 1450159) (lf 14698586323) (lf 132507192090799)) (node (node (lf 102814874558611) (lf 139650057355316) (lf 102814874558611) (lf 102814874558611)) (lf 103366241058964) (lf 6376104027) (lf 139105067180221)) (node (lf 123705863954589) (lf 7084401006900703232156) (lf 140202833862815) (lf 3522835)))) (node (node (node (node (lf 4630814725) (lf 3522845) (lf 4630814725) (lf 4630814725)) (lf 1335331) (lf 17114259615) (lf 1013430876934635680)) (node (node (lf 10805715081) (lf 3440973) (lf 10805715081) (lf 10805715081)) (lf 32438747488291) (lf 5436448837) (lf 16846250155)) (node (node (lf 47832446984211) (lf 3277175) (lf 47832446984211) (lf 47832446984211)) (lf 12953460909) (lf 990910679573217428) (lf 974931)) (node (node (lf 103914654638229) (lf 1884262) (lf 103914654638229) (lf 103914654638229)) (lf 12685107371) (lf 53332555767885) (lf 8523751489))) (node (node (node (lf 1188963496839159812) (lf 3522861) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 29140078338083) (lf 55530505183301) (lf 1603340847750594628)) (node (node (lf 12013707411) (lf 3473751) (lf 12013707411) (lf 12013707411)) (lf 26941055131685) (lf 14832738445) (lf 68726792233005)) (node (node (lf 963870386419851410) (lf 3473791) (lf 963870386419851410) (lf 963870386419851410)) (lf 3959840803) (lf 999917878962077846) (lf 8523800679)) (node (lf 10551960966121102983190) (lf 68723839311925) (lf 121510733455517) (lf 3293443))) (node (node (node (lf 9887797121270329483268) (lf 3506487) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15369347237) (lf 1026932878649892996) (lf 13208364209366475784230)) (node (node (lf 29138736029701) (lf 3424613) (lf 29138736029701) (lf 29138736029701)) (lf 6936768500368374268044) (lf 132506252353681) (lf 8855504637150434525356)) (node (node (lf 972865490711117960) (lf 102266124582956) (lf 972865490711117960) (lf 972865490711117960)) (lf 11363464596172608782372) (lf 123709622509769) (lf 17114833147)) (node (lf 18143888220177) (lf 139100906021037) (lf 53332690034775) (lf 3244301))) (node (node (node (lf 1433745) (lf 3547567) (lf 1433745) (lf 1433745)) (lf 12282355879) (lf 12101460473106039095304) (lf 1974473)) (node (node (lf 99516071190661) (lf 3211631) (lf 99516071190661) (lf 99516071190661)) (lf 1433767) (lf 981902380739747986) (lf 140203773485231)) (node (node (lf 981871590655615122) (lf 105565599039546) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437512781245968695318) (lf 8255168603) (lf 139104999932092)) (node (lf 88521223381137) (lf 9298010295745849426076) (lf 1144037465621479582) (lf 3326231))))) (node (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (lf 123708011454621) (lf 12953510063) (lf 106389051217826615441096736)) (node (node (lf 2214731789) (lf 3375433) (lf 2214731789) (lf 2214731789)) (lf 11208532105) (lf 13490512009) (lf 7449960547)) (node (node (lf 117110136348821) (lf 3408241) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446959) (lf 12544200349672429731860) (lf 1974385)) (node (node (lf 51129237069845) (lf 138551351017536) (lf 51129237069845) (lf 51129237069845)) (lf 12282290327) (lf 16846135515) (lf 8523833439))) (node (node (node (lf 11074117765) (lf 3391779) (lf 11074117765) (lf 11074117765)) (lf 11208532131) (lf 1144019870683611294) (lf 7181492323)) (node (node (lf 14027202705) (lf 3277139) (lf 14027202705) (lf 14027202705)) (lf 102816082665643) (lf 5167947789) (lf 68726792478821)) (node (node (lf 100615582834835) (lf 3375485) (lf 100615582834835) (lf 100615582834835)) (lf 132503030833297) (lf 48934106488855) (lf 811091)) (node (node (lf 121508719730829) (lf 139654889193596) (lf 121508719730829) (lf 121508719730829)) (lf 35738222026797) (lf 68725987057693) (lf 7584096321))) (node (node (node (lf 13490004101) (lf 3244337) (lf 13490004101) (lf 13490004101)) (lf 55528357404677) (lf 55531042086981) (lf 15906676963)) (node (node (lf 7748434236364146507923) (lf 3211615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941055082509) (lf 62127843418185) (lf 139104127639725)) (node (node (lf 84628054252196339615170568) (lf 116558433779736) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12148170899) (lf 48934106603545) (lf 7986667575)) (node (lf 10671579287) (lf 68723570810925) (lf 139103322218701) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 3391803) (lf 112710479126669) (lf 112710479126669)) (lf 125906229436549) (lf 179227241136199) (lf 16040911047)) (node (node (lf 46732801187861) (lf 3408231) (lf 46732801187861) (lf 46732801187861)) (lf 8707709976289488437388) (lf 5839167571) (lf 69826572574823)) (node (node (lf 32437673615379) (lf 139649520484396) (lf 32437673615379) (lf 32437673615379)) (lf 103915996995733) (lf 119311307448473) (lf 17114816731)) (node (lf 53330676293661) (lf 106115557073053) (lf 12913153249393756520478) (lf 3293455)))) (node (node (node (node (lf 872488965) (lf 3277083) (lf 872488965) (lf 872488965)) (lf 123708011454609) (lf 17114341535) (lf 123710025179297)) (node (node (lf 5435957257) (lf 3490121) (lf 5435957257) (lf 5435957257)) (lf 1450149) (lf 876621) (lf 16040960235)) (node (node (lf 7822230220957683957892) (lf 3391859) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11216124826914795126800) (lf 121510599237843) (lf 13577312605488510795824)) (node (node (lf 85837127663781805736280084) (lf 1736788) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953558553) (lf 14967070875) (lf 17114816735))) (node (node (node (lf 13221798021) (lf 3211559) (lf 13221798021) (lf 13221798021)) (lf 11476983971) (lf 11806208974138999439392) (lf 15772475619)) (node (node (lf 1812111379) (lf 3424597) (lf 1812111379) (lf 1812111379)) (lf 129205167038635) (lf 14027432133) (lf 62129722662989)) (node (node (lf 118209782161559) (lf 3473789) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607889) (lf 103367511432038939215052822) (lf 2056419)) (node (lf 8117414157133615939724) (lf 33539064504349) (lf 68725718491165) (lf 3187075))) (node (node (node (lf 13490135177) (lf 3473717) (lf 13490135177) (lf 13490135177)) (lf 12148056227) (lf 11953940565911115702276) (lf 15369543845)) (node (node (lf 46730922074131) (lf 3342687) (lf 46730922074131) (lf 46730922074131)) (lf 90673421238059478307651620) (lf 12396644407632368042000) (lf 139104396091565)) (node (node (lf 119307280507029) (lf 102265050841116) (lf 119307280507029) (lf 119307280507029)) (lf 12550824099) (lf 53332287332425) (lf 8389615723)) (node (lf 14966579351) (lf 106115557187757) (lf 121510330736797) (lf 3514795))) (node (node (node (lf 918820095555379332) (lf 3522875) (lf 918820095555379332) (lf 918820095555379332)) (lf 56628540137507) (lf 15436792007) (lf 16175128805)) (node (node (lf 117108257235091) (lf 3539303) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 5839151123) (lf 13503584177088541573166)) (node (node (lf 87421711769747) (lf 116560312827956) (lf 87421711769747) (lf 87421711769747)) (lf 103366241173652) (lf 1008925627905540248) (lf 2072701)) (node (lf 87046200935750735069642768) (lf 139100905971885) (lf 123710025195679) (lf 3358995)))) (node (node (node (node (lf 2483134469) (lf 3440925) (lf 2483134469) (lf 2483134469)) (lf 8265006124671624773776) (lf 17114292399) (lf 1013431976714764448)) (node (node (lf 10805715085) (lf 3260747) (lf 10805715085) (lf 10805715085)) (lf 32438747504683) (lf 1925339) (lf 16846282987)) (node (node (lf 30238650343447) (lf 3539315) (lf 30238650343447) (lf 30238650343447)) (lf 12953460911) (lf 121510599237829) (lf 1085498367919390896)) (node (node (lf 121506572230805) (lf 139652339056726) (lf 121506572230805) (lf 121506572230805)) (lf 11584825526706189451290) (lf 53332555816989) (lf 8523849825))) (node (node (node (lf 40133315338245) (lf 3309867) (lf 40133315338245) (lf 40133315338245)) (lf 15235113123) (lf 106115489988768) (lf 1876069)) (node (node (lf 82814444134824463330082835) (lf 3359063) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1053944579064430763) (lf 15906480325) (lf 68726792429645)) (node (node (lf 819742003801809042) (lf 3383707) (lf 819742003801809042) (lf 819742003801809042)) (lf 3557187603) (lf 999917878962176198) (lf 1859763)) (node (lf 2080595991) (lf 68723570860061) (lf 139103322218715) (lf 3252619))) (node (node (node (lf 24740957888517) (lf 3408183) (lf 24740957888517) (lf 24740957888517)) (lf 125906229436579) (lf 125908377182341) (lf 61029808136231)) (node (node (lf 15944596496389) (lf 3539297) (lf 15944596496389) (lf 15944596496389)) (lf 103915460010125) (lf 132505178579089) (lf 130307497500845)) (node (node (lf 972865490711134356) (lf 138548935098396) (lf 972865490711134356) (lf 972865490711134356)) (lf 31339638579237) (lf 123709622509781) (lf 8255266875)) (node (lf 35736342749213) (lf 103916399665309) (lf 9298167940976811278492) (lf 3211529))) (node (node (node (lf 385055) (lf 3440961) (lf 385055) (lf 385055)) (lf 11745419427) (lf 12101460473106039095364) (lf 1892553)) (node (node (lf 86321931657349) (lf 3506539) (lf 86321931657349) (lf 86321931657349)) (lf 11745452199) (lf 14295916691) (lf 140203907735783)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 6241869907) (lf 139104127525053)) (node (lf 106113677910169) (lf 9298023808194401697964) (lf 140202699612375) (lf 3211543)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3440927) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2885984291) (lf 864793395251757214) (lf 1859683)) (node (node (lf 11879456905) (lf 3457357) (lf 11879456905) (lf 11879456905)) (lf 58827831894059) (lf 6241787981) (lf 9224444023324234498218)) (node (node (lf 47832447049751) (lf 3449251) (lf 47832447049751) (lf 47832447049751)) (lf 11879686289) (lf 972894631594852500) (lf 974899)) (node (node (lf 121508719763613) (lf 139653412798566) (lf 121508719763613) (lf 121508719763613)) (lf 12685107355) (lf 68725987057749) (lf 8523620417))) (node (node (node (lf 1188989885118226436) (lf 3359023) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 55528357404707) (lf 42336097181701) (lf 1603340847750594596)) (node (node (lf 14161191059) (lf 3490135) (lf 14161191059) (lf 14161191059)) (lf 26941055131661) (lf 15906480269) (lf 110016382146554406048989228)) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 999917328870719638) (lf 8523800663)) (node (lf 10805829787) (lf 35738221912093) (lf 139103053766813) (lf 3326211))) (node (node (node (lf 86321394720901) (lf 3522871) (lf 86321394720901) (lf 86321394720901)) (lf 12148056197) (lf 1026937276964839556) (lf 13208400238163494748198)) (node (node (lf 46730922074117) (lf 3457381) (lf 46730922074117) (lf 46730922074117)) (lf 8707709976289488486564) (lf 1080987069898653896) (lf 9298226494919463764140)) (node (node (lf 1269787) (lf 105564659515436) (lf 1269787) (lf 1269787)) (lf 11363464596172608782356) (lf 123709622509721) (lf 16980599019)) (node (lf 35736342732825) (lf 139100906021021) (lf 69825498701911) (lf 3162383))) (node (node (node (lf 1433759) (lf 3178821) (lf 1433759) (lf 1433759)) (lf 15503646887) (lf 12101460473106039078920) (lf 131956832239816)) (node (node (lf 117108257235077) (lf 3285391) (lf 117108257235077) (lf 117108257235077)) (lf 1958063) (lf 1744981) (lf 140203773452463)) (node (node (lf 981886983952629915) (lf 1523770) (lf 981886983952629915) (lf 981886983952629915)) (lf 93696104703966975552176150) (lf 6376087579) (lf 1139548160517701820)) (node (lf 106113677893785) (lf 12953542839) (lf 1144036915530088606) (lf 3375385))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x444153484d87be1df2153c1830cfa22ca0c6c0750222022c01b80830026004400a800f006600344c5895512e20a9c1d183af07920eec1e2897f134606344b18763144d0a9e4aa818b102e1f1c426895512e22a3c1b1815b06620ccc4bd897f03861044040418d8222263c4c28a371332168453d818d07460ebc1e483c5102e25fc4d189630f8e1d8c4578a8702b605640fb810f010202ec05e82a6956b0fc4559c75d0ef901d601a8075129105b6078836e80eb01d40b68111006600344aa89ad81f205540ff8201130a266450989ad07e22ac63d289a2955f1d7c556c76109312aae3ae8aa98ba22a9e1f5877c954b0ee41d2895c80eb00dc01a8083006601d44a488df8222262c4c28a371332237c548c67d1341237e3d987cb8f3626923d9c40d081e020203ac03700ea262a0b4ca090a1101d601a894902da04440098015006619dc33d899d133625544b886210c82237c3e5884f00ea1ecc2b380fb02b101d60b6803500ea004c008800106ca0d841d28331152205a2551c2ab05bd2a8620a897a916725544d087a7133215a4100815a901728241b147b382da00d403a8013002200540008971135204843fb87b3101605ac0b485810af60ccc1d2836310a223544c788b30a152a7e17c8080953b094c54a4815925620520b6c03502da252254dc6cf0f012a6630a861d038a084254bc4b7096a1de254ac3ef06d905b601b816d13152a4e3648a3c94a31b543bc4a3d8eba1de20b6ca3d14a20eec045803500ea004c0088015001e000433b867b133a266c310864111ba237c3e387cb102e213c0c983630af60cc4199816d1523297c0904a8f8ad2291c53d8998910b23fc4424a8d88d214ea545c9e50cbd294651e815f011a022c01b80830026004400a800f006600344c581110cfa19dc33d89a1133a266c4b88a330c420b44320896311ba237c3e387cb102e22c4543815b14a20c440408a8983f22a12543c54114d628c2528c2590526060c0ad815901da002c13b822f010229440fc83a3133216840c94a858f4e266251ec035129228f44c24a7984f20d2c1c44a3d806e28f44c54a6193ae1902528c2dd05be12fc0374a3d8066044451b8a3d063a020c0098015001a29e433b867b133626644ce86210c82237c3e588b114c2291c528815b049a07dc149827701012986045803500ea004c0088015001e000453d85a10a160ebc2c084e714c12946528898e9507100c0404a79806604440068a789503237c48588b094f328dc33e8971133226845098a7914ff1e844d14a3d947a00dc4c54a3d947a258a53ec2f514eb070c0404a3d801a00cc00780150022004c045808d0222057c53a867d0cee19ec4cd899d12e226841e28a3c94f716840c988170f8e213445783630e56142a53aca7512c520763e9881c94eb19ec53a899a9077242c41d4a7987ca26b218bc317010129de1d189ac91b724ac46d4a758cfa19dc1684819849e0db2168c3551342267451986b1147a206450982d107460ecc4d1829512fe1d8c1d04a7386720dea40cc3cb0d7216b440c82d294e30d141b64a6f8d9e1dea536c3c90b4e064a153c2a7074129ae27385089033064c41d890b103129a620c89a494cf17c429c4a65879216b43b94a63863a258a530c12302da297e3fb8a5d9246202a52dc0f5147d29661f2836e90730d1c076836e85a3191441c82d094af0c7412c829294ab1b543bd4a53937221d2527c567149d29462b3800b149f03bc0ac4a4d84ba0a4a519c9711466263a525c34306d929262b48998948f159c4c74a4583ee0202521c4d90c392906077800a947f13dc0634a3d8c421ac451dc2d30c8620e641c8a39923e237251bc569041a056a51ac67b133528ce080856702b128c62b08994906723fc41946478c8e1cea517c14510ab215449b87fe945b01e424887e11457248c4494a298712073409c4a278ef61df436389d0944b17443be4a238eba1dea510c5c30a39234e46a88d2943f13cc29d4a1d868e03d41b74a1b81ea002a474c91f11d1217e3e9885e9433057c1cd4935926e24d250bc36d06de03d44d94a158ec61cea509c347068a002a508c1c7018204da42cc91f10b124ee49d88bb923e22ea429c7d310a5283e2798536941b1c4c30c484b9096282e4958800941327bc4284a0781de13dc28e4a0584160202501c90d0e59280603c803f0fbe24843ea49ff820e0dca3f4c06505cd1f0603c87c10fd127f61e389fb848a0d724fcc22f050527de0fd820f010127264e4850693eb139c39649f386661dcc1af89f1937624b24f7c7cf116527b6199835e93d70b9c1718229057124a6495892893d309841b849e789ba18624f2c8d911cb24dc47249e390e6278649b885493bf08b431a49dd8326063c02b816302c2276e00180790f62248c3f047dd8326063c02e81630fba1ede00187b58f6e1ed24ecc63f13af213c4eac90b11bd274e198835e90f71f4c43d49d18b76273e2e68498939b04441be49cb881610541fa49c990ea271e49588ac938b16dc2e38498938701ec03e841e9383000c24887b5123622524dfc5c30ef126f61f2877a93771f1c42647bf80061f043df49b99256212a422c079061e1f7c4908844936f09641b649b5840a07d404049b3849e26c612f800a935f0db41b7825f01da002a4d6c36d06de03b407e89ab849e002a4d4c38b12e1) (q (ReplayFast.packedGroup 6 0x1d1c57648718ec22a7228ac02d0a29204643888108ffb21c43fe4491919a124203cc8cd00f1000e46680028f7323fc3dc474992361d22278c91b09e120c648d8830905b246c41647f992361fe23e7c9230f9d1ec649187b090fb248c44047db92461f6a3e8c9210fa1089643e8224837b21f40de40b790fa02da00fc87d003d20f643e883c9133247c44c47e7923e1f9a3e2c91f0f89222e48f888a908724ac42148279256209a3f7c92b0fdd1f8e49587e290cf24ac43347df91aa1f7a3e1c8d50f8522fe46a88be911f2354447481f9216207a3f9c90b0fe51f2648587c89153242c48448a7921623aa446c90b111920fe49b883e8feb24dc3fa47f1926e1fc23f5c9370fd51d6e492875a8e9324643a448a5923a1d22396c9130e59227e48a872c913b245c396489992221cb2421c90f0e591a3647a868c908323dc346483f91e21a32414c8f90d19209e479868c89e322942784825915213c2410c8a709e112b644e84ac903f227c256449191321242178c84305e11fd641f82f08fe721041784225905208923f8c82504491fbe4138224837b20840de47ed903e06f205bc7f5016d1fae3f780b68fcf1fcc05b47e38fe202da049c7eb01251f7e3f6809280f31f9c03c47d18fbe01e23e6c7e300f1007e3e8801e8f8b1f1400f47c98f92007a3e1c7cd003d1ef63e1801e80071ef400147b98f72000a583c43b160d2a0e3a18a8293bb0ecc4ee4aed8a8e2dd2562c5c115d910661c58418953b13d458649f98d8e2b1240dc33910350bde1a28a9c832f0bdc4fc417d832e05f25bcc4db01012dde2f8861696eb139c08d852a8fcb1f9403c4a7b800629ec3fb4b738bce28ae2488a2b118d1ec63d8800296e3010c149486f90fa21ba5b7c39b1092219649b886494fb028c53e4075863e01d25b6c62d04712dae394863e8f5b000c12587ad124220aa5b4c5f116cf13642ae8614940724dc5014315864e0c5404047b5855a08e2211c16b00061ed44064421884601fc2104b65808a056a5b1c0491666057425e802500e52d8657d835e96bf12ec25e82e296bb1be438b4b5b825e14f25acc4b109761c5a5abc23304621cea5aac04902a92d4e49b829510ca0e62411c0790fbe24844114b51825a17cc29e47e591fe1f925a7c6d10e2d17660c185d8969b01340544b4b8de61b0c38b4b49825214e25a3c29b07312d16273850696871a3c24c4b418b0a160c29b4b3f809e057218bc437039a0c5a59ec409080e020259dc329062d2ce620d8b37883a020259ac12f02b52cce02480a89663139c2964b2f80460a4a596c71f0e3a2c82595c24d05560b72594c33307620d8a2eec4ed0bba14a2593c9210f5a000a441c91b1105051e08d8146964b04442964b238d9a1de2590c35f1412141a58fc5d10a42148c279856e963b0ef44c44b1b81b22c5244dc89b09212c662a880e116292c5e1a183d506e52c560a58b1390960d7a588c333074a0d7a587c33315f12c362dd859094eb0e2417e8a7496170dc439c851e9613139c2a284410a122a0431e4b0788862c1432f865904de1b944e04b058c4e18a44e049e3871e0ce421789e315f12c0e391850696030cc455f4aff822e044c4ed4afd86620d824f6c3b113d927d622089f495f71cac28348af8ee622bc2834af982361d1c1be4af788c6197a404c27914510c4e19183130101200e48f88028fa71f4c40447e18fc201e257ac84b02952bce2318af18c421962577c9d706c52bb6398861d095e146a0e5c1cb03010bce17982b695d712cc258878095d309841b64ae789721942572c75d13492b8e11d8370912b22542484a0b8d522702456ca0b115927d6310863c921b188427387430a1227d4455893712192b86097853a95bf110432241c78aa207b40a240c18182071a56ec0e715b716845694ad98d6218fa56bc6410e4e1422569c54f15a52b562208a6a95a711042864ad182660e22567c0e10a112b361f9878095970914459863c95931b643c04ac788a6194244bc8c50f7712443dd8896845f0bdc11782b8838f071c0c0480791aa201a562c3dd055e0b92502c1f914092b0e09783888a2b145422d4abd8b762af2560c0e106c922de49b88b6957f0f1c1ae417d817616240be4a4b879a292a55ec4f50a412aee1f2877c957317c43c94ab78bd613e429b4aad8256020254fc31901012a3e07f851e91230cbc18d80808f5f1ebc4488490950f0ccc1d2835c95070df41bd811d04e209bc4ed4a7b92461ec253bc46f0cee11aa51bc1c902f5086e3c0877d0d821b345564215842a01ec10d46878d061a1c31e4a3389ce14aa047c47b011e11da4d6c0e10aa60d7c395850891bf09ac13f899d0c421cf432d48dd8eaa0e62459c9d706b922be4968893923e22ba18ec31d054d206e3a0837c806b10442098080802300d400889488f9f224c24847c78f9e206a20cc3a5085d0b4620b841901010ac61268238854f0934149427785560e820dfc401150506360df83a10117070c54f407586220202008c0750222023404580370106004c0088015001e00cc006818d135a262c088895506aa28cc5098a770316205c3e388af11ba0a9c0ad815901da070c4d9800b1426020413b82b1146a0a4c0bd867d0cee0c441688962856309dc1588a350472187c32042a78a8215a428685a11331063601b898b0066020c01b818d11be) (ReplayFast.packedGroup 6 0x13dc4d9873906e1334e22a803099a3147c28e84b508b92b8e32080c915c5333e34a873a90130d2c4044ccd89ee02e42904bdf97be14b2665c46308ed33263a988ae998f09fc1c44819868a2062081c103198b097c1ba4cc38b261df250dca1b0a393306310863e997f271c5f94cbd87da0dd2407c7e5101e28b40b58757073501ae07b806b035532ee06e803902950a7e44a829f0f9928862ab8a208cd319a42364b6b96d60d8a65cc5ad17e5251e07380d9128d2b461a68ad0996f098c128800a996b13cc2ab85c3182532ce199875316de2afa658c6c5179132be36686c1093132b63b6849899570be417e823897ab1d9c5ea4ae7897e2b9a654c3b30735290e2b18a42994f0fb44ff4ca58a12328e393863c994309ac14946258c46189264fc329167932760938a4e993704bc64cc55b143d325e0ae81c102b1325612087b699270b9c16e86c305713246360877a991f07fc21b4c8d802a113a645c6f703a21e4a644c7210ee5321e46385e8839f073c09b4c83888614221bfc745023615342318c830a5a1cac393837f190b305432f4c838e8a230445e885f114e0dfc394865e990317c429b853d09f6073409b4c7f86fe31f6395852c98f7033c06f87b098f3032c3db4c7781f6148a444c63d111211da63ac8a7116130162ed8c0498e72dac1ae4c0186823002638c85306b931be12d806905ce0b7434982b898db164c28d4c6b88c611f2578c73d0dce2bc2634c73f0dce2bca585c1011615319e21c863c98cb30ac297463b913a280c42988ab124e0d8c285863b0ee528be51788ea98c714ec29b81cf152b02e409b47d984b22a5202dc7d10fb2016a630c15d18bf02e409e4c5d89ce14a262dc4f30a35316621e863c98af1c9c32c4c558c5e1cea629c5bb0a3931463938642989f23643108c4d91ca1962589cb130289312e3b085bb0ef9312620d870095a728245694c47967a080c622c329086d310e3af877a9883139c2838529187f271c45c4c3d81c2245261dc63d18732a042824c37848a0d920e2c1c50bfd30d60ef8507115b22b40a24c33940621225cac52b172a0512618c3e515d130be1a28808985b07840a24c2b917e23b2602cc050f2530961b88b0b068e0d146124c2995ca2f32613c75f0e75309622b800a984722644964c21877a0eac4b54a5d8756297260fca0906bd30660f683911631004e06e8013029620044dc89c706c200745674bfb84920d82009c013002a3062440caf917f6220254fc32d153d307601c89da8e17110431085530e86118c5848a6b115622c4472888d0cb21c2c23b4c1b84b20d0c1ea836c935b26e44e389ac983305a41b044cf899e1c3a60bc1c1026d3056453885a9827146c608c51d181f00b422e4c0d8b82134c30e4c0b818604f25bcc6170c3a17d45bc4c098b6a17b430b4c0786820e225a7c4ed09de27022f2c52d0a5e13bc3db85e4961b04bc50f487d86960d3400545e5912a17943e644d790fa1f5a193c32709ae2d3a52ec3a3077a0f041e1896b12ba253c52e826504a62c32602c6e30cb1300e19283e1086d30061f1836e97ff18f439385048d0b0e6c058839907361a145fec16b1022226a5f3c3e117cd2fee45f885c97f32c344a54bf7826613ec5464a6b8a8e29aa5fac34106e12fce2a38b4497e305840ea818e97df224c51c86450c7a08ec3938375019214225f6c92d112614325f5c92d112614123f4c3230fd12fa6275850897cf10dc19187b297cb00ac0054be38c4618f25f0c339022e0df25efc7270cbd2f7637987650f25189644a86250f6d2f5e2f88bd694bb0db41ba8347068a2f0247dc3ab076225b235fc6bf092223ea44bca5d02d516c644b85b097b706dc1cd4bd9868e002a5ebc55d0c2d2f5627c873a975b2eb421b4bd383d21f325e8c62d0ca12f3e19e8a02979b1b243bc4bcb89a618625e4c6d309312f1e26c8618978b026421b4bc386662dea5e0c10300152efe5dc88c4977b0d041b74bbb8f9e2ee628384a30a1123163dd88c50b652ede36a877e976b13a42ba8506976703845884a7b89ce13ac53d812483e3208c0f84bb1927a229c32c4baf84ca0dd25cec3e917392eb62048890975704341b84ba98d46188c31f4ba789d216542834ba580a602a25d1c73f13292e861f8877c973f0b4c167805b05361ebc3ec4b9d886e10241894135826a14ea444c8db11112e6e47186409733275431f4b978d1e1c0209cc389039a02e409c4b95916e1ffa09ac1350bfa14da5c9c0c50e752e461a0836c927724ec2944b8f888219025c6c22d0e752e2e1f48a9a8fe30a6431487f08fd713ac08987ea97130fa44954b8792c22e163668498970713ac2834b818eae0e625bfc29907312df608180f100152dee070835e96eb1ac456f4805911a2012586c00b02db0d1c0b64b0789f21262576c689153b000c41b82a2926f0a6c4e0492b8efa1e043af8761124b1b6424c4923852e276a3efc05509961f7a490c74106f5247e398851c923b137430e491b87b61fa248cc6fb0c5e1a7a48bc4f50bda244248ac33111d60d7c489c9b910ad24463b68590921f18ac39d490b86a20d3c0054909866a0cdc3db48ff897612dc29048f9808602a247bc623140523d61a783a091e705740aa855b027923c639c852091d70cc41be48d586620dea415cb270f6e20ac44a86b7049523363a28b069103))) (q (q (ReplayFast.packedGroup 6 0x1d144ce4bb787e62eda5bcc9b516f136964f78d149ac31c7c6b04b9995ca28924c6ca091a29254e4c685cb12a5267e42786a11731265e4cf8743132d368e3508a3c9b431d743c94d158aa6345258dc71f1635367e3ae83f31449073e0e7853693b31a7411c498793b20d7247dc97f074a23ec4c34d9d8b7e1b1c24c4589835206cc2c48180963b2c744d3495192a20ebc4bf4d9b8f2a2682158cd110562002a0e3c0e10722071a6ccc79f133104d639e899d026a268c3ca8d8e9b2f0ffc4bf4d938f2e26626c0c02308b9309e3cc89a2826b1d044bd873d133a1c7438f813501c2364c33b898b0aa619c44cd8d15116a214c613898507fe25fc6cb8363048a258c1f48d809b2f0e8c1d68d959b02258a613c71d026a1cf44ce873f132a364c33b898b0aa619c44cd8d15116a214c070871f07222dec588897f0ec60e8c1dc83bb12c625542e5877f0d8e1b6424c85eb1b0504d63b7874112f61cf44ce827f0e7e26543c1813f06aa263c15a813508e2364c2ab85c30a36362c568800b069618c439d875f0ec212642298c2684ef0f7c13b4d9393321cf46c8c99d0f36363e33a89a09b1b0fac21b4d8b8a3600b428e4d898f3e2612607c51b0a3a2a5c6074d8793aa18f25fbc71d0aa62e0a09ac9a309fe0ad44bd8995133a262c2ac81350b862fdc28d4d858b72360e27c89109b0324ac2e385b709321d7c6164a5f816205ac52f81249637077c58d4c278dc232d401684b7152e2b14085819d0f012fde370802d17ee11a4228800b156e12641a58631184d35fe1d183a5077225fc4b18763176d31be2a9898a826b26744ca897b056a263c4c5846918de283c09a858d0b061cec28d851d1afb00b443e4d7b931e25542e889a28ff31fe40924c6f8c621cd42348559151a283c09a858318dd35e61d183bd07760e944d1895504ee25fa6bbc6350e7535d61e9877a9acf0fc46b34d7388c6348a6b8c5410a09358e12f8d629adf04dc29f4d6d819a03743df4d6b82362eca6b4c4630a51359e07c8bbc9acb13dc0054d6381fa0dd26b0c1e11635357e398853e9abb049c1c44d5b8b960f7c3c04d5984b22c5a6abc3d906dd193e290851d0c9e00bc244845c9aab09641ba4921867224826a9c55b141d30060838c00951718842318a8b13e935460ef89e2995b174c2df8498909b1d8c42648b384a2093436e484b87720cc41c584279a0a0914459434f86620e2c1ae42e5938e236c65241719096051201ac3db006a2cac1ed82ab006a0b941a7842702e20e8453e8cad097606ba563c7290e360dea47acb270fa91b5e070894885cb0f6c1558035049a0b92213c07516550b6e4cd89a10d5a268a13bc7631449095612a86d7158d01b61988af8806b0aac003827707b60d3c0368065093206fc168863311ea1dac0e48035084e32ac17f82db0d3d353e3bd84bb0ef9242e1a1836e84ef0f6c0bb876d121609da5c1c0e10a0d033e0678b829a9b172c572877c9a970be416e4cb3876a09146594d498de61c5a6a3c6750e0935162cf850c9a870ccc66c4d4185fe1c5a69fc6c10f0134f603c89009a7710dc19787b29a731ae46764d37878e1ae41228d3691eb1dac47a4d378ea62ca44f88772969313ec5a44d358fca1fec0924d3399e608e417c8424904717c42af861683df208c0f7485590aa0df2698c74111d534be36886c3093124460bb89109a572b9461ec5bb0ef130d606d8c3483d700ec0f54bb3871a30f2510c39117651fae06787ea8dc313cc51046db8db612543704d258e8634aa0f5c55503d533762a68cdc945f0e345174d098716349262bc74318ad31be39a8d08985f001c63747df801230ba0f2c1e50fbd1fc619e87f08fd70cec3f54d11863e34423f4c3e70fd1245e2da8916970f24945c3418d80f60632492c6c7124924663b28918995b1dac656489d95f2217c44e4c358b5a30d2696c62109ce118c2a284410cbe31d663a85089a57151423184e70c42110432088d911c222dc44789ef0a5a11ec2848111006603240ac4d2994062362402c0fd04be0dc2265c8d90c8107ae26581eb08fa20140a44c97992e04f2693c2af074134961d28914985b1b1c3bd454b8236152c6164d23899211da690c07b009204f40ad4d1f888a09243204b138a9a2c4a081c16d1032040c0054401895e138a15ac98f09e62652114c401074208a415a4b0d8a8215542a4854f12922654586898e9a3b118c62bc8b711ca315c2964d1b809a010c2368cf90015346636a82e696e30ca45b84105820a002a68bc24512c534560708d1388821422688c25b16e1121629f84850a71343e126800a9a1b1d7c362877a9a17214c46b4d098a36147401680b90015341e1f585d30f01341612286b11981311e1f58c469a0725c41c6897a9a03036c56d4cff8606203a404c009101120fe14d883e99fb22dc2944cfb8392109267cc4fb026614fa5c7c621171d2bde3108af699ef0de432f4cf5887a11144e04cf3839a0e22678c02d08b533be22084630c422222676c44117fd1fbe19c86210e8a09bc14c823f0cbe1fbc4734ceb8a5a33a645f889e99cf1b9414d868c99cb139c2d680db115d183e307860d0151338e45f88e0990b1d14642838099c31ac466fc24515de330266ec74508c6046c632865899b708fc4e04bff8ee624b44498a3917fd33661e3824506c5335e2dc859099ab) (ReplayFast.packedGroup 6 0x265413f812f071221f42d9879f0fd3157c4cc45b3808a2d940ac8a7d00560a4a2cbc3bb07720d863be8d4f0ef625646ce896685ab132422086b1111104d64cb873d0e7e2642061c355026a030c1c88d030b2e2692061c2d5026a26946ed82d506c204d44d2813f0e3a1c7c061898f1baa102c6e2898b0ce2266c68a88b510a62dec3f483a3134a10144bf8d4d075e255209bc7930eca1d9c3d984d50931030e16a8361026a269409f83550e3e37546d784f31346288c061840b0b66255406c835f0cea266c4d182db026d16ce2ab82070b8a2dda09bc5f10aae13cc29c871b0e32213c4dd89d5125a18f43b984390b26148c5bb80b903f604da061c0c30eca1d9c2d942d98642258a16acddf13460b644cd898512a21c7438f82d5131e2dec42889ef1a2a1e8c6d5ca9113150b566ef82d5130a0d8409a89a509fe36ac33e88c31345377e16c899b05aa26743a2897b130a0d8409a89a51bb217c44a8813f06aa1c7438c871f1b5e263c20a841b167203845bd897f0106212442889bb10ca1f1c4f7887707360e6468a898b0aba136c30d861503a626d42c985c70b6e10bc4aa850b09320ba45f88165088e1a0451642d985b2268c4c28dcb8f462fde33c89a085b30b544ce874512f60d8409a89a51bb217c44a8813f06aa1c7c6d78dc11b42263c20d8b7b10a227bc16c86c5147a164c5fb8b1b8cf6262a16cc701093216dc61442d596360b544a883610e3e263c5bd885113de0b644bd8747132a04d44d2813f0e3a34544c58dc58aba37126dfc7a313452c6e16a897b0e8e26541b08135134a0d5409f8daf16352cb653b866c85ab0b5458dc98513ef268c33a88c38f4626823a4c6fb093116ce6e489f685ab0d846e5876f06ee194c4a88601026a04fc1aa871d0e321c7c16a85251b5e19dc3a4898f082a2ce44c588c301c22dec4bf80830aa621244288b2d10ca27bc1cc839b177215ec14f81610b650b564c28dcb12a21c7c16a898f16f621444f786770e3a262c68a82d98ce2266a16ac99506c21d7413f83550b8626fc3be841b0cee262c235854d0ce236e46df86f70f22377c4aa89cb16360b5416c80330525377e1f989b50dba12cc30c4dbf9b721d742e1877d137e19b43c987350c6217b424c86d911fe272c082c0f3020936e637d862f0cd925464a8898514bf0ef44d1495186c204d41d18985077635344aa48fb86aa23ea48dc9510b2b0eec1d2894e86c3372c1b0899d0e8a25ec2ca8597881626122cac361133a1d144bd8dd90a4a372c2cb898f01c226642a887190e3e373c5bd8b2d109221442d0859510ca201c0e3841512fe0e6c0db8a5e86c3372c2cb898f01c226642a88dbf12360d8459685930b3e16846de89a28fd3288c4d143619b96165c4c780e11332246c6dc899b0e3a1c6c38f86771316345422088b51162214c4ea8361047609144b184050f6625fc1d789551bc21fa248dcdcb1332165c4c78db913361c7438f89851bbe372c4cc8597131e26146dc899b01c21c7438d871f07760ee41d2895512c625fc168831f0cee262c68a8441116a22c442989d506c208ec48d8de18d4218f26efcb7b10a227bc68a898b0f4e19cc4d04db981c215446df871d0e3e377c4c28db91346167c5118b209bbf19bc6eec7a71341244636286508b2f165c4888dcb1bb726743a28d9e939f273c51e4dd9932a1d0c4ce45979222372c4cc85970cea358646989a295b317dc24c4a23876210144bf48d38f4226822cbc71f0eba2aa44aa80d903c2102c4bd8677131615546b08039007619c44cd8a2306be2124428884f10ca201c46989d5028a045c0898d8f14461d7455489550e3613242cb86fb1b660fa44b1824515b1165e3ae871b0e321c7c3c984050bb625fc30383990b2616942cb8a3d053e1a843db82410c7d288e3ae8aa912aa0e8c1e28db31446375e36389629bab26543a38d9f881625ea5d2c765121d2c7e4eb86428947128c23b4911930a26643d2891095971d943b384989223261427f8dcb027e1c6c38f89a31baa26743a18995056a244454289a10cfa19e44cd8ba5019203644aa8d7b163e367c51e843912c61a845654ba59332268c6e58dd5133a1d0c4ca84ff130a0ad44888a8513421d144bd8b390cfa262c2aa846d065a07b409f871f06be2c544288033100e1f1c4698145022214fc2ed85f7195e28f42c98d7b0ba2181c0c9821509862e926eacdd31b1d24464d1875d07460eec1dc83a512aa35ec4b1897f0efe1b6436384990bee24426e9c9991ba31e9c4c24dcf874a373620a897e9b9704d44d24c0989f61cea4fbc55708a6316a061c5570be214e4205840f081a04dc4fb80c316ee30244878dc98b8212626e3c55d0c3537162348c809b83171c6e04dc389861c5a229c453093137063698a3c9b7f1c7438f875d0ed2268c4bf859f07622c826dccdb9165a164c2d08dbd8efa36ee1f589549b730e8c3be8a2314aa32c44b185bf078a25526dbc62d0e75358609a89a50eba36dc5128a231b6625543638d61078a258a6dbc3a307d635844aa4db58de612626d9c77d1a9e16ec24c4db18dee2ae26d7c75d0be213cc2ab85c30dc214e46c5877d0c2e02e40ce810a9b5b02e40854dab931e267423687431b53265415a85f10aae14da6d3c5b7093135fe1dd83b9074a35fc4aa896312fe174c2df86d509320abc20a891912f6)) (q (ReplayFast.packedGroup 6 0x2b42964c39849a01d41494c2189ce110463a8c68980f0ea41d2894c97b7011407b831104b62f1613e8292974736244cc4b618f6220bc13940f7808a03dc5b04b99809207f40aa4b6182aa07ce0f98dc4968b18842208c390c812a966198a868e331d8c38c4a8f9372271c5b045898776252a0d4c589039206a2546c27f180e049c1a089b306e129562d080e7168929161f98b9883af075c0f187cc946317f429f4973954a25ac1d3895a91f7308447d8972920303b407e800a8f3f26644c2879f13491a165ed8684914b09fc1a08631049e34ca411c81906de2f941b6471f8ebe315238ec0f50212002a29acba313490d4e23d808f00790aa61f48a5482d3130c23b40c388ae2a3a04fc2a9013e267439e87451b3e269204fc0c312920aa40b489a5013e04de10487b2813f027c4d180c312920d4c09b855f13321e846c741379b1e0d4c0b489a505521ecc29a89990be2186c09b84d50df612643338ab68a6b027c53f435382d226946ea82a882d3027c4d180c312921cfc4ca8d2f0abe364a04fc0c312920aa41aa8169081a0b54338899b1af225ec3a38995013e0d4c2a08a311316110420784050f6614d406480e7148a255409483eb178a162229ac2a90e3a1c7c28488b510a62cec21b83a307d2345c1b1435386aa0aa4061894902d2103416a86711af225ec3a3809f132a208c4cc899b0e3e103c59d8dcf086e03241d183e907d6258c4aa824506c6214433b89ef15ba262a04fc9950eba263c15a855b12021bec31787930e7610143d9809f025214d41a982311b71027e2ad875d081a0b540ad8b6502ae2a3404f80ef181e10dc0058777114935e6154840b02d3030c4a482a90e3a1c7c4d287410e7e25ec4ca812f07fe25fc6388b9d0ce2258c4cd83ad048a34bc2a0855b0ac2263c4c58441167a29140b483629a5f0aa406189490e8225ec39f8995025e2644638c2091679291606480e702aa255404f8d8c9323056c4a8c04916790e7601980c902a90b561048a448553030c4a482d512f61d1c4ca839d0abe26642b0898b0ab6263c3a2899d130a0e2c4a8871f1a5e268437b871b1af2266c3d289a30eba32bc51e877b0b260aa41d1899112c622d41228c709af334bc4d082d512f61d14337899c9a5f030c4a482d512f61d1c4ca839d0abe374a1cec2d512f61d1c4ca8745133a2614061894912a20e744cc88231346230c2f886f715721c6c39887690eca14e44e18499025a134c040861505ea2d62411c5f11b421bec37f8a05138a208a1cec985073a2ac248ccd2f12c51c6e3b385f70f250e764a8875d0e360b544bd8747132a1d144ce898507161c7c6e889a10dee1e4c2fb8caf147a164c337899b073a263c1548963048a0d7442889ef132219cc4c542a98eba322c37b82a9062a2d6424c439d8eba1dec51e84f313a218bc48c82a90e760be411a839d05652b66656895492031d7427989d1181e146c2348a9715b2283a154c75d0df61b1c48c89010f260aa40e8841e8e370b544bd8747132a1d144ce898512a20e8c1de83bb07720e946bc89a312aa258c4bf898f1afe266c6f086cf0e3626826f0cde10f011c6e38d86a10db21b1c24c85f709f214dc230846913161324220854f111137864808cac9b9f055c0ae812d009202026e2c1fd010124061578918914b08d448c471987ba1dea001c00312010b564a880c31292261438c812f082a25fc16a899d114a0e245b7834b1b89229606189490e3204bc6e78b39114a01244d1815b0416377e3d289989bb71cc43c785389b9f09e406189490e320b544ce812f082a25fc6e2c5410ab615842af898f1316266459c83a50186252438e871f010601246ce895503ce039c2d0850713de22d442888e1103a0d8c0c987a7002e268433c899b13ea091412084ab0fb936760fe815516ef03dc075800a914b030c4a48719025e2ce4024815b114a27de1058998914b030c4a48719167204bc024815b0146029416a82a108da2b8429e84f90f221e9c4d08467995e1c5a150c67d1bb90a762538019053e1edc14e82a114590b56097852506ee1e0c38d865304fe22941c48b6f110a21f459c85410ab615842af84670ce234444c7898b133219d44cd896305aa268238ccdd913ee36744cc80c3129237646e2827f132a1c6c6e78ddb024e2ce4041804904160a9c33a896313420c2c5bb85650ad2053c4c7898b08d619c46dc899b0d6211045848a3b01ce014c38c895496ef030c4a48dd91bb62ce40248675134209fc09382a712c6082c6e283550e3e05740648363109e275433b898b08d619c46dc899b16ee2dd44c74ddb9bb209fc4ca871b07122dbc59c834d0aca15a4024820b054e19c44c7898b0cea05544b1899b134203243588b089b8b09fc6e2838910fa2ce43388d111a2e266a6e2c27f024e2ce402482a712c619c4122899a9b3b376463bc7a71b1d2dde3ae8db313a2303c27a849913962a5c5bb4b6f871221ae2d9887c8e331c6438f8183195a06ac0d9815f07be25fc060857316de0d8c074839b0e3621a44358a391076190c2238b9e96df1c6438f8b6e854f344418f82a700152dde2e88c7694a71b543284a238ece114a02fc26300be00c24cbca53085d243e4878452808301040ae404b809607f40ae495192a226943a0897a93231c74220854f0a09254606189a51292261439e873f133a) (ReplayFast.packedGroup 6 0x188422082c510ae206c490827104de11244348a39113219044fa84e909d6091c35d8a0a88930b1443a84cb11ba0e6c0b1816115c610bc0f181d70892091c3db4ae38c420c2416087e513ea1fec46c8123140528ee3ce89a11b320d047088dab0cf226544cd854508c618842208789138e236c57189568f13239c45c86590f123172224c62111ba0e6c14b82990536058c0b281850fc21ec451684490d7628ea707c5b90931383635b863c9ab306dc0588d348d371a6c11b863494bb258c52e8d5890ab0e3c42a8b7a9bf31574236416d87e205b4411478786721d543c389209b3f039c1dd89d29947111c3578ca29aeb25246f1897099cf09fc397873315862cb200fc0d7003d23ee1e088fa95171d0c5454a558d4a339a2a1c54314a933de3a18cf68c77027c31d489d8e8e227200fc445003d34ce1a58d32954b027c5524c218a8a308247dc3c311f530ae3a18c2a98cb1d0c6324d1d8e863472673c75719cd28be04f8a2e922b027c48a478587b61e1260fc337183d017e021805e9ad71d1c6b54d5187523542684c09f1a1134b63a18d2c9767027c5d94131869a04c26b3c3f31bf10abe1ee82ae9a631d0c7064af78e862bda551c3d515450d461ed835097a70e2c6984b5584122d5212ac62d04a923ae04f88ea91ab027c46a4b518abe2d425e0c3e510312efe1f08d5489731d8c6ba4029897200a25cdc04905252dee0ef80db028923ee21583ab11f6367c707894e95ab1c8c5df4acd80d2002a564c54513a6282456a48ad8aa6077c06d88ad15a92a5e3488634951b0cc45bd49578a8a2b5246fc5c71591218e2e58acc90c3172c426483383b62f4a078c95701e22f023c3c39904eb088413a478582ea06b42dc85c906a30d443b584988997132c4c5872d8cfa1a3222fca9708bd1a363ce89a0899709cc1c88971071e25ec6138e0112c60d046cc842b0f3a268470986791886266c1d183f107b225544bf81df0d1a0dc411d89b30cea036c2208553133a188400f86410996238456889ef15aa2652346c13f0f0613fc346827f08411a3606d84410aa638044b1813f0f0613fc4ce8621003e132c210401f80ae091c01c801f1735132e220826b0996188434688ab116a22c4472881d13aa237c4fa86410dd61aec16681930316166c0b189c08d1b110413584cb0a1a14242d5859b0e5613ac16287bf11ce226c37588de8997188411f87f1099510861a0838919e602e44d988231a2e0fc4212810d05ea05be0108292826304c40b780c6858b1104310886711b60b141cc427384e625ec3cc89a3135225246f183d90f0610ac210435b995e12641abc5c70ef109ce3ce89a10cea1e744d0867d1316381c4ce8621085636643ce8799134609cc4b8894908e211041ab846d06b60d6432088d913aa22dc34689950abe387a346c4e71c1a1e1c39643938cfa262a1abc99d0c4210ac6cc879d0f32268c1398971129211c423683931c3e265423183570a8a2b543c28c4d11550e4e31089491b3215042af899508c62b544558281916e239470687890cb109ce1bb89a112921e0c1aa8c4307b225fc1c9886310c220cc1398281151909ce708899509ce0d044d789631ace25544d08e1306ee26746d5854517ee266c310844104e60dc411d8b450c8216ac2cd8a390f5e0a6c35486eb0d1909ce310854508c603244808ad51a5a0874455827311ca0bbc32c428192020dac14086311c31310e10d85c70b6e12646578c429947328c28542c593ea0b143204e23925a28e44fa4e21809205721abc54508820d5a70fc12f15c22dbc53c84fb001609f45028b6486af34941ad8357121938661a08e189c3b0994129800a9c3718c4402800a9c33345c6994e1784c2345a70ac5ab088e1412709c74b0eaa25fc1ec821b0ef616dc6574e118682157c0978c7514f224024d7c3ef05ee26ba707c2591979383627385451ad130ae2a28463166230ac3304e09867225fa5e0cbc112ad345e1a18d1697f32df44aa4a5d92c638244aa490b87460f041e1890b14ba0db40158c1b10322fe2705c4fb026614e2704c03516f9381e33c899a96bf205440042fb96be12f45ac82fb13d52efe5df8b029c0b33cc54f829299f70d041b889b3026613ec56880c705fa33ea701c9631c030d043ec4dff93660dca6c1c5bf1b0537f62758a02855f1b1c15782de9bf7111c2864df98ba61dfe36c877e9bef139c5014df58f621f5c01f4cbd81f232f260fc0d5183e2fa26f9ca61069d37c639b837099ef118c310884319d6239c67b4def868e03b41b849118c562442629c4f518a537b63df88249bd7335428e490b8746242c52e4c119822316a6f4c1291365379e236853c9bcb03a42258de5141214326f2c0e917f5378e40c8de192020dd46eac36f068e26ca6e9c0f902da37164d9837497d303545f44d9f92ca0eac4ae412389ce13ac0914baf81fa2eba693c12d0a790d461a881751a4e12624fcc06913f12a8e1298aa29b27095c133800a9b1b039c4e94029805211726abc3431aad361e45887211b0d359636a871893570d046b28d7f13553596027804502020dc412782611aca33424d5c10106e220144d54d7f81da049c0ac4a4f949e35e607f800a954b0ccc55249878e4a1c844c34d2f8c561a7a632caf70a92118c6324d1787b20db263ac12f02b2055c04e8a7498d3226443440ad89de)))) (q (q (q (ReplayFast.packedGroup 6 0x25c44c7879d13420e8c4c5807907ba258c70380e10aa60e44122844106ca214442789ef13aa2b5a008c0111b3109ce69a8125052e1fdc1cc833d0f6100460088acd184d00463ce89a10cf21e744d08079184e0fc4057813f0f0610ac00885c309e6155c65a851b092a134c25b8a9900fa0cb46a38716802301e44c58c2707b225fc1f7896307e225540ef899b04e61e744d08755074602bc09f842b131e154c22080db00220c0c18482c70b26143445588b510ca20744ee833d16fd004606d84410aa6077c3aa842f10e621d443b8865138e200c2848b7b02961cac01c839b058a0e640b08011053229ea163c99b131e11041ec897f0eaa0fc44aa83ef12c60e8c3c1830108ea1de43508caf0d8213e42f5859102be10844bd8339073621a4436889314721f1c284818b0e4e0b1c3214421868233ec39d842104fe09e431a44758f061d7c3b087750932134c38b8675084b0bfc3824273984e0f64057852500f21e0c215838f12f6282c4c782b519f6170c2ab836b054a09e44528e190e5e1e6433f40af88ea36646138acd184e01e44c58995133602bc4b8827312fe0abc4c7875507221e0c29a879d1342109419086cf07e626fc4aa875f0ec2036424c8b1109a6212438b88e50cea26743718af2884b262c4ca899b12e225fc19983a50722258c1228a87109221941cc829b05320a041228a87109e27543108cc1154a347c35d8b4e855f139c4c68a2084e7266c0578971132a309c3b18273131e170c3be8c270ec601e41c8898b0a9a0e8c1ee83df12c6255412281df01b20d94428884f100e27540a2811b12f60d243ce89a1137e1a8465784f5142a187c31f427380f20e444c58c270f3a139c4d08d1511ea22d44298ac1047609144b183210d9e0f7446f82af04e502be6cc8c27131601e44ca854d027e1e0c2158ae312fe1d5426585c30d1a310c50883a307e2258c4aa81df084a25ec1c783390236278c57c83030612216442e8869100e23741cd8149028a0a640b080af183910962e18341115a33541b8852104be117436684d3051233cc54f8d41084922b608480f50fbe002a3c4c341142d132e613899b131601e44ca854d0f0614d44c7879d0996268462183f112aa036c45689570222046c4e3897b0682331c4ce862108c61e22571cc2707b22b36621868c958b041c35e81ad02ea26ca54dc11b122928ee0ef80d9145d286e34983a08f8b1cc43af87610f8928461f78a9a93ff036457a83648f0b14fc50885908d7b0d0c4ff43db806a0f6c0d9878515991aae35e86ab1135282e3ce89a109961cf414049ff87ae27fa450c0290a4113463e888a109a1281631386588caf046c4f088b70cad218e06c89148e5b00a4291465798fa2be2152cd8b1435023e2ba84ed0a5101e63c1842b00f225243cf808f0e5a1e744d08c270cae19f415246578b86195a152c565089220d407f85c3047625c44cd8799048a1cc43af876112c6146c24c8321158a218c1528a04923f16d46e448638052117425b82e0906b03bc6bc472d88ea1cb403c8971106a25ec1988949011e1e0c215879f184e170c2b28a070f3a268422488f518861e6407d80ff069e1cc43b187750016212428d897f07ea093443280290642237414a82e08caf2f343b18656906b1cb423a8c27011e252403c878308561a343cf85c30aca281c2248c430f3203ec07f872f0ec6002c1fa8279049a34ca32bc5c30aca281c32b800b0892310c5e680fb07ea1d7c3b088348caf115c32b47998b86303c4df84f5195d195e07f85228ad31b9c32c4479805e002a047c08f08eb1e745fb408f8f3a268404782818cea2672139cda70f01023e4cd879d13421e644d1808f12f619f43c1807912e2252404f898f04e61e744d086530c4215a4215879f11ea262c2368441050237cc4ca824516a2258c54f86cf08ea21244e980e710c6255223ac98f0f3a2684367807912e2027c3c1842b0f3e23d413989e111ca24d446a8bd3022214f42ed86570cb21e2c391875508ea25fc0738d5b12a911d64e9847910a227bc23a85088caf14f42f586e30e2e134c30584990ebe1de223cc6cf013e274c428888f13de11e432b878b0e461d54285897f0b260f743c044798cb211e43718dc28ad310ac3cf88f5131e15a42af898b0502265247ac3a507720eec4bf896312aa1b3c6ad4281888237cc564824501ce258c4aa86cf10c5023e3ce89a1133619f404789490ca601e44c789710f0610ac3cf898b08da110470f89951a4a151423182810492090444388ab06a62fa447a408f9292188403c898f12e21e0c215879f0a8215a42af898b132a11042318281110e22ac46c847b011e2fa468f8641007a090447a428188c6188404f8280906b095424c47c588a6146a020c0ff0081112662985c3195e247c4df407986aa01e43c1842b1292263c080879f0aca1e644d185c31bd5078e027804519a101e63c180790e7a1d044b889490a6a26744bd812f03af0d04663407992e211244ce879d1b1d004619c88dd07360a5c14c829b02c605840b28011085e078c0eb8185145a20c43db86bb0f0e091c169883b10b5004619c88dd05320a5c439887713c2206c3c3882f106a1ec403c80e500ae091c22580110f8911263cc89a31b321e744d08c4307de258c1ec897f07e225541d18e131292132c51d897b067219e433e899b1316) (ReplayFast.packedGroup 6 0x28844248c1d10a227bc0708807137621dc432833312c626644ca81ed1832071c5d384e7085e023408a8119177233fa0ccc5d30f3205c4426897f144221444dd8877100e28f40088ae50efa0bd40088ae5134226646578b3903da071c38d84f90bee10bc08886f70e26164429f846d032a06644a745d392aa0bd43cc80e1002205c46a685cb10c20fcc51e85d312fe2884199884910a226ec43289ef10ee18040088ae50ede258c185842f03a6076c0f48979132a139c2a38bf3177225dc1cc839b05360a5c2bd8a2c92f3172c300876f0be22ce46d086170c321a3c2a084d5093225dc50c8c268ba705c417a85d3134125de3ab875915a9174e2e58a3d0d82174c24c8b390bda08144f342f58f3205c417a8955150a0d5421585cb10c228f44848cfa8eef091456f459d8b3a37ea17ac79901c20d540b8842b12aa25e460e89a10ba6264c2c985bf141a0f7c3bb89771642139467d842b09321bcc5ee85f91386107c17a871709c2120c245897f0a7625ec0888d08941b00445728a9893270d540088ae5085633ec0b9c84d147a174c36084990e3613e42fb85910df205cc20f49798b96218451e8909141a25e46b58992941b172c51e88610ba61b04506849903ea17b420f86f91b4124262f889090386368417f841e92ef0cc41998976941b172c51e85d30d8212642f68a0d1b4124262f88bd71386368430c871312112a9627087168f0b13e42fb87848f331e644b849098966138a3ccc79912a921fe3a386569023070c20f479982e219be1f88102889b2a946ee899882e3268c0b88dde83731d4c3cc4171921206e446181710ce605c463d84e712e2262c5b3866f10a236944cd4171918605c42388971013e03844ce8bcb09ce151c5b3884910a221944f78bf314d62ee42cc8771082a25fc199879907361884313889b0f5e204443f844d0002004c0ed816a979725544ca88c7040a2ce2463c4d90be2371a0b8c97101c231ec2a388c703b604640b88b66918f25c404f80e118f6151c2738601002226744c58463118e2d9e5108dcc921306e45b348c79092214445b89ef1a622cc45358bb9176a17a408a8443160a232446389090f9e1d3c5014b679bbe230c5e58955085625c44bd8cb51766265408885f10aba14e45b387310b92335c6194d3392e22a344bd4bcb99f6255433a8bca99f7265465ac9711ad625ea5e5c46d085617c465a81d31796335c4b8897b176604446af8c3299af17c43b48d851b6a2ae265ac46d027e32042a08c4392e225ec4c5899d013e0384546833110922c544f0889d807600e434642c5837617a2111c7470ea6151c273811b06720df4440889d10ae219c4e3839904460e6a0dccc7d03720b144d14bbb852202a2211c6430896108a162c7a5133231ec29288c3068204fc3ef8bf906e2255420d89b509fe107459c8a9f09ba19f4148856d0152069c30e41b9934600444aa897b07ae0fb44bf89630ea60ce43d282c509ce151c4408af910ae219c4e3839907360a6c14c857f03722eea162c97f0ea61e944cc897b0f46268419c8955085626542f88c330e621d9c3b2878d093217246218b670d96262c4cd8675133a11b43a282c50a7e215c4e649b7868226da63dc7a313421e944cc8955132a17c420d8c1b96721a2e4da89e7136216e424c87651835088e2bf81b90d16088c5ddc5e9118e31ec5dd4bc7978e15b430b4c7d82062552621cbcb09a630fe53e8716986717c455c86f305fe107c4da81c917961264613c4f919ad30762a8899898371e4c3798499179717245e54c0d9bbe268a5e9c80316f52e8e1998b2092cf0efc60d896696bf13944e44b5183be036c0c7436187460e9c1d48360969b036c3e9814b01b6077c3e9881d16f6063c0c980851ab12d0e00889a495eb171c36c8a3c95e70e8c4aa8999077e365203cc07913312a6654c821a8ba71b342e98a3c95c7353c5a1877a959b07b406d8b7b16be285a560c00904661cec2c584fc954b0fc45598a998ef616fc6574a7b89d2141a50dc5f71b05285e2d0818e942b1d743b489809423003c5004a0b92ae30fc69849e38932126c5164315862a1c5a4d8c9b50b92279a4c6c25f17e9253e1808b4c91eb0e3c4bd48df87ae2552456c76913492296312864090db0cf414c88dc8f3b1b243bd476b8ed6286a3ccc333186627b23bac24306c91b8641c88190dc203e46e246e1929e26c468b468d86f60df4138826f15fd14d6394864289970fc43c444218616380a163c5410aba215408d899480231e744d0867d0021084606c89d2833b146c2288498815f1cd431882a4802336646138011159901e662189a08023366405782c7184e170c2ab80110f8a132a008cc27058e02bc37080c909e6170c2ab851b002225c4210897f06661d541d180790722027c09f842b196a1e7425789a106be185460688490bb617cc0ce8211126a1e2c1fa86e3064d10866cc8421184e1d8c16385c309972f343464421984e1d8c16380af0f3a26846cc85570f310b1e1d18079002225c41c8898b184e10ac4c78ba30f3a154c07089a1058e25fc3aa833314422124428884f137621944f789d510ee0e6c1cc842112c60fcc4aa81df02c22c54217803b08eb0ba4422442192fe18044b8898f13161dbc15d829b07ea060c70380e10aa609142208d150a1a1c9c27486430d762312163cc270022)) (q (ReplayFast.packedGroup 6 0x2fc45a881931442058c0b2897107de258c02c8057145a2704183c29704da1fca174c42b08420fd4170825b1a1d0b1e08181c7011a36fc06d81df05d22654273841512fe0b1c2c98ba312e2108411b42c7838e106c1748dd9132a2674008808d1b7e2b94383877d147a1a8418382c7172e1e4a163c6a11672020c273801115ca180408180db03be060c2ed85ed172a32c424c811913361a0436386910e16258c163830b0b3616ac2178a2d0f9e21e437488a31152133a183c1c71672020c20d82e9132a139c6ec899d0022040c0468dbf15ca1c1c06d81df092a370457a87011336258c3c9870b0616176c2178b9510ea21dc08a89c711b6200c5358cc10296112c11f8df485d3004408181c7011a36fc572870706ee036c0ef81830a4a17c43c9841b082a2ce4380897f0106125c347869515c61de42c982e912e20fbc16342e981b6077c5108a8f10a221d440087c7085e2dec5a883071ab10b1e4b189cb06160d042178b5f0e75075e0eb89ca819f13e42c8817b069a33e43358bd4811b00444d0808d15ca088c0818183038e004457280cf132a036c0ef8caf06b62ce43bc86f309ba164c38b8301046f10bc65f8874844716dc2f68a3d0e221e4a067c4150be22f7420e835b0b6e0cf2046c10303be268c2d680db1342033c4ca8bf3116a21ec21783010a8e139c0e3808d0dee105459c897f09ba1d4c38b86a1115d023608181df134616b406d89a1019e26545f988b5103a064c2a387d30296003c43d842f011a2d442738c35022a22ac0e38dd9133a10544bf875302ca22bc16484ab0fba2c145e740cf8446174c33a81c70be22f743b384990ed225fc2928103134616b41bb80db03be060c2158b390f1a020c19383fb046e10bc43a80cf138e2bea11bc103038e1e3420d85f117ba1d9c24c87690e961cc42d683010d962d642418b691315088e2e981c71672105420d8db10be22f744d181030446126427c82370e5630d408882c70a7d08de4d1897f0ea6020c29285ad06ee077c067842f046e1a843b98927126621945a682e9073108de18089a3030613fc215813f0d960fec1fc8485068208dc09982d700c22eaa067c7530b5a036c0ef8875019e20544948799832612ac3b946cb8b5a036c0ef879900a612140c9811117a6205a19ec4f91b6217c45b4859108da33e40bd4223838e10544bf8b390106149408189a30b5a0ddc06d81df0936088c395833d0a0e22d443d87d3103a2d34217814b03260c0c00787dc8447126c4d181c7082a25fc3a98b390106106c6d885f117ba149408185ad06ee036c0ef81830856088c25d84bd019e10bc180879907f60fe411b84e509f61b2c283423786821cec24281331c3a0b8411b82b8890b14fc242846c8f330c044bf879913d625c44b18d371c0d033e3a985ad01b621cc43a887710ca2054401839917e22dec4e38507019e13a43fc829e8f330d0433e846d19f2208a111c9a3082a25fc3a98b3909ba36c420d85f117ba14942d6837701b6060c2158b6913ce262c2368a7d012e33e424184c1044610e41fd83f90a1a1b2e70e88ab16a60b82241c6a10d9633b44cd422381b6077c26089eb0872258c28688b510f62d34181842e838f040c1118dbf038e0d5e0088ae501b625ec67d89950a8e046c3a3885516f60ce4400897f138e0f646618bf2838f004408182231b7e2b942f88da105fe077c215897b06ae25fc3c28811083e164c2e385b7036a126457186fb133a1d144bd85f11b7e04fc0e385410aa6320430d84831315071e4ce833901b6077c0e38b2112e20fbc4b1830b085e21cc43a887713c220544e3880306f6064c286814b04e2021400c889d14010d5e0088ae506ae2b8c1ee83d912c634cc18589968f0b242451e47258be2368417f8bdd1b620bd43928811083e231c0e6846d160e14fa392c2f50be22f7424c83578b6e13e42c8839f0ef90bd63668356858f37e429c42238c02040c008813f12f626841118ae500f20b1c67d899507b2151c08d874712fe0ce442a42c78be236c45ee835b0b6e2da42368784802725ec3a283d905a225c469980830662004c42489e10d19088e4d189a112f61804081801105ea25fc11185d3132a26842f8897b12fe0ce439287310cea26740e38745186a044429f8539058e11b2392c99512f625fc19c85ad1342036c0ef842b157236c437c899d038e107c3a28507038622ac45a88c713c21f4c4c5889d02950bd64d0897b02060bd42e9c55307250bd617a899509ce046c61a42f58ed216b44d080db03be2ae46d882d10dc626740418745038e30d42838117115622d44f088e510f62074217819305ea21141388ac70cb50bd62d680db0a0e22ac4f087450106069c457872500ae1a320e3c99d0e8a17c4272872b02e221542368111058e14e20d3c6b91c0d05c6272872b0a7e044442a410382e223d41c88103134605b64b88955068205b2081cddf02e223d41c884ff027e25c44aa8103118625541a0841b136a0bd43ef81c717f2069c1b88b3909ba0cb45dd42f58be2306a0e3cbc70bea020448e867d0ad905c64aa85d3150a05c20ccc41d0bf505c60b8801115ca1e6407082f50ba630740cc8593151e21d440088d10b2626844cc8a99195a2ce40f6819f034e2f740a5842f0bb600cc1808607098602a20ccc5d30f3200440b88ae50efa21341f9897f0332) (ReplayFast.packedGroup 6 0x40e00783bd12e1031600789a307860f041d58a5d12fd003e008800f134902362c685fe80bb26d44d88e0f13cd006606d8cb8801f040c06d818309fe04fc007839111ea25c41a0841b003215042a98547183a262c4ca85f1167219dc70584db009a26744d9861b0c2a19f41b880a3012e164c4d0810d05261054006867b005a09ac1c3897f133612346ed862108c21e4c37187010d322e5c32e868105c223bc4738963103a271c46d86b116a2328c660816302ca336a00cc05d133231dc081800f00ba266447a839112e200440468ae51bba38044ce83410836036c27f813f00321a8436486c1195e266c3108415056e049406289950cfa05c2062cb390cfa0312092c5f70b16202454b873a803338044ce89990836060c27f813f0ef61de41ec841d16722a7c00c879317ba1b8c15b86791336188433e898b018a34044ca8dd91156118c62640c5868215c42368e0b0a7a14dc4d983870e6a381411c8d1a811b303402ec00f11ea0e444b883410206036c008813f00ba023413f8cc71186268c5728125138a28f4350814b132a04e45148371018a098439d899b0c3e19dc0b8cb091315052e1a0827f024a271451e8e011672331c2f88da10ce21b7433184d50e7614c430a41258df618bc38f8db90f2614cc596408d801e017447a839112e20d0420d801109fe04fc46189a315ca02345cb87930be217b44048cb1152e1cec27e80bf018a0dc41448388811b003c47a8391020625c41a0805d1186268c0088ae51672020c20a897f1c02258c4d08421133a036c3bc85930b8e16dc24c8681011a036c0ef88b5116220745a8819317e2058c0b2805700b228b44e086e9060d02362db85c70932164c5f98507132a13942f8873b0d2a368202ec675001e23d4008899d00ba2b9459c822309ba0cb46578d4906b5017600788f50206036c0ef89a30b5a01743508415167225fc04187530ee622bc4938933125a1cac27484eb10ca2074449839903262fc414e850c80bb040c00789a30b5a23d406d81df085a107420a8b39153e25fc04184dd0ea61c5c33e86790dc6262c4cd8621088214345ff88b5116227bc0d386b70d4e20744ea8b5103262fc4320816302ca28b400b882b043e09b417840198f22160c5ac85d4801f02344cc87a7134219d4081808d1332168406d81df0032265411b8019132a02344ce89a1020630344cc85a101b6003c35086c913362fcc458867d13aa27d44c5400f9342267400c899500ba139c0078011020602346068ae5133216842158183027e085460e80db0ef604945ee8793082a2ce4371897f1746075c4b884990682161439d87df0cf218d2092c58303310176081808d181a26642d08c1d01b6077c0088a3d18521a84367899b12c62fcc1818309116a22c43e9881d13aa2dec0a5819313ea04645084019801e0ddc081808d1332168460e80db03be149459c808302e210bc439887510ee219440a89c71006285c0c98b030a1a2dec0db80b1094e006409287f70fb601741398dcc82e300440818183011a3034572800f1342004c0b887930e22003c0088103011a3034572841512fe1e4c3718bdd0306004c59c8083133a26642d0842b027e085460e80db03be1dec0eb84990ae613e42428111070a2dec5668bd51002201c0b0861f102a271c5478193160614344b884a707de05e20ebc3010106168406d81df093612c425e80a90066052c4008807102a271c5478a1703262fc4581850d12e205940b1801907de2c140bcc96306060b2415f8841145905c61808103011a26840c184ff0bee17543c88b5880271df451e8c290d8232bc27c85f70b220e7c51b8009069a18d45ea400f811a26646ee8103011a30341ab801115ca060c27f842b019e003c37b8c8b0e36175454f8b58801f040c0468c0d06ae075c5ee800f093213e40088ae50f261be42158013083e07342424013811a30340eb801115ca1e4c3888103011a30340088ae5183a077c3bd83d90cfa310a007c99d03ae25ec3a2842b0206060c0468c0d00222b941ab80cf1332168460e80db03be353c25884bd002610bc439887510ee278440a89b91006064c699814b001e02141ec8178802700446068ae50f261be42158183027e085460e84ff0602004c20f81cd0cfa15c46f3401392f626743a281df00260b441ec81710152121c62141d78856040c0c1808d181a00445728357019e13fc2fb85f9195e17542588791038f2a7c38b417992fe0ce434640cf8efa28f4657871b09f217dc37c8591073e28dc0bc841e811b00440e3808d1b7e2b9416380cf0a82154c2a3898b132a2ce423484db0be22adc30a87930b8e1d22067c2c70022040c0e3808d1b7e2b9406d81df0306033c4ca84e703ae164c20a897f174625c421089c9085d075e081818303be036c0e3808d1b7e004457282c7019e26543be841512fe0abc217887510ee26e44018a2116f625c408883ef03ad0abe4bf842112e219c44cd82af0cee262a067c5f10f261bec4e285f10f261bec59c8415083a0b94067849885cb28f435085f11b822bd426a899b12c61854185855d085e262c43a844105c90b1e0088103038e02346df8ae50e0e036c0ef8183133a0b1c2a085530a8e262c4ca841b082a2ce426d85f11c1625fc04187930c36185437187010d1e1a6453e80970b261a043bd82e9085e21d443c88151372))) (q (q (ReplayFast.packedGroup 6 0x263c190806903be0964383811b057619d44ce837f08c609c4137887f0ffe05140a480c901ae032c01d8b170f6e25fc423830f1aa1017602e88c280d3096415d895514ba0fb465380691425016e2fd8792802701e402d801302e6003c4c78199036226646ee81b58eba272c0c541b18eba170c4e5877c8333003c4c7875d027e0d043ef871d19aa0dc4130825f0332268454285c3137e0a9429088ff034d06661a0875d0fbe1c741b8825f04c2335439d81b1036a16ec0cc41b5947a19d454b419993a206645ee41b18b860bd42248521034f158c22e41739346016c4b1800f131e01e4215817312e2230c4aa80d9077e19d44ce81a70cf2266c122821506c905ce3c48103882a0fea009c05b00f2033c007898f027e004c4d08103029736bc542410380b601e4007898f019e004c4d08a8508361d742f889bf02962e5c6d040138eba062c4e5875d09e61e0c1a0873b0cea004c4e886330e3a0dc44d9828915a1033e4d187a31346003c4d0805d9bbe14944c7805d02e619d423640798206016c4b1895500f22a1418583bf001e263c4bd875d03ae170c3be80cf07b2218c4b840cf801e263c2e1897b085625fc3c28d51132901e64aa897b134201e4067897101b20cc404f81df077e19e433a867d133626744c582770c421554424801f162a278401d868c819f26844aa80cf00f1062e6488db2819f18044aa800f131e25ec215813f0cea19f44ce898b019e15bc4ca811b08c607ac1bf826f04e21554300800f131e21fc3ff854b0192035c0658c530f6e32bc3e68a3d036a27442fd8bdc819f1d7406785cd0b76274465786f317ba1dec2fc83d913862a7c55240799342003c4c7897b0eba1dbc3c1842b133201e40eb89bf0b861c94657899509ea17b42c8815f03160e7c4bf418b8e8e077c1df8d5106720df442b881510ce0e5c14c82bf0f52062c4a280d718f1063608889148207016c007896312f625544d183bf053a266c3d1810312e209dc3d28849133227840eb88ea8207268c14e899b12c6016c3d28955020625ea0b9c5f116d22f7448f4103801e26640eb89a103be09b433a867d12fe26744c5846d00ba15341bf826f04e2118c310801f0e8a0d0c007899903ae1e0c4d0898f0d720efc0ef86570ffe236449381450292330431e80c9019600ec11d843906e61ec447e87e10206176c3b482d109ba0e7c48b8bdd0f26247c24c871113ce025c260410388c61d142978cdd11821bbc0de874f030e1dca02ecda9131d016e081800f131e258c0b985d11b46003c4c784cb12e206344cd805b133209142e8813f00ba25fc543884f13aa1e9c4d081b10eba1de465784f50cfa15bc60741b18eba17443bc8caf0e361bdc660899c80bb003c4c785d107be2aca02dc2450772003c4c785d10eba060c3c189bf082a1a844bf8a87109e26ec41d89d5115221dc02e89a10616330416982cf05360a5c21781db03d21f0448186f100b6262c2b1841b16f1016e322870f093a111402d405d967232bc360807d0bda01720c6c00f131e174454989a1150a1744549875d137e32c436285ed0ce231246d041738206258c4d1817312e210544bf83330446230a0b9c00f131e0d04083841b06e233544d982610262003c4c781730b8a377a0b9c0810a3a14843d288c313322a7c345856300520a44307410383621d743b78183001e10ac09f898f12c635ec15e817307460ee41d3897112fe041c1a182731bfe0634081821882e70af44cc897b058e25c40b982770592266a13bc245069d05ce4b882bd1332003c4c781830ede35ec4bd875d085621244f087a7134209dc0b9897f161e2652164c183001e1dbc6bd8a931bb90b1e00781830ede35ec55a42bd801e263c0c1876f1af625ec3ae842b144a09dc5d08785074625fc4b8899500da215c4f089b910ce21cc19c875d001e263c4df81d71a120d3c06e80cd047a09143db899b179a32c44d084f50bda1644185815f085e0e5c14b883283632ac40d842af8d7208de1228cc0836306c44b189991346230c11b897f12f6003c4c785c503a6290c4c581d707820a744cd86b90ea60ce433a899d0e8a18841be885710ce236c494884307320e6c31e8773016a15dc14d829919e90a766e589a2846f003c4c785c503a625ec4d18273046e25c2139c3d7158906c64b181b112f6268c461800f1332075c4bf826d8ea60ce41e086750cf226744cd87450c421ae41be885713c2219c46d8873073218fc15e842e8363003c4bd89a312c6263c0d88971118608de19882238cea19e44ce899b0d7209144fe821593ae33020ebc98f0222046c4ca82b50aae299a0d8c9990b8a0f5c08386bd13660b44081c175020500d61248c94801f004401a800f085606c44ba8b1d07462b942cb41b1802200d400781b113060eac4d38ae506c106c601a8011036225644b3800e836319bc01a80110686003c48589a682f338044ae41719c02252a092c1250b12256a092c3bf07722532034c0691a9630ba081c1b1012e06b2062c925170e1b044b04035818a040c00783a512fe0ee44b183bb12aa03840088ae5074635346b38999183a00d40f68a1b132a2a8408d8a2e806b00d424c83510016096c4fc4103818a0044572800f0746040c4aa8af3077e258c5378ddc820725c4062801115ca003c1d18d4d089903164d180c50205010e021825b0061) (ReplayFast.packedGroup 6 0x81e10389988ac7158c4cc47ad87a61c120cec7310ebe1d840ce47a9878a27ea3cfc01100251afe21686be8ddf0f844db43578882142c393835683ef0f3c0fb400380061bba3c2c04916711dae1a68d5c8ca724a44e383cb0b5a194a3a4c345049e0dc2136c33904d91c961048e208e3f0114650471981420572385c1371a751c1619583088e032d5459e46ff8c4234a466046fb81ce16b459046f78c5a002a378c5ad1a711b2e2a587928d93118432c419d93a20672363c86d060d144e287851318e225440ae46bd8b7a0d2c39d433d867a11b464d469b8ec230f2345c3c5186d19fe1d783628cef0de4330467597d203a4312410b8056042a1f6c10107d919ce23187431662338c4fa42e58eaa1bb41724671916e23945ef41f786460c240fb83128cdf0ca4599466d89e61cea183c3b3060d157e570812f0abe28c2335c0d90a770f244e941cf839e14ea333c3e5086d194e5818772884b194c21246658ca61a6a113c2271339198e3298b96890b194c24240af815e267232ecce71339195e3298a968c97386c4ce4635998e2672318c71f133918be3298dd8826b194c09a460f9b7226722fccb2d133909ee13d899c8ba71bfc4ce45cf8df626722dec631133909fe13f899c8b2f199c4ce45918ce226722c6c6771339162e339899c832f194c0cb45898ca61c02141c653050515fe336899c8a971bdc4ce45338cca2672298c65313bd145e317899c88df194c23744cf8ca61c12265c6530cfd11b6329846c8983361c28244a7878a109a244c59914f5121e1d78d8c890703745fd40bb8176072a23fc245032911d61e98309065206fa0c6c18d0a7911a60088ae488af0f242d68a8e8843013c638842088a3145c28c815c889b0fa4616444984ba294a216c035112910862b08b34864710dc19181be88070ccc1d8835c865f10dc19781be87db13cc2ad851c87b70f640cd43d78e0e230a1cbc34714b50dce0b187ea845300dc3e44195832a2dd20bec3431aae345c201817d0ed608a21b7c10906e90d8664f843686b709e45cd8b3886af1ab431e435183c227fa19ec04f0ab604bc53c8a4f02b1072e2c781ca863322ac4f0806c861f027c1998755140504a627d81290a75099e22b82671be219420c5c21b03161d7c4e84309886e08240df42e585ca1e2c393893a860f1d541cd88dd02c2058c4914303841210da17ac8db1086347c178402399a2147c002802285e313bc2768b4f19ea3832174caf713ca3302172cbb10f150b2612283c5043e0d8c21e844510922d3c67e414d829a02e460b42c79a06046c4314227844e2cb215fcd05057b275c0ed429d8e6a18cc0ce401380262692143c73909ca2c941c4427385f21a7a136c7531405095e06c854a844717840b0852f11761fb210fca6106c508662ed8c5c842b308c3b940238046016a105c2b7047107b6279873b068a0a920f5c5df0a5d07a60b187b683bf1b9450241db866609141d6835c83af0d044f441b1802625220d3cae50ef5067e24984970db9066e3b1877c8333124c24b86de832b2a044ab413384f230e2083c31905fa0a4a02dcc9702b100a6083805b0052335429040298682041c1b8805b0052095c325847909ee04ca014c10706820dc402d802908a233543274029820e0d041b8802f06de0f5c02d802908ba124c2578195033104ce2908ba514461cea02dc05b020e335202dc5cf0b7a0d04083819b034e12640cf837100b6145c09941a7868212643b2873b0c662634005419b8b9e16f41a08ba5093104ce083851f03ae066c2e785bd0b8a0d040ed802f0362002c24c8a3f0eca04cc39d81a70d2a1e4a0edcacb1719016e1a0810709ee148402d8133147e066c5de405b8b9e16f424c84f706821d9439d86950b8a107402d41d7820e2ef20d8c1310015067e3b28c54832b041c1a08bbd08360dc40ca819f03e626d466a825f049e1474290800b147e04cc244856e834f17ec2c684971aed06661a081ab01820e2459c8285050e02a20b9c20b05aa1e7a0a5c039087e11fa067cd3d0ddd01e610f87ac80d30974488405d8bee21c2009c01300d20174700897100f22684007898f150a1d7451383dd0f0629142e18af5137e1b54363849909ea17b44388a37000a02ec28e81a7157901e6007898f0eba289c1ee897f0f0629144aa80d903be1b3c1908a3d137e164c4e8899916962f7426185db0cfa262c2aa86071a162c4202ec9a31186268c009806900ba25c403c81df01b21c1c1de82bb1672020c20a897f0ea60ccc4f688491376219443b8399073610bc0b0847480f3004c034800f131e25546ef85c506422ce410284dd13ce2d2c3c885ed064e126202ec00f131e04fc1a0825906e2042407a800b00ba1f7a034c00f131e004c3c1897b00d21d74522895500f2268451383a307de25c406c8a9b132a003c4c7875d144e0fbc09f814a80f3003c4c7875d08561b3c1908a3d0e3226fc2e689d1169619f44e184e080d3268c461897b019e268c0348971002619f403c40d79092278457c407986620ef4190899502361d1c007898f1316153433c899b00da245442b885d0192037406689b910ce201c45f835d047609043db880d00f200cc0a481d303b607b44cc8a3b12aa17141ed897f0ea60e6c0b585810afe14aa03cc2930cea2674135837e80d3033c33e899512f6262c2a68013001e)) (q (ReplayFast.packedGroup 6 0xe6c2848bb90c52189c00e88fc8e03013c524815a8a27102c289865d8cfa278a289c5250c6231c4289856b1321144e28984308c630e1c218cc7106c210c438c451398e209e441a8513008a0e1c0aa45138e02002a27ec40b13c511e616a8725155a055a1a5c5830bf5089e41a898e83570eb467040c184fe327c38c89510182222c4d940c1967a082403e828104fe0d2c56183890816049c060824d0b7a089c38184970d1e1a5c0d5847905020ffc1b083fd01f605744f1856488f318c42898778835713f435e40c184fe0d2c561840b0712049c59e820900fa164411d8c9f05020ffc2c68479001600ac013825b11f2057432e8703092a125c26f80c10aca184c0d589a113cf266c4b8898b132a263c4b1895501ce065232ec20902ba1644140827f0b1a19742fc851713ce1b7426f86130ef227e64d089f3934a27ae3ca89a293cf1cd425884d50a4215aa1a5c34b069a2cf4104838517ca05524f2c565131d278e3e589a08e33254414944018a461c6420049df8a2e1a3c33685f88a6f155c279853689431294250847693af27dc0fc8080850f164413c8463050d272e3f489bf8f26205c4df861693930aec1fa49c58f2626fe59c82d105fe20424dbc9f709b6186a4dac4db0c3926c62b184d90c39267624984d30c3207442ff47c58ec61f124ccc5650b86281a4cbca49167d264e277811d0a55260e1a183cd15d125e60d68025035d254e00d895292ef013c2b3815c8f5f1ebc3ea4347868e30220e7c739068e073a152c005001203d415285210ac611724b3c3e51211258638b82810dc6118c6278cc092bb0f944adca1d10320dbe4d9836f0015254e35d86a919b5253e31e80e501a618924a6c34506e1222e0768701824e1c02098c12701d62e640988080873b118c493892d116e222c4498b3118d60d94088839c9297170c3bc49458de62f742fa8314840b081404049418bda1b2a49dc5b71247171c24c45f383f617cc30d491f81060c6248ec6170962186a48bc5c70ef112be2578bac921713343874909967a083c1b0490390ca1fda47ec16302ca270247dc40f16751ece10787b28a6f17c429b48c785ce0b7c04b808a9177157430a489d83f6083c040488581562f32441c4dd0c351e761f280ab0f3921ee4eb82ae904f137459e47db8ea627ca191c3cf0646083c0df47c58fb61df23a5c58f0bf91b5e0b180cb031d1a9644288ca896b0254149444987ca0dd20f6c883112902be05781ec81af0ccc06b835e86cb139c2a28506815702ac3e242638dae263a114c4d30c3902ae25a8aaf0d4a0fa41f583a309360d94224823b15ca1d843af87630e96098c128800b015619ec4bf898f12c625c44aa898b0666039c1b18849109e21941cd839910da05840b282970536278c4e08055088608a2352c87b15ca202433c866f8f36268225ac261089112be1078b3c889319bc04f876312fe0d9457287610e961cc439786790f8a263c6588aaf1342194433d859109362b9c21c84af096a1b9c683878112aa0e8c1f480e712c611244bd882712821e2c3cd85db0d49209e199885310de0d8c654839910da090c0b28163126d1a964c786190c2a08342b68949090a04445d94449931e039c1d186e71316027c3a584491292154c3cd86a512721e2c2ed84330c311a9619989b9138e0d8c5f48acf048608f439384e913820a6c35288268f8b2b94346c011130919be57280110e6625c4618898488a70f945c844498cde2cf21b2cb1b0ebe1d84229872f06ca2f2432843658b221d7c3b084530e5e11241318251051209841b289d111750d963af89d104761d7c3b084530e62148406487c50a822b943b1873312e200444bf89851292002c4b18333113a02e41d983891a0625ec1b2884913c201b4346899506a2155a45dc75f0ec2114c3988a410a4122764aa83eb0ebe1d8422989d10e5e2274451ccb10ca12276326878090f71d84658487989b61232430c5f10fd214da42ac4db041e186a426c341049e09e46798b3d16760134149484789e63042420c4d30b821852419c4dd0f65205e30b80a50c2920562f88bdc9013171c3c04803833a20062e1877c8ff32924106861c8fef0ecc363468d8e8a227218cc7450d190b1e1c6831884470d5416341d983b2088a172c74305c91bee1e486fa8373027c0dc47f38716367a39fc7431ad1095e1c6825683d71cfc0f547778d621dda2b4c73d0ad119be104866e80db0e340364277877209da3f6c38d15191fae3b788fa833b158c0ce417380fa05ca3edc5c312a5180639e89a48ad718042b545718c0215c2109c6010425085e30082168baf18042eb45d58c0217522b7c6010add138630084e089bf180426f45fd8c0217f22fdc6010bf5186e30d89988c3318644cc46178c2e266230ac6151331187630e8998841f083c4cc41f583ea26620fcc1f9133107ee0fd89988bd717ac4cc45b98b7226622dbc5b7133116d62da8998841b08344cc45578aae26622aec55d1331183630689988c27184c4cc44d589aa266226ec4dd13311846308899889b7136c4cc44d989b22662305c60b133117ce2f989988beb17d44cc45ef8bde26622f6c5ed133117c62f8899889a7134c4cc45c18b8226622e4c5c91331171e2e389988b8b17144cc420184022662102c2051331172e2e589988c1318244cc45658aca26622e1c5c31331) (ReplayFast.packedGroup 6 0x214c437881d0256064c50b816307320b0c03c433d8b42079c3d3860713421e942618a9f082505c64ca81530ac215040bc817301e204bc53c873909ca13ec561800b04d609f413f880501ee004415a898b12e226944aa809f082a039c0f385a112fe141c45588b511622394429881d13aa04ac0c98a170f4e05940b189a10cf2266c310844113ea091432d868709561afa0a9c995025e29e40b881530252002a0a9c99502e204bc53c800b072a0eac63a81531afe2b0c13f833d14ea07f404180c904d6074c0bc817301e200442368971131e26944aa84150b4225fc33d899b0c420ccc04f846d08c2197c47788e710a620744e388db06c6091412082490cfa1f7465189a082e326541d58ac304fe0e540978a7503fa020c63a80c904d6074c0bc817301e2003407e841116b61214230846d0cfa19ec00882b512e226944aa89a102e2266a208c39514fa26541d5812f14ea02940e1817902e6104457084f90bfa1e443d387a51342104e23389a288230e544ca83ab18ea03f40068ac304fe0cf40978a7503fa020c064826b03a605e40b980f108c211b433e867b0022266c4b8898f134a25544d081718c42027c20a85a10cbe25fc47788e7066606ac0b843ab932a04bc1c1886a872b2654097815b16ca013c024887d158609f413f8395010105e64ca812f0fd205e443e8ac304fa09fc0e48a7501021c041cac1d108da2d6a0e4c04913ee056a0bcc9950fd204bc5b285b313ee0e0c53a417190a620744e388db06c6328c0b84173803a26120b8c2410fb904c663a87e9025e13ec09880c719f207242c7874b082a05fa078c3a31bc603c4097801d12da05c44be84150822104c4c48081009205cc0ad8d890fd105c6078812f14f200741ca83ad1236144c4af40f1874604bc53c8179072a0ea41d583a701e2301c289897281e303c46e9817081e325940788d5482f311e42508011134a10540bc87eb130112860978a79094225ac4b985950a2710845ed800a8943105425083bb002225d2250c12f082610440408049082a05cc0aa84a100222562250c12f14f22dda23cc3a3025e29e415d83bf078211e44b981250822104c5bb8b99010111e63708011130210544d3443185260cb459c4421869a2b0c27d827d02610d8607e898c86230c445e24337865a27dc26e824c85af1374265424d804e23e20d5c333035507ae106899681d72d8c30e40c1887a1aec44440bf9156150a00ec0bf131607ac0ff801d01f625da00ec1eb003a03ac4d98971196e266c0608621017e262c2108995131e139c16b8b77049a19f44b189a11a0a236420583ff134a0c3c4bf42d783d607fc05f898b132e0946205865c83d7007407589b312e232dc4cd80c10c4202fc4c58421132a08ec4aa83ff12fe07ac4c784e701ce04ac424830f059107ae00e80eb136625c41998cb7133602fc4c580c109fe07ac0648227049a19f44b181ab134107ae05f898b0ace25dc23c820d0cfa106c4f140eb817e262c2108995009e007411d888b193a049c4b8898f080e0b543808155019203ac4aa8543116a214c6cb812b866619fa05fc01d04760304238846d02560cf409783ff080e254453c897f05aa056c0aa85410fd20324015898f12022ddc005897112aa102c59e80bf19f2102404f8333075e16844d280830abe176c1b187550ae621244288865126a27bc1cd878b0a1a058437586ed087628b2095c471003a08ec060837705ae0444093812b0a82265431789b308c625c465b899b0c4204d44c7856504a2002c10e824d12c6132c20589a50bbe07ac63288b9117a236c44688a70c7e0abc68f84a10cb21aa44d186ed169e311c3d68b6112aa25fc19b80d102c61f8a128c2510593102c4d24251803a096c4b1800d0256030411d82d7022215043178995024e32dc4cd8135131e15944d9897108c61e6c0f589a1118222e443788db055e268c62387ad12aa25fc59e833301061fda09ac4631662338c5c7412b92a231c459e812b02ba102c0608135003a00ac06482d7024e0444238846d04760ddc4ca8b0d1366002c4d2846312e2087412682510bbe07ac4b1899b141622e445e862118ca263c46d88a701f618fc68f865912aa1a0c37682c9066e2d82095c15d05ae04ac59d8127070e0d8425784dd054e18740d28b6286c3007401582d7024e11c4060800b04a2132a16bc40705aa25440ad899506c215944c784e7003a101c16a895102aa102c4d28541019208ec0608b3d07fe020c4bf82d7134230844cd826104ba09444b889631b3a0ccc1d6895506c62124428886513de320c3fb42d7967a0ca400e840705aa25440aa802b095e209c59982d703421c621b0c40705aa25440aa84710ad629e441a401d803a26543188c7112a2056c1b0840b13c61fa21b0c01d18e218c44a8815502b610c413c83610816030433e83ff0cf203241d189a5044e262c480897f132a266c4b887e90c421104199821f048a258c3cb83e913450076638863112a20554064843104d603042898701003a1c0c4d0898b0cf234b44cd471980e612f44ce470392a231c4318815b0a26279200ec95118e218c40ad85130aca263c4a88c7106c2030420584310c6205540ad85410a261c041ff8b3d0e86032413c826b0746139c4d2898b120236744bf86e708c625c44aa87550cc20ccc47788e710a621bc4e3884306c6))))) (q (q (q (ReplayFast.packedGroup 6 0x149459c804914ee2c3420a82930b2218b45b6862f08c60bcc5d28693050e194445e8439111a348a020c98f003a261400889a51672012413c800b044e049c0358158805b00744c28011134a00b459c40318e0e132a016c017000200b44c5804512c6017c13f85910526266c051809900c6124c02084ff08b20d840188971019211fa020c01d130a263c020806b8f4e1592031c04500be09fc1498099003a261400889a5002e1494016846b0c1e001c24c8063131e089c6694063800a01ec00e89850022269402f827f082a060400b8525000200b4235860f0932258c2c8899b008a0a4c05184ff00c20d844b8824513ce1724035405f80c227dc02f898f0aca010202fc01d130a018c1a0897113ee01f4000802d1316011400389630022269400b807900be05740648b77014a255203cc341002e00b44c58545069225fc00e898512e21ccc39b84630a4a18bc022870712c600444d280f702aa25541fa80c91afa02fc0d58c411336176c32886630f25017e2a289f708c614943178045027e04440a78b31117222f445f89c711b6223445381df00bd018e4fb8001005a262c00b84630a4a18bc0228963003a261400889a5027e01e40ae81550a821594088898f166222e445e88bf138e236c44688a703be20144b8805f89ce118c292862f001a34144cd806312aa017c21c850517d211dc1a984c70fae1f3c3d88579066a18a444f406389ce039c1b285090b5a10e44d180311222026c0318121093101e600b84630a4a18bc041800d000e00744c28011134a032407e8b77044e25540928545014a053c20a838912fe0fd413580bf09ce141c62088ab10ca2394338865f0cc206ec31480790dd207a43e640bf8b2616b455989a2814b151427389f708c6149431781c902222cc445c89c71a260d944cd85930b5a268c30b8a3d0bda32c2016c045003a261400889a5002e14942c6846f00c2292459c89f710f200b40ae404384022552000c0bf008603bc005804504b60c4400089d70cfa2684030c01d1ba10006022801d130a01844cd83610cf2377400040619316096c022801d130a00444d280a5082a0182052c043062207cc4aa8017131e139c2a28441014a0a4c135827f15ee34b447380e7138e25c42828e010b5a268a052c043003a2614190807515122682030c637008a010c05f801d130a00444d28835131a000403083211bb901864c6804504b60c440f9829304fe132c59b80a500c200c4649845507f21b3c5a58d2b093103be02180bf003a261400889a5000a0d34093841508362ce420e81f3063e27dc04b80ef026620d427b8a3f02fe124c24b8767057205a422e8abd156105a612e864705c104ce00b8525003a261400889a50ed609fc0218b3913ee262c093831f0092263c2b58159019205e44cd86791bb903be00e89850022269459c8043054227da021c0bf003a261400889a5002e14940218127082a2ce44bf8049063e36740aa815b12aa032407680ef044e0ea44b880010ad6150c0f385a1116a20740c9805309162cca05fc01d130a00444d287850265010e00581690016011400e89850022269459c82a704d609fc02189011319010e4c5801708c61494317801d130a00444d28b3908d601144b88001161a010c4c7856b02b605740888b770ce202fc4aa4043802e118c292862f008a010441a81550222010c338888682d300744c28011134a2ce42c68045003a261433d867d1bba05ca099c00904f20a9c59c41218bda16dc30c4001800227dc0fc80810622096c13e81330ed6002a000c00100222ce44d2400192e2068c000827f0ed60a9a000ca49131615944c7807b0266005c00081731336002c093876b02aa09ac0648d2c800329244c5801708c600444d28565131e150403d8133063e020c15d809f027e0ddc31b867904ba2684149826b02d204440aa84151b3a03244bf8955058631041b281bb115622d447288530cbe198409586290dd21f943e687fb105a0484000824a8587164c2d689a308d229420b4c31f04ba0a4c13586791342005c23184e70a8201ec0998b31185619c446088bd0dca221c45588a70cbe1ca4314804302aa10546ce80c912fe255428483651772110c2cd8b0511fa02da021c54100f604cc18f8127029e002c0308043015210e40b441a380f604cc18f808312e2027c00b813f0392057408881270192068c33c825d0b220a4c135867b106a263c0058b77131626842738c2b001a01844aa84630a8a1b9405486710986221c455847d06ca2ee401e859b0f5d068e0e4812700f604cc0d1827f1a22002a0d1c1c9024e01ec099800b02e70c7c0b941799a4a34b411d8ca082e701840b880a881d727dc02480a902ba03ac0d1861c82e3136c16b415397722ed4098c7cf190d03c60b28161145901e639487210735005e4ca81530ac2005c236828102e637740bc401782e226540a9855b0ac215040bc817301e204bc29f85db03a20b0c1a68ad1084209f409880c901da00444c5898f134a25544b884150f2217dc0f385a112fe0cf446b88d110a620744e3812b0326005c03c42c3932a04bc53c800b132a04bc0b8853f008a00340e885db132a054c2ad85610a8205e40b980f1025e29e4008898b131e269420a8b390f2217dc4bf8d9d12aa079c19e88d1138e235c1b08079931e16844b880e715ba2c0c07383330b42) (q (ReplayFast.packedGroup 6 0x1cec298849702fe0e1c1cb406b800225244c2801312e200444d283410836003c4c787890052017c020841519e60204026829304b209844d9836b07f62b4427b875d0e7614c424a84970d2a193c2e185fb0f25017e000894900be262c64f89850022003c00989a5131e25c41a0806b00521e24679841500ea0fec04c828f06e102663ae8341082a33cc01480f502721c740bd855909e6017439d863313a20a7202fcc9f00bd01e62f7861880bf00044a48985001e004c4c78971068201ac679805f153e2682035c279050a018e38e8bf480bf00044a48985001e263c00989710f120d0400889a5005233cc20a807507f61d7402f81d702721c742798db680bf0104383847109950106000894904fe006c3838041130a00440078013134a263c4b88029068218d43c48cf3082a2ce402f807514fa029c1fd875d0b221e9c2e1894b0c32277c36e85f1096e018a02fc949130a003c4c78789002226941a08b3904fe1054014805f13460fec12c829317ea027405081390f4217c42ab861a80bf25244c2800f131e00444d287071c021d742c887a70b86252c02f8557015d01062c68041131500be0178b2e80bf09fc02f868f0d2217e202fc6db13a21b7425b805f0712018e6668a2880bf21f4478802b02dd0106000801b00820ffc13f85911336017c035806306822fd4203810901ea04e400584f30b7a08e435e869d056d018e02089630b22266c4a48971048a018a035c23b000216444cd805f003601044b189490816018c3c483e513e5018e1ff897f081626943aa899b0d6225c419983ad13e6018c424884f10ca2754436839b17521914623843d088a23f44aa406392e20eb419983630f3603646dd890880bf00044a4898f003601044b183ff12fe09fc02f840b134a018c06d816d13e5018e4b8834100c623844f789570f2a26544d18ad107ca208a031cb750476114c4f5406190a2213c4f789d51949017e4c78333048a0eb41318aef0eed012e3ca89a48083102c4f98707005b0fa44f1890880370a044d0401380220e440094001805a2684140802d13420e4c000802d0036268402f80170a4a11bc33c899b0c5e258c00e898512fe0e9c00889a508e22c34231804104d609f413c8af711ce23b446d88bf0bba012c4b8841d153e02040308049131e15ac0bc8a8b171e02b44a94061868200744c28011134a107441a8029131a1e2466a8bf500160fec0938a3f0eba05fc39d84970a61012e57b88ed117e239c46d88ef10a6118c3108245066608dc68f83630d761aa4056889b0f7e0a64112404188e20004016801b1342017c00b8525003a261400889a500820d0443e8045086200ac1c28b6f02aa2ce42b581fd07ea062c5584041803a261400889a50ed6005c292846f000200b400d8b0d1342017c33c899b0c5e258c4bf83a716720e2404180490222381411d89b3026a25c44c780410d421ae44d18a3d0ba206d2020c33308c60ba411b88d910ca22dc62b852d0a5e0bbc39185e1168e033a018cabd0331006e4d080170a4a19e44cd862f003a261400889a50cfa262c00d803116720e24024832d09ba044470280eb047615042b28135131d00c600e89850022269443e804508620cdc59c401b84d6266c00b85250c5e258c00e8985002226942318af711ce23b44e388db117e2ce419684dd01d615042b2898f09ce2a2c2208957171e34c435d86a90a0a02b400d823f0aea2702016c01d130a00444d28415000200744c2802d0e0e00444d28b39009200c400481271b3a01044cd826100f101060048127000a18dc134890100960552018c01d130a00444d28b39009200044b1897f074e00b411d830b002e14944d98cb712e2266c04f86b10062002c013802b008205540ae81110a8201844cb85651316263c4f384e715be11040c181a911b2238c47083f7116e20f44f7876f14660b3c16985050aea0a6c25488c4808300744c28011134a012c59c403192c632dc4cd801d130a25c400889a5167201244bf801714f2044401881ab019201040ae804b8f4e27da020c09f074e0c2c020898b148e139c02540418a821ac433987a713c900c6116801d130a00444d28279002e149459c8cb70bf21e342e787910b1a26141eb89a30f4e27dc11d87070062172c30c877909aa22ca018c3f51b66279a016c001003a261400889a5002e1494016887d0836017c018827f0b1a1dac2358063001500c600e898500be00444d28b3900921c1c018899b0082002c03581271b3a01e61fa88c313461e9c3ae877d0ef616dc65840418062266c02f804109fe21f400e89850022269413c835b16da19ec17984950d26116c5e84031802e1494237862f12c600744c2805f12fe0e9c02084e709fe00444d2887d1672012418586370062012c4b8806b14f20d6c0538371029e12343d189a30eba117a035cdef0015017e00e8985002210544d2404b8d62091468288e3107a0b4c47089ef11b2188404183330356280c06480e901ce1d645cf8955088e12a46b8804a808300744c28011134a21f459c80490836258c00b8525131e0104149876b082a29dc051800b12fe018c02f8a4712ee28d44d580c9035625c202fc01d130a00444d2841b082a005c2928b39009229dc031829301461c1c4c584cb0c5a2db402f82f30aca12545d2869302ba145432840638b7a183c105405f802e) (ReplayFast.packedGroup 6 0x237427684ef048200d40b0829f091e0bd2051c3e70b8a258c30e86b9048a155c17489948097263c0c589a3134a1e5c257402d8002010402f80290032012c4d1802d0066012c4d189a1131e25c44a4896313c624242e183eb07a60e0c4aa897f01b206ac4cd80ab0ef232c427a86468097012c4d040778aae287a019c03300ee268420589f280ef102c4d28033134625244b8879701c212bc1ff86790cfa25fc4cd898b066618842a9844100ee02bc2d68099817e258a03bc333014900ce4b88949006601dc4b1840b134a0ffc4bf8c4712aa0ebc59e80830cfa028c4c5407787d21b3c5ce8289118d00ce6cb840b13422694373897106662524070809f04d6033c4cd80ab0066262c2a98383167a020c3e5890907d60fa44aa896301ea08ec121823d060e21a444988e90cb6198430f872708c61cec284899509f210e4451403392e203840678a34803300a402f80410002252400c89710066263c131840b07fe25fc04c80cd019e266c58d805f0052000402080190066263c4b88263167a252404c840b07fe25fc06680cf133603bc4b1808300ee03d2077c25d096a03ba07ac971066626941d689e306c62424424885107d621944aa87f7012b015c22180390f8501de020805f005200644b88033131e00041318949013203344d0855308160ffc4bf80cf13362694373875506662cf4041809f06ee08ec149809d012a02840778963048608f44f1890907d625543fb886910ce224c49c878b0bb6186403b85930e4e2e0a03bc8e91132196c27384e909d61edc5b088c900ee179a077c3e91a31033e4d08971035600b44b140cd87fe25fc19986790cfa266c623898b0c4211044aa80af075e258c10f8b9d07d21b3c11d88c6813325c41ff897f0666102c4d180cf1316154c04c80cd0b260292067c40b0cfa27e2066c98b1336132c3108441015e258c5c589a3014a167c2d684af017f0f9c4aa40af875a02b6122821e814b0ec43a9898b1336132c3108d3708821c1c31d8bff043e13a4275808d8d4e1adc35f4033803200a402f80410002252401989a312e22cf420583ff010626944bf808d09fa19f4623818b131625541d183e912c6028e70380d9066618841228363003e240c424408d87fe25fc199840b134a1d5459e84091212083c2e183a307d60fa44aa896301b2023414980a3134206ac4cd80ab0c9a252a051c4dd0c3a02a412685570e3102362e189a5013e0284026861d0c32262c2a085570bb62654046894b0d4201444d0888519be266a028c4630dce1e2c49f893d117e229c0578528806700644b8802900be0104000894900a2258c2048b3d0816101c1ff8083134a25fc0518075041e24241f38955014a186406c861d0bb615042ab8563132a17fc4c5849708c600cc267811502320b943e68099015902be3938568815b266c2658621006a1c5c4cf8b28814b028452681708147102c4d2896301461e5c2058b3d081217042da820f0932344443e89a50f2a268426e86c30c360c542ff86990d2a2b4415840a392c62cf4688887d08162694204850f00ea17042da861309321e544d086c3062a1a5c667409b9b1636b428e40338f2e03641d88333013e118c29788c1117a214c3e9888d06c608ec149803305ca11f423d8143012212740ea879509a10146028899b081602664d2879517ed01464b883c709fe027c4a486210d7201441ff897f06661d4c04c88d911c628e44328a0310a624b46a18773019a15dc4128b7f1ad9026611b897080a3014420580758f2e2692028c40b12e2091429286b90c6e0aec3b7809f134a1e544d084af08122cf41ff84330cfa13741fe898b0b8a18644b081990bfd0066014805f0082102c4d28601003208ec12c82611366093c4b1899b15a22654028898f0f121c741d183cd07ca25fc4d187550d721e544d080750ee624b451c8cc080eb266c3c483e5134630044aa84f70b26169c28e8521054a158c41384b712c2262a035c5470d723392028c001129200a400c89b315a226542a38261133608ec020840b0c0226941a08389022204d44c5867d04a226843ca896713450066014834100be0104000829300a20dc4031898f08a6268c20589a512922df45fc8021021a2b442048995080e151c2738019010222ac026809d014222dc4c5856d0e7e1e5c2ed861a80a300a402f80410002001c004829308a6268c2058341129221341ff87df00a225fc20380a10dde258c1da8a7107c6255403a8b6d056e0dc403584f3021901d64b185251316268c4d2874d0682266c265805d131e0ad403584250e2e1b7c25d84b70a361e5c2ab406b8c66276439d405d8aa61bc2014c05f008200044a489850022003c00989a5131e25c41a080290f12106c03a841519e601ac040809917ea03d409c871d02f613cc02e83fb01362e94316825517aa126204dc293012a132c04d873b17aa1ed424c878d064d026e332863305c21b44388871b09310176279875d00ba1cec3168633099627446578a3c813301d40358985002226940008949002625c420a800f131e1e2401483410082096413089b306d6097c12783fb15a213dc668875d0ade1cec32b894a80eb00044a48985002625c41a0800f131e00444d282790e3a0dc420e8259000225244c2800f131e004c4b8878900222694014804104c226cc1b5810309ee00a41a0875d1aae))) (q (q (ReplayFast.packedGroup 6 0x50c051898f10020e7c43840a38eba270c4c7880103d213d405189c88863071c49d875d138a18620e3c6f30eba1e4c36086f3147a1b042fa860b038d10b604f874112d1109630c84b3063d0fa63a98869125a0e641cd8773052e05940b083e8873b1d0c1ce4421819203e456d8954883b11041b1821f10a21c9c4f78d128837039c3454415892220da05cc04901723482209ca63033210da07dc0fb12a909462db825088170ee42054411878a3632205c3c501e703cc4aa44098b8a255205dc0bb0c31101e06c895487ff15246b9414f829e25521fec20712a907a629b855703d211b2047c08f0b62127c25143fb8eae23da1fcc2ff13ad0fde1e4895487eb0ba412d877b0e660cea1f9c5570b6a211a1f7c0e10b5a0f242868a090fd907160e2851a87d31f0435543e78cea0c3a0e2cd8b08ba124c2698841038a18721f0c6b90882038412283dd1a2a1cac3938b1f19b10f7612286b9116a22c442989d50a6a336206bc0e1071a035a197c1bf041e0cba035c3cb00d50f5e0ed897e87ab0f3438243cf8d6e111c2d48c890c850eae08f837c875311042a78394874f0dc407c82f683971e0c69589ce8007118c1988621013e1e0c1dc824504ee37cc424844513c223940e5837d0cb209bc138811d00050e5607380ca855b18cc156869e8723171c51e40d389d6034c28340df8896037c56b43899252236c31086ad18ce0ce43a983b710861dcc2728c6c866f1ecc19b42bb8ebe0d8213fc27f12c505de0bb896280630aec018419f8576067a07bc2bb01ed03ae15d80ea829f053c4b142fb85f6258a18ac31512c50e1e3bf8962830306044b143238646258a1c2c8c712c50e0e5d7896282fb0aec0be4361889a258a1adc92512c501a60348962869b35944b14349997a258a1a0c9af12c50cfe5378962867b2efc4b1433b8fb2258a19bcbe712c50c4e1898962866b2e2c4b1432d9712258a193c92b12c50c965958962863b0c744b1432194ae258a032c06512c501ce15d8072855b0ab44b1431f85761b72155c2ab12c50c461f9896280e30aec03842b385760aca15bc2bb056d0b86170896285c70b8c4b143078db2258a134c2bb04d10b7e16f896285cf0b9c4b142f785760fea179c2bb07f90bc6361896285df1b444b142e98d9e258a172c6d512c50b761ee896285af0f544b1425384a6258a132c26512c5096612c896285870f9c4b142bd87c2258a15cc4e30c350ac655189628553247c0df42a784c2309214ec7e90c2d0a3e5f6877285130bfc2c4416d8e6e192a065c7530b5a143445a889310a624b40b6812a816f0cfc0b180cb09de02dc460852c850f03641c68914850b186c30b84b109c505b60b6863914c905b6449892d11560904124809f0ea60ccc5328a030d4e1adc0b6427f81560aa213ec24104922a720fbc2dd12c5056e0fb8962824713a409187fd113502e60ad80b902b909e61068c0312c5097e4eb822881831314060425d99d214a212dc3ef12c5095619c8a0284a317ac30b424f8e4e140427584e9085a087a126c2bd0eed02b631084410159092e17b8962846717c44e5422d88fa323423b422589b21fe210ac74d0d721dca0bbc3cf040e16e40bb81af00ca06fa105cd9306e908162de800a83fb09744b141f38c4e29520f6c33911b907a62e18c5b0be2283c240861483af0f4c40141cb8e8a27844728ac70cbd07263a18463116e23946028d308377130c30c41b5864a258a0d4c5cd1645068e1e7896283031b0c4a24137826e06020ccc3e912c5060647d8436829307b42274091807611f4048814882f322dc2768a030afa1cfa0b9c7b7023e1f320b8c557141d05be35486bb0f9d05b627584e9138105a61d98755195221b447e415989d2166c282414f8156172c5db414383ea081209cc9d70c3904d642988db16d503ce079898e82670d54093cd03129103ce07983eb130904962aa894881e726140798aab0316278a08cc01912f50436122864481e726140c1820710021f14398875f0ec212642e8878115d623fc25f861901e6072c0d741039baa112207bc72f0a2e1dec6a786dc81eb1c9c17840ef89e6155c28e40cf90621f32066c4010c3902fe19d8dfc816702ac3be40af881a227430c40a58aae316a051c3410e76170c4a580a30e3a195c324852081470d040048233145101de3a388b711ca19c42ee865f023a2c1203ac5bb0ec213d460740638b86303a02fc0b3023613c202ec05700aa0ce4363404180820e6c2bd85810429010643488651132249c2bb8772805b1bac14d882910de237200cc019051200a400c80750096269401682790002252422989a300be25fc02084af1b35010622989a30082018c4c783e312aa0f844b189a508a6268c3a68795134219e433e899b00ba262a03ac02d003200a403a89a30512114a03ac04b00e9017e1ff80288097102c014404187460edc5fc8374805b00a4205802c806704ac4bf402d8002010402f8029003200b44a480330cf226944b8826b1336012c03b89a307d60fa41e9895512c625fc06c82450eaa04ac42487f107260364122812b109e275442488650666188411b801f015e1aa425288fd195101de4d2898f04fa19f44c5846d0f2e0e8c135889d070e2cf41ff808309ba25fc051895501b2029403b8994814b0ccc3a68621013e2bdc47788e710a621bc4218b290736) (ReplayFast.packedGroup 6 0xe4c140807900061264269899501361a344d28985013e00cc4d1846300520bbc06f88ef10a6028c03f86f90629037e23186210cb21b8c16c87168147275c177862109a6027c16c87170dc6196447688bf0146037c1148619131e150410c40a38b8217244c787f312a900a6122887b1601000e140868d134a2f742fa85db0066268c4c2809b132a00a44bd83310eca1bcc340809f0e0e188433e898b0006060417882ad09ba182c30682d1010225fc0e387530e6a028c13782f5117234c44c782270a39028e57b8c1511a901e633e868d134a17b43b38079131e16d404d8565137d026e34689a50362261203cc98b088213fc03c8849110e026c064826301ce255410085b9019626542a281230c32130c26e812f0d1a269466580a2825f04bc0df897e825f076c16181b50389048e2dc85ed0b1e26940d6868d05860f441eb40cb8bd60a7204dc8ab1092262c2208033134627b44ab897f132a026c4a483e1001e154c4c2850d02ee16b44aa409b89f217ac01989a313da25fc3f48539025e25ec19889d319b20ef41fb8177130901e64c584410066268c4f080791292026c2c985b90b0a160c4aa80e70382048c4d2868d02b625fc06585410a8a265429c8111025e206c4bd41239316026c03c89490b0a161c051846d0c42218409141c181ce1ae4122841b07ba213c28589d518a1026e03c8949116e026c4bf81c1041a1c1c0e485db0bd62654698801a8393186426e81be83831db434689a5014608cc31081238392265204dc0791292027c01989a30ea60ccc04d868d134a1d9c05182330c4237dc4ca409b866600cc4d183b100f2252404d81db06be06d407389550586323a04dc0791292083401989a30ea60ec443289e1088226ec4968123003225ec0b582450656026a0b5c5a90d6e1dca091c9bb125a213c4ea885113de00cc4d183b1088215cc1e78b8f0146269409186170bd6265427389570a8a0f9a091c4410a821fa44ca84e707ce255a051c7671281026e4dd892d10a227bc1998753076207141618955073623ac2d680e714ca058428586a7024501e643289e1088215cc04f803313460f8400780e10aa6261400c897b06620fbc4aa820702ee16e4161897f07621d4c4f68be1073623541cc8c1f109e057c0b58221035e20343db8053006a00e43e440338e0e1dbc04d85730b6e22140e0842b066a266c019807902de250c3d54033814626940198949046e263c04d87610b6e070455d897103960cd4127897f075a2f0c4248885133613642c58621061e139c128899480f3026c3b085b703822aec019894912e2072c11b8263066a22144cd898f00f2262c4aa84410aa6018434542518bd622ea112c0db01b225ba03cc09b0b6e1d8455381c080670704106803307d601e2038c99b132a33bc4c5403380e21fa404d85b7038208943b08abb046e0cd44428955133625c44ca898b131e09140738957116a093c429803280f3070404d85b70f0210dc448871500f1093e0e083d3065d01c604d85b7110a070419a8761157608dc106822504a2185c2f788910926187426e858f00e225544cd8971132a262c4c7824501ce255c45a843710a60f4c019407187d606bc4bc8070846f070404d85b7110a08dc112856500e908de0e0809b0ec220041e98aa912aa252c35085b715760cd44428949133625c44bf80d9048a04ac42789d5046e0a020e0c0a30d1a26920a6c299126d026e05189a501361a32077c1c1029a03bc09d40df8aca097a056c9d70fd2373a04dc09b01be02b44aa41c78dea09ca0e2c20d086d037e2e583eb1a7d02b604d86c10ebe26f44b8894b131e039c06f801912f60cac140867d0662262c2a98949041a1eb44bf8437075e066433c80ad1335037e04d80df12fe1b0425c419d909221940f640df81361b043af89bd12e20ebc199894b131e039c1b086791336091420e8392813732bc24c85c71012341c442833507460f4c1f28955133625fc4b882450666026c10682250452262c2a08565131e039c20e409b8b8e22144cd880907ca25c41e9897f06660cd41228d0712aa0e8c24d80a3134a252406c836310922144427886513de27540a1809b131e067406f8168833b171c19a8885133609141998363109e27540a188490936028c4d28553049e262c18786210b15026e40483d312fe341c4aa83e50746171c19a888509a6126c051894b033a1cc44c581c70a8208a40e2809b086a287c38b846d0b2d071e4b8894901b20ccc0e381dd00762c540e5c0191a05071e442899b12e2091419980d906c6213c4ea81431092219405189a50eaa03c20a1c6230d5218fa078c39919520a5c0784121853605a2057c3a307d6101c4e940a38242028c2f68cae8147050c0518833015d050e09085b7195d04860e3831b0146050c10681c70242248c05180af0bea22443c887168287028c3ae894b0722050c44e839f0cfa072a1cfc3910146050c44e8121038e248a1c8c1c70637134c51e81e98b6e12620e5c0af0c3a17c42b6414386362d72051c0a30722071c24c80a30b6e28f2051c0a30eba32bc2f685b7137d028e0e380a30bda2e1405186091479028e3ae80a30c261e4c3898a3c8147261421881c70146003c4a489f70c32048449140a38862071c05189f712761862051c1c70146072c4c740a3886201f43ae86cb038e1b3417484990242)) (q (ReplayFast.packedGroup 6 0x22e2212c4250ef112ae2fc82fd083d0ae60198ae504021fa41fc844f0b8e0bfc40889c3057112164568485089d12a616b83791515129622782ff1022107c251c1cd0e0105ee2e18565133205ea1acc44109ce027c5848c3b0c7a0d643b88d2884b7268c572825b1001128645682dd1001127e5248369073e275c040893b136912362738545091907a657282dd03d1123635c8441098234e2237c46f09190fe65728201089e0fe430b449d95ca0c44400449392e2268c57283d709230ef43be43e9864a0fa2247cae507ae0c443be448b953a0e62242c2ff14d20202075c56501d512061b489d688b3135430c440787ae2b9422c417b8c2e07e40bd42c78b56016421d8bb9098e224c25640e181c20b1a09bc199026d032e2db820d01950b1e1638bf287b70f5c203417d8ec60f6c0be84b886072244181447f865610c2011ccd5004507fe1dd81ff086e0e1c448447d840610da23dc4bf00dd0ca61078c4485c70ca4214419f833e0f7a013c2e305be009c03744798fd20e84693416f898a05ba1a1c9c111fa1d6465442b3868a0d0c17c82b288ef155c4ca44698812155c1fe872d0365119e1e78459879a1df222bc5630202013c4cc805a88ab146467840eb85e606fc26e80ea88a726ec51c8c72889f08041d24171840205c2098c11f026111364e98118889331bc4a4439588820e5221ac049085110c61fe83bb086d10a61c383850101107617e8282855b0ab44a443ad874a0cbe197832509310b0609189a283cb25fc1d6897082df1aec2d28059087a207a0a1c97107ca062a01bc75510922144427886513aa07b4654886d02860a5c0b1816102ca33d432286bb058222940b7803703c90186198832b0066263c2a7844105d2106c6dd8061082a098a030c2e9048a1a84030840f86622bf41b183ad081d106e12280e715b60f14405441792e20f946ba441583fe10da207c97f07a61c140e58948881b164c2d084079b761e020b7c7e1145a05bc5f1440589e6155c100853887ef159407d84090a390fc6132828883e309c40f841478a9a051a1f5c9e1116e31fa1f4c517073e0e942bf820108d50f9e364853c85130a241d241f58c2e205c0fa808087c70d2438b41838306272217bc18305ed084e0c18212842f060c10b43df830617521eec1830bad0bce0c182f2821f060c0874073830601ca037c18300dd05fe0c1817e82f7060c0bd41af835e25520d6c1ad12a90c46188895483eb07d44aa43d78b9625521e8c5b912a901960328954834306844aa41a5834a2552101c20312a907fe0ff8954879f17444aa43cd87be25521e1c3d112a90ef61f8895487770f8c4aa40f981f22552033c06712a905d60ba895487731e0c21443ab8f0617fa1d2c79313490e862fa89a4873f173c4d243918dfa26921c6c41713490e1e20789a4870b10344d243838bee26921b4c5d313490d8620289a486bf1e3c4d2434f8df226921a4c6f313490d062a589a4866f1e444d2432f8ece2692192c765134903c61d980f085f70ed41f440418ea2010202ec3b300b900b63ab802c82fb0f4c0be427d848a09f20bcc74302f1014639e80508447125417d411586ee088a05bc115016d0c6e1d887da85eb151c672423184622b02178c38d0cd5081e2d0820683031d5c0c0409b8156026a177c74707550a1e1e4828685db13fc3e242a589ee0a9216bc5450ce50b560738456838309640e042d18e8e264a161ca49136d099e53e83848213042413342b1849e0d3a155c75f055508ce2db823283970d540e5427585d609d2156c8f513090aae3628d2e827b04f46058b92854700cc4d041e98efa1dec6a78dd703d10a761768aec84e716bc3cc42658bda269212fc5b50931094e009894884a317341c3424f9686297c1dc83a3077625541d283bd142a1dec6eb8307093216fc559424b931e003c4a44237831e064c02b88fc82430ce4496886907460af41f1821503da25542d7812084671d8455d422f85aa156c41a8dce843309141e38b0113e20852103c0db03c2064a05ec22b09fe089c05e42018be226920e4c32b038904de09b89a481e7036407080f2838f25c44bd8d0313a5070615e8a6303ed04b6391872b0766064c1cc805505320a5c57f4001800204b44d181079342230c0838984825b096c1a083831425041e3b787a1066e27ca000c1070496268c0008985057a1c2c4d2879704f10006083824b1346094c1a48955038204044c785ad01920d1433c899b000225ec21580110786269433e82d90502262c23681c712fe0ce43a987a5039226543f485f110c214f439a812d1956107a0e4c4410a8a24320e3c34505ae0aac3b482b1064a0e84350805302be27d40c8881d11c5070608382531299041e083890104b20dc2083c0011426099416c804505260a040838282836706cc4aa41b18e8e0ce444c419d8b2608520c0c6a9107d042e5098d93021505de4908913090d04be52583cd1072364a085cb6d001504164aa82c3035902f61158105017a0da40854123876a25fa081c5bf12a9037e1e6832e804309941f2810300420094051c32114c608bc0fb409b9962252a001c9850006230a03cc39907360a8c0b2841480070d544c289a90005012e1d8819d0805000e34689a500f2026c00188150fd217c424c84d30c3618544eb84bb0df230fa001c68d134a000c025897a8007) (ReplayFast.packedGroup 6 0x19e00182c900ce04fc1d082010276000c59d826513360d842148385066e0d7c4bf8753011a04144ca81191a06046c3a38339086205fc035898f072e26cc0ac81750ac619f4026816d13420a4c1c4826b10ae0e020bac7531336000c1d08b3b086201ac4c7811906721d1c08d80830402176c4c5817513420a043108cf708c6007c27787ef0a5e32143d888c104e21f840ea8161037905d64c5820f0bb6266c38381750c1a18240bd83450e92144439d84cb0b7905ee38e800b19aa228447c417582321d1c0b6838908c622e4297416d9366046419c808302da09ac13d83810e3a216466a851d0b260bea0b6cb71040a17e20acc20f0a8215344c584db009a187405482930b1a1704141800700e50416001836112fe02341da899b0d721d4c214808300ce0e8459d8105023201c419c88571372219c49481db07321dcc4b8829b086216bc078410584022652046c0030852019c0468329057a340a046c0030852083c1b0897f00ce08042ed899b020a265408c807102361d1c19c885710ba220445f898f05a214ac276808d12e204e615e895a811b26e407684030d5a0232082c00306c225fc3a98429041e019c1008541132a151c2a681191316263c03884db0cfa215c30e82db1252164c20483b70ee5019e4cd800307420b2408286b904ca08041b0842906be25fc1da875301de05641948949041e2cec4cd837501721594306898f023226544c58b3309ce110425484bb0b5a019c0d0849902722d520acc00304020e84164842901de0d844bf8753020a0ed41af82651292083c4cd86b9167607141ba80b90aca18344c78119132a262c59984e7088212ec2d683bb00ce06844b8849916aa00a409cc517027904164cd8003002e25c41d0832312fe0804214820f06520264077894901fb0dd405c8565131e0e544c540ef841e150405c894881db0ec43a989b910ce24a44f6839b0ee603240af81870b260412063c29b01e1021e2e082288103136c3fc407186c2382457c40638222046c202899480b7155c02d85c10b6a1264192839f089d016e100840501de185a027c62506b1008e100855d10aa10a200bc0011291000e08c898500062524007c38f0f3d000e1bb800f0006170c2b2801702020fb422b8022802f000c00789850066268400b899b12e2091413b884b109e27542c6800f0006170c2b283f9130a005c572894b0d4200cc4cd846b00c6191439a84390a4620d413d83e90afe0c7c1b484b30271005e572894b0ede127412d84a11bae0c1c4b88253093209940bd887080070464001898506ee2524156879e8007003c4cd8565003212bc00189710202378c66a851d0a3e0fdc0f1845105ee0e344eb400f80e2005c4c2898f001e252401989a115ca266c00c897b009e1fa422783f912760e7c42589711aea0f6425282b8809f005c4c2898f001e252400c897b00e200cc4d08ae5132a021c4b880c71492013c02d845f01da03f44c2898f001e252416189d70946020207ecae505fe0e92076c04f149200641d083750c2211bc2c6405b800a03f402d40e595ca0e9424f81f90945031e00b8985131e003c4a4801912f600cc4d08071132a021c6ba897107b225fc19c876f09260efc185899b0d622b944c5854502ea039425481591172241c06383a50dc60da41cf870f13ae24ec0dd40c7803225ec4ca8747131e176c1d08265146605fc088818902da03b40634189874200640c484810955031e39a8737018e05b20acc5450882139c4e388db12ae056470a894e81cb03942174175802e00cc4c2898f001e25244c589a100e200644bd8995010e35d44b883d90ede124c4cd86b115ca074c0ba861f0c4206241d2839f127610920c4c019074212ac1b4839f027a0adc040804902aa24041b58367046208e20bac5450882139c61d8189161103962a284410e8e139c439887513c2271c46d837d12ae056470a863d023a039431240878e8e0c2c4cd86b1001e093c122838b04ee0cc4424884f13c220ec17782cf05a6021c02b805506f60df41758221023a276a043c99b04ee26ec43b840712fe106414b808703dd01c600b8985131e266c007894915ca000400c8971013e093c24780e712f626a43f9884911ca01c410087e9089e0fe4371893b122a0e7c088862107cd01c600789490032123c000897112f61fcc42489a901ce093c01989a10ede26542738ac9131616340388447089605d40f4897e82eb027c19886211406278468483fb14e61d6408e826f138101c63f98849013e0cc427386211406213c4ea885113de239407385090c7a142c35186af0e12166c32c87bb0a4e34243ad4017930a092c4c784b100e21fa41008b490a4a005c4c2899b1346000c4b889b302ea09744c587a3134212d424284a484bb149400b87e9040211c43d189a1096a113c242834f068211e420f41758e6622b41d38de280e300644d1898513360f0425b89a112f6000c4b880710b5a0e4c246899480e32654273899b0d72010c07c89971316151416b8175091a164c30c84c309a601c41a083ac82eb1d1c2ed860902ea25fc19c875305021884231825c89772fac3b942d782ae044416b8280896f1e8c4c24375809e2924630870082eb237c1ba81ad02ea26ca258c99b0962261223cc46d08f112d64fb88828963092c00c84af800225c4001c9a3000625ea09ac8c1026a)))) (q (q (q (ReplayFast.packedGroup 6 0x263c21c8b0b0202156c6f78749132a002c38f8af6811301d400983e502f605d404440c5848a168420d872b01c901d603a870702b2132a05ac089002501d64cd897102b2004c001898b1342046419580b5078a01d44d186b9055e169c51c892d0ee61d4c060c36112fd01d64cd897100060cc4009832b016a106c4c7824502b22b943d681a912fe01d466086a1018a1a6c3bc807b093202f429280e0817b012403e898f056a2654117855b16ae18cc3928293017a1cea03ac99b00060cc4009832b016a106c4c783c5048a056431088d911c62194429840f0192038c06880750a82156c4ca846302f203043f789c1029a2e0203ac0130656000c3928075195e031205ac331013e1884044841513460e8c1e186b9055e00a44bf804111b228e43a9886504da24b41cc839b0ee60a6c05a859f0c0a168c3dd802f805e20820bdc387060610a20bac01300062b941f28bc11ac6035c50e800a8173007410480b882b3266c33e89a10006004c09f8159082e29fa0acc01d12f6056412283c51a0a0cc4471885306c603240738a470e4a10a20acc0890cfa3582044cdbb05c61052009c013130901663108d01088222d4458881d13aa2e3c31e82cd0596081a018c73705661a7a017c8e515ee22dc432862108c6030419c817906f214b4297872309de180c1cc8889088a0532011c059098a12b2009c0031562004c007c949001e0462009c0030f4e004c5488023131e040401780891341008e548898b0006004c4d08de307b20a044bf803100460efc0f3899b02ea26840ac8089953e0734082828b051a02220bac5a101922404210821d116a22c440e89d502de27d4354823682b300c400184ff1bc60f640ac804514260a441b841598032270c0828217083e05540ae82fd0ad637a41494105839a070c0aa402f8202000c4d080191bc60f6414081050d9a32bc55e845d000e107401741059386031657287790b9a274427083e281130dc4509804502aa29f4149401392e2004c4a480231336000c0188ab10f4e25c4044898f1342062c0c182811342091408c82b1109e275442489e107162b9433e846d19821a843bc89d106920e9453488eb0696044464c408992e20464198841b0542262a018c1050006261401887a7018900c64c28971002625244cd802312e209144c2810515ca022408c8277109e27540ac83cf01f61de43508caf006210e43218621050105664c2811904ee213c4ea8245131e19f40ac416d95b2066a0acc98b171e0a02044c9851bba000a011c003020a26140ac802313420ba414082d907ea2b9408c801912e226a40b682dd12fe02244c787790b9a27441a487170cfa270c2704089849e1d140f385a10fe6039c4248851137627843e3887714e6285c0c9841904e20584044884482db0cfc4d04159930a1e9c00141418b7a1cea011cae5004504164d189850f4a000a072c54f1689038657289d106960d241d240d79a9e1dec0cf877c818b0ef457284910ef6040c65789a080470c443bd877d02060312001c00301fa10cc001802301ae039416480fd07ca36ec1d18d0312e225ec031886281af000c01182c901ca266c07e83e51b7608941e9897f033200cc4d08ae512e2035c681898f0402113c12680e11316157430b40e58006008c4cd894908ea03f46dd897f041a104c00e841701ca263c2b285c30c2e080405c842881cb091401989a101ce04ac0d5884f13aa1ddc4c580e50e02265c1d0820118bd03f6194842881770f5c0d980bb035d035e4bf899512e225ec4c781e501ad038649d897103560e7a063c99512e225ec070898e815b1dec6a7868f063d028615d8498811b353c24c40238046268a035cb570505019e3f480ad034a07d202dc20f0aca02e2027c0db0b5a154c220828e8047266c0018067003204641b08387085225fc59d8083041e1d4c19c804f0046265408d874706520e8c02d808d057a1ae4035898f018e0e0413580a10b26170417d877304be28e4493868110ca03c407e856310a903f64c583e90c423162050c61909aa028415280fc819f0e641cd829704ea058406740fd93660a4a063c75310ae216443382fb073216bc063405b813210c44b88d0300da244c0ed4023827e020c4bf801902320ca41d18023011a0af4077898f0aae05c442a846d00b503be35c83390ea6036c2d682fb0ee6224c4938933126221941b9881d07320e6c5f8829905360a5c4ee80f10fc2061422387b10a1a091c0a087c2811b0e8c4bf83390ea625c468182f3013e0a1c1788063109226ec4c789e110ca24b41bd839914ca05ac0464023886225c46818022811b088417586a700f1008e0418023131602342ab8409102d02361d8809f027e0ce43a9898f04c6154c2208bc3176626b460f884910a226ec08b885710ca27bc496837b073212240b582eb101d013e001836112fe1d4c214820f070e2cec4cd8067003225240e282c30746262c046899501de02e42b2898f09ce110402780fd0b5a25c425d86b90579013e4cd898b0882139c08c87470746000c1b0897f06721d4c1c38b3b013210c435c8971097609142cc85a90dfe0a044d0824d032a03a406a804e811b266c001806708520b0c4c58387167607141d1804906c225fc3a983850fd202b425a88170192268416d8593034a1dcc496889314720d5c113898f020205c417986690639) (ReplayFast.packedGroup 6 0x1060018011130a00fc1fe89a112e2004c4d183c70e9a266c35c811906620cac00c8041024e10dc1e1897f00a601c446c88e314722194429892d11ba21b466c816b0ee60a6c06a80e90b322702038c99b000600444c283fd132e262c22086b90219014e4b880c919b2213c4ea82af050101060018011130a0ff4198832b1336091455f82191092164c2cc85a913c201044bf83c3061206fc4a484dd07c201b430e898b0aba2652020c99b048a0cc455f884913c2000c40d804b19660a6c05881b717f900fe00980359346006e3cb8002802725c408c8003002226144d0832b0032266c12280331b760a0420a818b0c422524093898f04c603442a8884910a2213c4f789d50b3a2e9c0098dbb0ec60222009c86513c225c4198899b048a027c001897f03ca1d5440d839b0d0a02fc4368be10845000e009801b012e25c401a80750026000c4cd80710f4200640e580d9079226844bd81c7109221444dd88070f8e24b412b80c101b2078453683c90b4e063c198809f0ea61b5c18d816504e61a9c14087cf0f7618843eb826d10420ea42a88b191bca021401f403580e225c44a4809d002601d400d8003133600d400187a100e900d64d08119003205ec219815b12fe1d4c19881b5131e0f2404f85a70852020c02482810cfa18844c580a1006a1a8435386b70082204c42488d91a3e014c064815d16aa15042ad8111132a118c67b8c8504de03d2029c3630476090414988fd032e064402982e0808318843a9886511ca09b41cd839902c605940b0829f145a13c41388af6806b1d4c1e4809f0ee60104493892d10ca28e41cd83990c7a18fc0b18161087a00d414f40a1885201241408385070e1d4c1e485a701461a9c35b80bd0a76100c064823b11e602840048282817b18841988849109e278443289d511aa0e6c68f826f11f9028e198809f063603b40648857139a2d5204ec9490036004c04e815b12fd027603a80031336234c1d4839280eb006c03a8013012f096453182bd086e0d842148267012e02740e086930145008612c833b1496008450940a194c610d4149407580ea268c00d801315ca06646258251014101d64d180bd0036004c03880031336031c164898f024e25ec4b88947129201d412083310b4215446f281e106c210a4517897f0106044c1d78487164e2c6442887d513de2b7401f407595fa21444f78add00e9031e4c782c90b42066457280c70e0e069c6eb877d011a033e2c18288818f298c0cc89a112920ba419a80c70cfa03942b8846d04762d0417384bd07bd02f600d8137002502e648f8428815b0264531841480e3004c00d802f8132298c0a1401b803601c4017801300062b9455d83e5050203dc05683a5070e0d2c1a3818501ae19b41a2836e816b1dbc05a407180e2006e4d1802f00061e8400d4071802603044b8811902b201c400c8127005e0a044cd89a10d6200bc0098429010602f205acd7b0ef901c6009807108ea25fa038c013016a00744b88333005e2b9405c898f00e2156c0178013070e10a459d82090092033c149827b0a6620d409e8b54819f00140178269001208ac47985110281001600280ff11e502f619983c5048a0d744c38453109221a44f080cf11a901c6009858d00b2263c57280130a4a01c205cc99b005e000c20d80758b1a262a038c2b505c6303c4e880bd0851016605c8428805f0164001802f1ac101560f988e903bd00be00980c101c2266c00180130c4201d44a4805913460464195818900aa263c03883cb0b4e078435c87530ee624cc40e86d70e8a249c136892d147224bc0a2867d1316007c660816f0c7a08fc21c87b9032a06043718b59005e125c1ee402f9336268c1e585a70d721d4c3b9892703c224cc40e86d70c42007c4968a39198208fc3dc874504da12642b9802e80ab0f2c2d386b90ea61dcc499881d040e0154077407181c2266c0018075129201644d1811900260cac0c486210796169c35c87530ee6249c0f08933103a1b5c4968a3910ca24bc19c80710d0219f44c5801f198205bc11f834280e303844cd800300ea252402c89a30232004c19581890c421d141e585a70d721d4c3b9892704da2784096898f03c224cc40e86d7125a28e4497867d1316007c660816f0c7a08fc21c87b9032a06043718b59093215cc0388820833f0ce418c418190ca0ce4310818106850656272851b0a4215bc0648525031e05944104145800615541c9412d8796169c35c87530ee624b44498933103a1f4c493886503c2154406d8d45028a112c09641898776050e21b820308510166572801301c20f94001818500b2256c06b4059802603840c2807512920d54001899b0286263c33e8059131506161f28bc102f32fe452c8cc517b103864cd807501c205d64b8811913460064093802881c301d40098003133603840ac8971078a0914310898b1292046400c8127024a007c19887a906a2212401d89e1063105660098dbb070e10a459d847c81cb25c40c5898b12f601840688263131e103456940e192e219f44d081190662038400c8127094d03864b88d0511c6214c57282450592049c06882bf08ce25fa068c9710232049c1318afc81131dec10d8103195d01d64cd80030026056403a80891ac218840ff83d51316268c1e585a712fe0cac35c87530ee6249c49688e5147233044fa863d0476)) (q (ReplayFast.packedGroup 6 0xcb44d1402192e2268c15d802080a7298c218404b84b2298c15e8267086d01060cc8908807f088403c4037823a05ca00ec0030022004c00e8985005b268c0cc85c3064d007604080030d1a268401f802d0cfa04644c582811336004c056827902b625fc19c867d12e208340e483a3000600742168565010e1d34310846d006e2654231804111b2249c68f804b0b261dcc35386b700a62bdc64288e70222210c0ab80f5043a20d2029c33904e209bc03c8b4f18d1012e2b280030c2e07441d584f518250106231899b0c420ce4001874d002621944728a0311ba2bdc32c84ef09da1a24138826f053a09f467a80e3043d00de33e8565041a021c009815b003a0fcc48c80371aa6004c00181d10c160ee417f8314806f021c423402d9342004c01f8119003204e433e898b050225c419889491a06000c3a0874d133613fc310846d0082265401b802d05e20f24424884f13c2219450189d51a3e012c154897e8097206c490804b073500de4cd86210662000c3a68013074602640d1803701b225fc424884f0372278443289d5050e23541cd8d1f0097044c13781651bd901064cd86210662000c3a0874d0a9a046c231837f19d609bc036887f10b6212446c88a70906196437580f4805b13cc2ab802c806f0e8c1088098805b318c234402380061e5c4d180030cde004c0018011130a0664011801914c6266c174833507ea19f4072823b05ce12f4557877a8047000c3cb80231b22000a011c02308e204644d184cb0026000c00889850332298c00089711336018419a87ad044602b420982090116009a011c0030f3636aa00fc3e517823782009c01300061e5401189a309fe00b44c58013000600444c2899b0d62046400c874112ba25c400f824508160cc42e180370082252409380d906ba04d4428884f100e2754322863f08721c9c05289950a9a046c0a384730a5901062e18011130a0cc427f840b0e0e08342b284750c3a185c4bf85db00820d8c064840080831d543a08849109e219449a883b00ba1e2c38682d2806f13fc6dd83fd07b602d41768aaf15d6017a011c0130102268c4cd802d1316263c2208013000600444c286b10232007c01b835500820f9401183290aa606fc5f7897f10d21d5419c83b300ba0e6414d804b01e20774186803b099a024a025c5ab098e12b201bc0030022261400c8119131e00b44c58013133625c4122877706622364471886510a60344106847512fe07943aa836307360324073815f1b760f5c0d6402d80e2268c0018011130a00b44ae802d003204644d1804b000600444c28013133625c41e28331003e075c4bf858d084e06ac09380c903d500b600189a3002226144c7805306aa0f94011801f02fa25fc2c6804b0766046419c80030eaa036c6f180191336004c3588621005a00dc4ca84e70a8e06c448688690896111c0b440378006266c31083390766004c358802d08e214942ae803711b2330431e823b048e111c1b68169039e21a423088e915e100de4cd862100061b9c19c87550e8221944728935006e0e6c578878b09d2058423286a50bcd014e4c781190096004c4cd8971048a0f1419880e700a60d8a040c795000501d61dd8c7c80e3000c3ca80128097004c0018795000600444c2801f0096268c6dd880280bf12fc05d404b800600444c289a3003e0f5c6dd83fd0026266c020801912e2091402580d100a7213c4ea8d050b19012e4c28081062e1c02020c3bb103205e44d14023882e268a00fc0130f36000a009c9a10502017c4cd80410cfa262c310804b003e000c39e83cb002601c44c780530e9a1ae4011811912b6037c4bf8339024200b451c8899198218f411f8439087a03d40b4899510ca0294493819c80e319f44c5804b000601043a6899b0d72017c1e5804e80bf008c029847f0025012e02989490026008c106805f0096263a02fc0230cfa262c00981c9077601043b783d50582000c4cd86b90b5a08544968a3913ea0a02029c68d0005012e2b2810102ba040466a81e28083008c01fc2a3134500de3aa8254806b0ecc0a681ec8047268400187970046000c00989a3002226141f2803500320cac333817d03860ee403e8212806b086c044875f15b1008e01a813f000600444c2801306aa105a009c9a10502266c0098023000604644d0876f002226140ba899b12e2000c3a68331006e263c195876f003603ac0e440378d72039c53289f119b1008e4b889a3000600444c2803f00520f4c4bf83330eaa266c4d082810c42263c0198013078a046400c80231292049c06c80af03c22454424885110ca0c3c3e381ed00ba0e6c14d819302ca169402f88948047000c08c8011130a26844b883330eaa266c14086210066004c1e28245013e19f44c58037081e032407180230d761aa40b488691472226432084e50872147c2ad899508c61fbc5a7402380061d544cd8621005a330446c8a3910ca0e6c0b48187087a008a01fc9a313362684019897100260a040628392805326840c5898e8027266c4b88245000600444c289a10232006419583310026268c01f83fd0082263c204804b157e00a4424897f13c20f0c18481bf1292137403684770c39012e20489b1024e159407d80870a4636040ae402980060f1c198899b048a2afc10c8029009632cc424857b052e27844328787103620bc05881b7112d) (ReplayFast.packedGroup 6 0x18c143802c800f25c44bd8331024e25240018005013e006c4c580ab06c2268c4bf83b10056263c2a980068057004c00180ab134625c4002836112fe0ec44bd81270036262c0518949013e11b427f817100c62654231802f0d66015448a80130a9a118c3a983b1013e037401587ff110e249c3b9808f1182217c048819e800f1fb4424885113c2201c5f080068057004c04f89e1116e0fac5f0852d0a5e09bc27685e91ada233a002c0190026000c00d898b005608344bd89710076028c01e8795134600a43738707013e11d44bf8755000a263c0738035009a138c14285db0f1624e4020861d138e26542c98364808311d401480cb093217cc1dc82ff05f2024a01ac01301ce1d543738331013e15043f4899508c6139c02880550bc600d40208849115600240958bb9047a05a44e088fd10d204743f3404191ca005201ac4e701ce0f141988b210b5600d2002c029041a006c2b280050b86016c271861c807b01f44f5403b815600744d1402b8032004c4a489710036262c001846d085625ec093801d134600cc03e80ab01e601e44d083d312fe004c3aa86e7078a0cc404f844d022a245442488511376265408881170226219449a888f03e632a4436878b02ca176c2f38b730a7a2324263854102961eda00ec795014500462b280fb08120332005c01300520184236817104021fa46e78817051204a40158455008d001e009842b085202e41bd808303e232ea002c0cb0135000e05a80c112e2028c38380bf00fa079401d801b0006149400284ff0ad60162002c707017e25fc03e801b1316046400c801d131e001c00280830851001609f87070036004424d84df070e10a459d8049041202a40028072800f1c1c05f897f00fa006c4c58119003a04fc009809f0a92118c00583330852020c003885d10a22a0c0718774802b004c23186771a390046009809f000e214423180550012004c2318549099200544438c6b0022135c01e4015802622dc03b827104de0de42f2400981c60212003c01308c601542a484c9111e22fc63583ff0bba005401e806f0faa1ad400587d1060a0a5c37482710fea241438740038076046400c80b50182007403e80a30e0e02fc0f2897f00c2006c4c5897100060b8c00980e709fe0ccc04f8429070a012402088ab116a2784429812b04760a4c1358283070200240038111021e2d52020c0130a9e039c2d0833301a62c0c5d385070a1a1394221843b029a0e6443489bb025608ec03582928017047c0ec4003931e004c030801b08da265415a82e30ab632646a9804102520e0c038800b000600fc5ab873b0ef2013c149823513a214640a880930722373a01dc0a30036262c4b88707018210ac4a48125016a01f400e80f3078a078405f897f002625c408c83310032049c4a480bb162a212401d803913c2067a05fc06107a612e40cd8099817e00fa042c243025501960098a63010a0264214804900ca0a4c0cb81f681831e6c051402b8056043a05fc013092e033a05ec5ad0116025c4bf83cb0d66332205dc9490032071a05ac9a3015b1e84051407980c21dec056807881670b1459840b184ca0f4430b40358a8a139c1e280e71b1a24544248851023a21944f78c83006902be0308233007e26f200bc3bb01f2005a056c5b7007d00a60308029122d02ae03083d71b7901b61e6806d02d902964c280231bb900760308dbb00da0072051c0231341000e37b80028143053c001409b8136000a04ec12f0005024e1558002811b042c001408b9306000a044c9e9000501a60348002810f0a9c001408583fa000a040c2e5000501f613f800280230044116407b869a000a03cc0b3000501c665b800280df00440a4406d9a1a000a030c0ab0005017e3ce800280bb04240014053921e000a027cbd10005012e70b8002808f244400140418186000a01fccb1000500a63698002804f194400140258c56000a011c679000500861308002803719ec0014017800620e410540138b22000a008c6370007000c00d868d002e004400989a303321e6c014401b8036004200ec77d0206023200bc4ff00460046008801d131d004600b800300222614009803f004a00844d180410265009601f8017000600444c280130e9a046400c8a63024e0af4025833d04b2011c01385ad12fe0edc3b9892710ca07b414a81c105be12fc012806f009b01f403d83b8808f004c01f80170032049c001801100a6261201fc00300222614009820d00ba004c00089711336000c3a68119066200fc07385ad079202044d0867d1316110414086210c76087c27484eb0482092402386a71055011e7118a64807f004c0018011015a261200bc013000600444c2801707fa02645318436804f000c00889850026009c4b880df020d009e4a4899b0102268433e8449131611041f74017802e000c008898500260c8a00bc97f1336009c2d6801712e2039c4f6831b10921a9c35b8865007e046200bc3b70b5a000c3aa899b00222614009801704b20af408c8a6300961dcc027892713162784432892103da09ac14a832103820b7c023804d08f5012e0018011130a004c350804a804f000c00889850026009c02ec413134500fe19983af00061d54009817703da0bac01f40278026000c008898503f6227410783131346066402e85b70b8e0be41ad802680bb000c00889850026))) (q (q (ReplayFast.packedGroup 5 0x54001808b012e25fc09186b30ea600244ca82f5131e25244ca811b0036262c2a68007002a03f41c38429070a10cc09d801d065e0d7c2e08458803b004c00d898b08c6000c045897f067200840038745001605fc1cb801d0bb614bc460885f10de0e041cc826b052a2dc4046401d8026001c001801b074a0a243318025092a01740138a1300a614541b8400b8026125c1f840098026000c0108007003611b40b882010012263c00580db0aa60a2405e8387004a13941a38d6e802b02b4008c0070006268c030805f137a026455d400b8026001c001801b08da1ccc398832506e214fc2c4807f1529002600980070402000c00d846d089e1ccc398838706e22a5429f4007803a000c06080af1345001603a80038032004c003800512e2027c00d898b000625ec198801101461c1c01a83c50056263c073800b132a118c27385450072268c05f897f00aa005442488ab06c600241b28bb9047a166c3dd88fd1382232c08e802f0fc622e200ac013078a118c2a2809f00aa00ec27380e7116e239400a8b311a621ba408f837902a6197c21488b50c52020c4298009006d00ee27380e70662027c6c68b211092166c2d588b7145600ba01cc0130a8a139c23186b30b5a194c16388af188222e43a7875102622cc2005c013000e000c4b88005014600440158707041a006c23682010fd200b41428385001500d600980a3002225ec198820d013e006c4c5846d00fa268c1e4802b131e039c2d6802d132a139c2a283650df622ac472801502b625fc3a98709115d00b610087e90c2e24745a085d88057004c00d846d02e2016c2144011802625ec198820d013e006c4c580ab1346028c3838065078e1acc008898f0056265423184e70a8a10d41b0897f0ea6015401688af0b3216a43dd88cb005e230445c88bd10a6217c4e38843114e22a459485090476233408e87e302ce0e0413582710caa0a4c5168301121500be0598c5c805b004c2a284e708c604fc04f80c901d203540aa8111166233ac45c88bd0c5224a44468b270ee61f5428183528057083400d82010fd2186c1428385014e019c0a14011841a006c00840078032004c4a480050036262c4b8897b024e0cc400380d90056263c01689a300fa1044424885113c202e41218094805b004c4a4801b131600ac4c78553000e25c44bd8331024e00141f782d50886215c05c402b802625c44a4800701b225ec19881270036262c0518707000a027c001846d02e2018c4ca84630a9a0dfc138826f00560f1458981d503ba1f043f088cf050e268c03080bf129625fc01f80b700aa15cc3d8889b0bd2090c01c8057087e14bc45b87bc8057) (ReplayFast.packedGroup 4 0xf5c3bc803f04ca02c430c80410072138a009c007000a0054008897b135225c4127806d003a006c0118013132a0124100818c8027001c00280a30036262c4b8897b002a00440368045109223944d4824f013e00ac00f8013002d00360038015002200a4030897112f60cc44d4824f013e0284040807b003a01143bc897f109221442c9893b13c221944f7868114e600cc01a80690872006c012802d0e4600dc006848a802f00ec00b400f801e33c2004c1050011000e00182f68087010c004404d8006060a000c001001101263f48008808b1fcc00b404194920022009c1df002500f66f180088073000c4e1403789d6005a01ac271002500ce1378012805f0114004402d801e116a015c545002d009e001841e804b142c00b402388da004a00fc463002500760738017931e003e00a80030d1a00440074015800626144d187a30145004600180a4801f0184019894b0017002c01f4009801e001e0018984800b1a34001c0190026000c00d846d000e00140008015041a007c00b898b12f6027416080090e8a25fc19c8753004626843598011132a118c02a801d131e16b42a284e70ee612ec493839d0876219426680f0803b0054001800502021594043401182e200b2004c0050006007c4d1400592f6004400d898b004626844a48005000e)) (q (ReplayFast.packedGroup 2 0x3400080050022004c0518707007a001c0018061001600040068011000a00f400980070006006c014806100421de449d8047001e00b4044802f00620e440048026800f003400380a3009636fa009c00d000e028c01e83bd1b7d0006000800d8032001400a806101461c1c008807900520034009804d0086) (ReplayFast.packedGroup 0 0x32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h95 h116 h122 h123 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R u1 Z5 1),(R u1 Z5 1)⟩,Z797,(R u95 Z1581 95),Z2435⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3633,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z958,Z1845,Z2700⟩,⟨⟨Z482,Z3824,Z482,Z482⟩,Z1182,Z2119,(R Z2855 u103 103)⟩,⟨⟨(R Z651 u69 69),Z4063,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1367 u31 31),(R u37 Z2294 37),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z823 1),(R u95 Z1601 95),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z367 71),Z3689,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1041,(R u37 Z1908 37),Z2753⟩,⟨⟨(R Z514 u3 3),Z3866,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u84 Z1221 84),(R Z2168 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z695,(R (R Z4162 u60 60) u124 124),Z695,Z695⟩,Z1498,Z2342,(R u64 Z3278 64)⟩⟩,⟨⟨⟨Z178,Z3540,Z178,Z178⟩,Z873,Z1726,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u65 Z424 65),Z3724,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1080,Z1957,Z2781⟩,⟨⟨Z564,Z3886,Z564,Z564⟩,(R u121 Z1265 121),Z2223,(R u57 Z3012 57)⟩,⟨(R u71 Z736 71),Z1515,Z2366,Z3328⟩⟩,⟨⟨⟨Z285,Z3581,Z285,Z285⟩,(R u84 Z905 84),Z1765,(R Z2619 u52 52)⟩,⟨⟨Z456,Z3782,Z456,Z456⟩,Z1125,(R Z2059 u103 103),Z2805⟩,⟨⟨Z602,Z4013,Z602,Z602⟩,(R Z1312 u58 58),Z2258,(R u121 Z3137 121)⟩,⟨Z771,Z1537,Z2389,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3439,(R u65 Z31 65),(R u65 Z31 65)⟩,Z801,(R u95 Z1585 95),Z2462⟩,⟨⟨(R u7 Z337 7),Z3653,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u116 (R u84 Z1000 84) 116),(R u116 Z1858 116),(R u37 Z2716 37)⟩,⟨⟨Z486,Z3829,Z486,Z486⟩,Z1196,(R Z2141 u58 58),(R u64 Z2861 64)⟩,⟨⟨Z665,Z4078,Z665,Z665⟩,(R (R Z1391 u92 92) u123 123),(R u101 Z2311 101),(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3486,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z843 65),(R u95 Z1605 95),(R u57 Z2503 57)⟩,⟨⟨Z386,Z3706,Z386,Z386⟩,Z1053,(R u37 Z1914 37),Z2760⟩,⟨⟨Z523,Z3874,Z523,Z523⟩,(R u84 Z1225 84),Z2191,(R u57 Z2927 57)⟩,⟨Z699,Z1503,Z2346,(R u64 (R Z3285 u60 60) 64)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3563,(R u84 Z184 84),(R u84 Z184 84)⟩,Z884,Z1730,Z2573⟩,⟨⟨Z440,Z3753,Z440,Z440⟩,Z1092,Z2028,Z2790⟩,⟨⟨Z571,(R (R Z3957 u60 60) u124 124),Z571,Z571⟩,(R u121 Z1274 121),Z2228,(R Z3024 u60 60)⟩,⟨(R u95 (R u71 Z745 71) 95),Z1519,Z2370,Z3334⟩⟩,⟨⟨⟨Z290,Z3593,Z290,Z290⟩,Z915,Z1799,(R u116 Z2630 116)⟩,⟨⟨Z460,Z3787,Z460,Z460⟩,(R u7 Z1132 7),(R u57 Z2070 57),Z2813⟩,⟨⟨(R Z620 u5 5),Z4017,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1322,Z2267,(R u121 Z3144 121)⟩,⟨Z775,Z1541,(R Z2406 u39 39),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3449,(R u1 Z37 1),(R u1 Z37 1)⟩,Z805,(R u95 Z1590 95),Z2470⟩,⟨⟨(R u7 Z343 7),Z3661,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u116 (R u84 Z1012 84) 116),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2732 101)⟩,⟨⟨Z493,Z3837,Z493,Z493⟩,(R u84 Z1209 84),Z2147,(R u116 Z2886 116)⟩,⟨⟨Z677,Z4142,Z677,Z677⟩,Z1406,Z2325,(R u95 Z3257 95)⟩⟩,⟨⟨⟨Z87,Z3501,Z87,Z87⟩,(R u65 Z851 65),(R u95 Z1634 95),(R u121 Z2529 121)⟩,⟨⟨(R u1 Z398 1),Z3712,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1060,(R u101 Z1933 101),Z2766⟩,⟨⟨Z531,Z3878,Z531,Z531⟩,(R u57 Z1239 57),Z2200,(R u121 Z2940 121)⟩,⟨Z703,Z1507,Z2351,Z3319⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3569,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 Z894 84),Z1749,(R Z2592 u122 122)⟩,⟨⟨Z446,Z3759,Z446,Z446⟩,Z1099,(R Z2035 u39 39),Z2795⟩,⟨⟨Z577,Z3965,Z577,Z577⟩,(R u121 Z1280 121),Z2236,(R u57 Z3111 57)⟩,⟨(R u95 (R u71 Z751 71) 95),Z1529,Z2374,Z3338⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3613,(R Z296 u69 69),(R Z296 u69 69)⟩,Z935,Z1818,(R u116 (R u84 Z2677 84) 116)⟩,⟨⟨Z472,Z3801,Z472,Z472⟩,(R Z1151 u31 31),(R Z2086 u33 33),(R Z2832 u39 39)⟩,⟨⟨Z628,(R (R Z4031 u60 60) u124 124),Z628,Z628⟩,(R (R Z1338 u92 92) u122 122),(R Z2275 u124 124),(R u64 Z3161 64)⟩,⟨Z782,Z1545,Z2414,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3455,(R u1 Z42 1),(R u1 Z42 1)⟩,Z809,(R u95 Z1595 95),(R Z2485 u128 128)⟩,⟨⟨(R u71 Z363 71),Z3668,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1028,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2742 101)⟩,⟨⟨Z500,Z3853,Z500,Z500⟩,(R u84 Z1215 84),Z2161,(R u57 Z2919 57)⟩,⟨⟨Z686,(R (R Z4150 u60 60) u124 124),Z686,Z686⟩,(R Z1469 u31 31),Z2335,(R u64 Z3268 64)⟩⟩,⟨⟨⟨Z156,Z3530,Z156,Z156⟩,Z859,Z1712,Z2548⟩,⟨⟨(R u65 Z415 65),Z3718,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1075 u69 69),(R u101 Z1938 101),Z2771⟩,⟨⟨(R Z541 u67 67),Z3882,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u57 Z1248 57),(R Z2219 u123 123),(R u121 Z2944 121)⟩,⟨(R u7 Z720 7),Z1511,Z2359,Z3323⟩⟩,⟨⟨⟨Z267,Z3575,Z267,Z267⟩,(R u84 Z901 84),(R Z1759 u97 97),(R Z2615 u52 52)⟩,⟨⟨Z452,Z3775,Z452,Z452⟩,Z1120,Z2054,Z2799⟩,⟨⟨(R Z596 u92 92),Z3979,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1291,Z2251,(R u57 Z3124 57)⟩,⟨Z762,Z1533,Z2380,Z3372⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3617,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u84 Z945 84),(R Z1841 u52 52),(R u116 (R u84 Z2686 84) 116)⟩,⟨⟨Z478,Z3809,Z478,Z478⟩,(R u95 (R u71 Z1169 71) 95),(R u121 Z2102 121),Z2841⟩,⟨⟨Z638,Z4046,Z638,Z638⟩,Z1349,(R u37 Z2284 37),(R (R Z3205 u122 122) u128 128)⟩,⟨Z791,Z1549,Z2427,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3434,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z798,(R u95 Z1582 95),(R u64 Z2443 64)⟩,⟨⟨Z334,Z3635,Z334,Z334⟩,(R Z969 u67 67),(R u116 Z1850 116),(R u37 Z2703 37)⟩,⟨⟨Z483,Z3825,Z483,Z483⟩,Z1184,Z2135,(R Z2856 u103 103)⟩,⟨⟨Z652,Z4064,Z652,Z652⟩,(R u95 Z1378 95),(R u101 Z2304 101),Z3211⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3469,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z830 1),(R u95 Z1602 95),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z368 71),Z3690,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1046 u5 5),(R u37 Z1910 37),Z2754⟩,⟨⟨(R Z515 u3 3),Z3868,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1222,(R Z2169 u122 122),(R u57 Z2924 57)⟩,⟨⟨Z696,(R (R Z4165 u60 60) u124 124),Z696,Z696⟩,Z1500,Z2343,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3542,(R u84 Z179 84),(R u84 Z179 84)⟩,Z881,Z1727,(R Z2566 u58 58)⟩,⟨⟨(R u65 Z427 65),Z3745,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1082,Z2011,Z2783⟩,⟨⟨Z568,Z3888,Z568,Z568⟩,(R u121 Z1268 121),Z2224,(R u57 Z3013 57)⟩,⟨(R u95 (R u71 Z739 71) 95),Z1516,Z2367,Z3329⟩⟩,⟨⟨⟨Z286,Z3585,Z286,Z286⟩,(R u84 Z906 84),Z1773,(R u116 Z2621 116)⟩,⟨⟨Z457,Z3783,Z457,Z457⟩,Z1126,(R Z2060 u103 103),Z2806⟩,⟨⟨Z605,(R (R Z4014 u60 60) u124 124),Z605,Z605⟩,(R Z1313 u58 58),Z2260,(R u121 Z3138 121)⟩,⟨Z772,Z1538,Z2394,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3443,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z802,(R u95 Z1586 95),Z2463⟩,⟨⟨(R u7 Z339 7),Z3654,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1002 84),(R u116 Z1861 116),(R u37 Z2719 37)⟩,⟨⟨Z487,Z3830,Z487,Z487⟩,Z1197,(R Z2142 u58 58),Z2862⟩,⟨⟨Z673,(R (R Z4111 u60 60) u124 124),Z673,Z673⟩,Z1395,(R u101 Z2313 101),(R Z3237 u31 31)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z845 65),Z1606,(R u121 Z2519 121)⟩,⟨⟨Z387,Z3707,Z387,Z387⟩,Z1054,(R u37 Z1915 37),Z2762⟩,⟨⟨Z525,Z3875,Z525,Z525⟩,(R u84 Z1226 84),Z2193,(R u57 Z2928 57)⟩,⟨Z700,Z1504,Z2347,(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨⟨Z185,Z3564,Z185,Z185⟩,(R Z887 u20 20),Z1732,Z2577⟩,⟨⟨Z441,Z3754,Z441,Z441⟩,Z1094,Z2029,Z2791⟩,⟨⟨Z572,Z3961,Z572,Z572⟩,(R u121 Z1276 121),Z2230,Z3105⟩,⟨(R u71 Z746 71),Z1520,Z2371,Z3335⟩⟩,⟨⟨⟨Z291,Z3594,Z291,Z291⟩,Z917,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2632⟩,⟨⟨Z467,Z3789,Z467,Z467⟩,(R u7 Z1141 7),(R u57 Z2074 57),Z2817⟩,⟨⟨(R Z621 u5 5),Z4018,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1331,(R Z2270 u124 124),(R u121 Z3149 121)⟩,⟨Z776,Z1542,Z2409,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3451,(R u1 Z38 1),(R u1 Z38 1)⟩,Z806,(R u95 Z1591 95),Z2472⟩,⟨⟨Z360,Z3663,Z360,Z360⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1891 101),(R u101 Z2736 101)⟩,⟨⟨Z496,Z3839,Z496,Z496⟩,Z1210,Z2150,Z2888⟩,⟨⟨Z678,Z4143,Z678,Z678⟩,(R (R Z1418 u20 20) u60 60),Z2329,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨Z141,Z3503,Z141,Z141⟩,(R u65 Z853 65),(R u95 Z1635 95),(R u121 Z2532 121)⟩,⟨⟨(R u1 Z402 1),Z3713,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1070 u69 69),(R u101 Z1934 101),Z2768⟩,⟨⟨Z535,Z3879,Z535,Z535⟩,(R u57 Z1242 57),Z2207,(R u121 Z2941 121)⟩,⟨Z704,Z1508,Z2353,Z3320⟩⟩,⟨⟨⟨Z247,Z3570,Z247,Z247⟩,Z895,Z1755,Z2594⟩,⟨⟨Z447,Z3762,Z447,Z447⟩,Z1102,Z2051,Z2796⟩,⟨⟨Z583,Z3971,Z583,Z583⟩,Z1282,Z2238,(R u57 Z3112 57)⟩,⟨Z758,Z1530,Z2375,Z3339⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3614,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z938 u3 3) u20 20),Z1822,(R u116 Z2679 116)⟩,⟨⟨Z473,Z3803,Z473,Z473⟩,(R u71 Z1158 71),(R u121 Z2093 121),Z2834⟩,⟨⟨Z629,Z4032,Z629,Z629⟩,(R Z1339 u122 122),Z2276,(R Z3183 u58 58)⟩,⟨Z785,Z1546,Z2415,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3456,(R u1 Z43 1),(R u1 Z43 1)⟩,Z810,(R u95 Z1597 95),(R Z2486 u128 128)⟩,⟨⟨(R u71 Z364 71),Z3670,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1032,Z1905,(R u101 Z2745 101)⟩,⟨⟨Z503,Z3854,Z503,Z503⟩,Z1217,(R Z2164 u122 122),(R u57 Z2920 57)⟩,⟨⟨Z688,(R (R Z4155 u60 60) u124 124),Z688,Z688⟩,(R Z1470 u31 31),Z2336,(R u64 Z3272 64)⟩⟩,⟨⟨⟨Z159,Z3531,Z159,Z159⟩,Z864,Z1723,Z2560⟩,⟨⟨(R u65 Z418 65),Z3719,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1076,(R u101 Z1939 101),Z2772⟩,⟨⟨(R Z544 u67 67),Z3883,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u57 Z1251 57),(R Z2220 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u7 Z723 7),Z1512,Z2361,Z3324⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3577,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z902 84),(R Z1760 u97 97),(R Z2616 u52 52)⟩,⟨⟨Z453,Z3776,Z453,Z453⟩,Z1121,Z2055,Z2801⟩,⟨⟨(R Z597 u92 92),Z3999,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1302,Z2253,Z3129⟩,⟨Z764,Z1534,Z2382,Z3373⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3619,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z947 84),(R Z1842 u52 52),(R u116 (R u84 Z2689 84) 116)⟩,⟨⟨Z479,Z3816,Z479,Z479⟩,(R u71 Z1171 71),(R u121 Z2106 121),Z2843⟩,⟨⟨(R Z646 u69 69),(R (R Z4047 u60 60) u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1363 u31 31),(R u37 Z2285 37),(R (R Z3206 u122 122) u128 128)⟩,⟨Z794,Z1550,(R Z2430 u103 103),Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R u65 Z21 65),(R u65 Z21 65)⟩,Z799,(R u95 Z1583 95),(R u64 Z2447 64)⟩,⟨⟨(R u7 Z335 7),Z3647,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z997 84),(R u116 Z1852 116),(R u37 Z2710 37)⟩,⟨⟨Z484,Z3826,Z484,Z484⟩,Z1186,(R Z2138 u58 58),(R Z2858 u103 103)⟩,⟨⟨Z654,(R (R Z4076 u60 60) u124 124),Z654,Z654⟩,(R u95 Z1379 95),(R u101 Z2307 101),(R u64 Z3213 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3477,(R u65 Z66 65),(R u65 Z66 65)⟩,Z833,(R u95 Z1603 95),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z369 71),Z3701,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1050,(R u37 Z1911 37),Z2757⟩,⟨⟨(R Z519 u3 3),Z3870,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1223,Z2170,(R u57 Z2925 57)⟩,⟨⟨Z697,(R (R Z4166 u60 60) u124 124),Z697,Z697⟩,Z1501,Z2344,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3545,(R u84 Z181 84),(R u84 Z181 84)⟩,Z882,Z1728,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u65 Z428 65),Z3746,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1083,Z2022,Z2784⟩,⟨⟨Z569,Z3889,Z569,Z569⟩,(R u121 Z1270 121),Z2225,(R u57 Z3014 57)⟩,⟨(R u71 Z740 71),Z1517,Z2368,Z3332⟩⟩,⟨⟨⟨Z287,Z3589,Z287,Z287⟩,Z907,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u116 Z2624 116)⟩,⟨⟨Z458,Z3784,Z458,Z458⟩,Z1127,Z2064,Z2807⟩,⟨⟨Z609,Z4015,Z609,Z609⟩,(R Z1314 u58 58),Z2262,(R u121 Z3142 121)⟩,⟨Z773,Z1539,Z2395,Z3386⟩⟩⟩,⟨⟨⟨⟨Z35,Z3445,Z35,Z35⟩,Z803,(R u95 Z1588 95),Z2466⟩,⟨⟨(R u7 Z340 7),Z3656,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1008 84),Z1866,Z2722⟩,⟨⟨Z488,Z3833,Z488,Z488⟩,Z1198,(R Z2143 u58 58),(R u64 Z2868 64)⟩,⟨⟨Z674,Z4133,Z674,Z674⟩,Z1397,(R u101 Z2316 101),(R u95 Z3252 95)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z847 65),(R u64 Z1624 64),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z389 1),Z3708,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1056,Z1931,Z2764⟩,⟨⟨Z526,Z3876,Z526,Z526⟩,(R u84 Z1227 84),Z2194,(R (R u57 Z2929 57) u58 58)⟩,⟨Z701,Z1505,Z2348,Z3317⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3566,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z891 84),(R Z1735 u33 33),(R u116 Z2580 116)⟩,⟨⟨Z443,Z3756,Z443,Z443⟩,Z1095,Z2030,Z2793⟩,⟨⟨Z573,Z3962,Z573,Z573⟩,(R u121 Z1277 121),Z2232,(R u57 Z3106 57)⟩,⟨(R u95 (R u71 Z748 71) 95),Z1527,Z2372,Z3336⟩⟩,⟨⟨⟨Z293,Z3595,Z293,Z293⟩,Z930,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2646 u123 123)⟩,⟨⟨Z469,Z3791,Z469,Z469⟩,(R u7 Z1145 7),(R u57 Z2076 57),Z2824⟩,⟨⟨(R Z625 u5 5),Z4019,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1336 u92 92) u122 122),(R Z2273 u124 124),(R u121 Z3150 121)⟩,⟨Z777,Z1543,Z2411,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3452,(R u1 Z39 1),(R u1 Z39 1)⟩,Z807,(R u95 Z1592 95),(R Z2482 u128 128)⟩,⟨⟨(R u71 Z361 71),Z3665,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1023,(R u101 Z1892 101),(R u101 Z2738 101)⟩,⟨⟨Z497,Z3840,Z497,Z497⟩,Z1212,Z2152,Z2901⟩,⟨⟨Z681,(R (R Z4144 u60 60) u124 124),Z681,Z681⟩,Z1447,Z2330,(R u64 Z3266 64)⟩⟩,⟨⟨⟨Z152,Z3505,Z152,Z152⟩,(R u65 Z854 65),Z1646,(R Z2537 u97 97)⟩,⟨⟨(R u1 Z405 1),Z3715,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1072 u69 69),(R u101 Z1936 101),Z2769⟩,⟨⟨Z538,Z3880,Z538,Z538⟩,(R u57 Z1244 57),Z2214,(R u121 Z2942 121)⟩,⟨Z705,Z1509,Z2356,Z3321⟩⟩,⟨⟨⟨Z261,Z3572,Z261,Z261⟩,Z897,Z1756,Z2607⟩,⟨⟨Z450,Z3763,Z450,Z450⟩,Z1117,Z2052,Z2797⟩,⟨⟨(R Z593 u92 92),(R (R Z3977 u60 60) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1288,Z2241,(R u57 Z3118 57)⟩,⟨Z759,Z1531,Z2377,Z3351⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3615,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z940 u3 3) u20 20),Z1827,(R u116 (R u84 Z2680 84) 116)⟩,⟨⟨Z476,Z3805,Z476,Z476⟩,(R u95 (R u71 Z1163 71) 95),(R u121 Z2096 121),Z2836⟩,⟨⟨Z631,Z4033,Z631,Z631⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2278 37),Z3193⟩,⟨Z788,Z1547,Z2418,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3458,(R u1 Z45 1),(R u1 Z45 1)⟩,Z811,(R u95 Z1598 95),(R Z2487 u128 128)⟩,⟨⟨(R u71 Z365 71),Z3674,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1034,(R u37 Z1906 37),(R u101 Z2746 101)⟩,⟨⟨Z509,Z3855,Z509,Z509⟩,(R u84 Z1219 84),(R Z2166 u122 122),(R u57 Z2921 57)⟩,⟨⟨Z690,(R (R Z4159 u60 60) u124 124),Z690,Z690⟩,(R u95 Z1475 95),Z2340,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3534,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z869,Z1724,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u65 Z421 65),Z3721,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1077,(R u101 Z1940 101),Z2773⟩,⟨⟨(R Z545 u67 67),Z3884,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u57 Z1253 57),(R Z2221 u123 123),(R u57 Z3010 57)⟩,⟨(R Z728 u31 31),Z1513,Z2362,Z3325⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3578,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z903 84),(R Z1761 u97 97),(R Z2617 u52 52)⟩,⟨⟨Z454,Z3778,Z454,Z454⟩,Z1123,Z2057,Z2802⟩,⟨⟨(R Z598 u92 92),Z4001,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1310 u58 58),Z2254,(R u121 Z3132 121)⟩,⟨Z769,Z1535,Z2383,Z3375⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3620,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z948 84),(R Z1843 u52 52),(R u116 (R u84 Z2692 84) 116)⟩,⟨⟨Z480,Z3820,Z480,Z480⟩,(R u95 (R u71 Z1172 71) 95),(R Z2112 u97 97),Z2847⟩,⟨⟨(R Z647 u69 69),Z4050,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1364 u31 31),(R u37 Z2290 37),(R (R Z3207 u122 122) u128 128)⟩,⟨Z795,Z1551,(R Z2432 u103 103),Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,Z800,(R u95 Z1584 95),Z2457⟩,⟨⟨(R u7 Z336 7),Z3652,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z999 84),(R u116 Z1854 116),(R u37 Z2712 37)⟩,⟨⟨Z485,Z3827,Z485,Z485⟩,Z1191,(R Z2140 u58 58),Z2859⟩,⟨⟨Z659,Z4077,Z659,Z659⟩,(R u95 Z1384 95),(R u101 Z2310 101),(R u64 Z3214 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3479,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z840 65),(R u95 Z1604 95),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z370 71),Z3703,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1051,(R u37 Z1912 37),Z2758⟩,⟨⟨Z522,Z3873,Z522,Z522⟩,Z1224,Z2179,(R u57 Z2926 57)⟩,⟨⟨Z698,Z4167,Z698,Z698⟩,Z1502,Z2345,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3547,(R u84 Z183 84),(R u84 Z183 84)⟩,Z883,Z1729,(R u116 Z2568 116)⟩,⟨⟨Z436,Z3752,Z436,Z436⟩,Z1088,Z2023,Z2788⟩,⟨⟨Z570,Z3951,Z570,Z570⟩,(R u121 Z1271 121),Z2227,(R u57 Z3015 57)⟩,⟨(R u71 Z742 71),Z1518,Z2369,Z3333⟩⟩,⟨⟨⟨Z288,Z3591,Z288,Z288⟩,Z910,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u116 Z2626 116)⟩,⟨⟨Z459,Z3786,Z459,Z459⟩,Z1128,(R u57 Z2067 57),Z2811⟩,⟨⟨Z611,Z4016,Z611,Z611⟩,Z1320,Z2264,(R u121 Z3143 121)⟩,⟨Z774,Z1540,(R Z2404 u39 39),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3446,(R u1 Z36 1),(R u1 Z36 1)⟩,Z804,(R u95 Z1589 95),Z2468⟩,⟨⟨(R u7 Z341 7),Z3658,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u116 (R u84 Z1009 84) 116),(R u37 Z1876 37),(R u101 Z2729 101)⟩,⟨⟨Z491,Z3835,Z491,Z491⟩,(R Z1205 u20 20),Z2144,(R Z2882 u52 52)⟩,⟨⟨Z675,(R (R Z4137 u60 60) u124 124),Z675,Z675⟩,Z1400,(R u101 Z2317 101),(R u95 Z3253 95)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z849 65),(R Z1627 u31 31),(R u121 Z2525 121)⟩,⟨⟨(R u1 Z392 1),Z3710,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1058,(R u101 Z1932 101),Z2765⟩,⟨⟨Z529,Z3877,Z529,Z529⟩,Z1228,Z2195,(R u121 Z2939 121)⟩,⟨Z702,Z1506,Z2349,Z3318⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3568,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z892 84),(R Z1737 u33 33),(R u116 Z2583 116)⟩,⟨⟨Z444,Z3757,Z444,Z444⟩,Z1098,(R Z2033 u39 39),Z2794⟩,⟨⟨Z576,Z3964,Z576,Z576⟩,(R u121 Z1279 121),Z2234,(R u57 Z3110 57)⟩,⟨(R u71 Z749 71),Z1528,Z2373,Z3337⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3596,(R Z295 u69 69),(R Z295 u69 69)⟩,Z932,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u116 Z2674 116)⟩,⟨⟨Z470,Z3792,Z470,Z470⟩,(R u7 Z1148 7),(R u57 Z2080 57),(R Z2830 u39 39)⟩,⟨⟨Z626,Z4025,Z626,Z626⟩,(R (R Z1337 u92 92) u122 122),(R Z2274 u124 124),Z3158⟩,⟨Z780,Z1544,Z2412,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3454,(R u1 Z41 1),(R u1 Z41 1)⟩,Z808,(R u95 Z1594 95),(R Z2484 u128 128)⟩,⟨⟨(R u71 Z362 71),Z3666,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1025,(R u101 Z1901 101),(R u101 Z2740 101)⟩,⟨⟨Z499,Z3841,Z499,Z499⟩,(R u84 Z1213 84),Z2154,(R Z2909 u128 128)⟩,⟨⟨Z685,Z4146,Z685,Z685⟩,(R Z1468 u31 31),Z2333,(R u64 Z3267 64)⟩⟩,⟨⟨⟨Z154,Z3524,Z154,Z154⟩,(R u65 Z856 65),(R (R Z1658 u92 92) u128 128),Z2541⟩,⟨⟨Z410,Z3716,Z410,Z410⟩,(R Z1073 u69 69),(R u101 Z1937 101),Z2770⟩,⟨⟨(R Z540 u67 67),Z3881,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u57 Z1245 57),(R Z2217 u123 123),(R u121 Z2943 121)⟩,⟨(R u7 Z716 7),Z1510,Z2358,Z3322⟩⟩,⟨⟨⟨Z264,Z3574,Z264,Z264⟩,Z899,Z1758,Z2613⟩,⟨⟨Z451,Z3764,Z451,Z451⟩,Z1119,Z2053,Z2798⟩,⟨⟨(R Z595 u92 92),Z3978,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1290,Z2250,(R u57 Z3123 57)⟩,⟨Z761,Z1532,Z2379,Z3352⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3616,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z944 84),(R Z1839 u52 52),(R u116 (R u84 Z2683 84) 116)⟩,⟨⟨Z477,Z3808,Z477,Z477⟩,(R u71 Z1167 71),(R u121 Z2100 121),Z2837⟩,⟨⟨Z635,Z4034,Z635,Z635⟩,Z1341,(R u37 Z2281 37),Z3204⟩,⟨Z790,Z1548,Z2420,Z3424⟩⟩⟩,⟨⟨⟨⟨Z61,Z3463,Z61,Z61⟩,(R u1 Z817 1),(R u95 Z1600 95),Z2488⟩,⟨⟨(R u71 Z366 71),Z3675,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1038,(R u37 Z1907 37),Z2748⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,(R u84 Z1220 84),(R Z2167 u122 122),(R u57 Z2922 57)⟩,⟨⟨Z694,Z4161,Z694,Z694⟩,(R u95 Z1476 95),Z2341,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3536,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z871,Z1725,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u65 Z422 65),Z3722,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1079,(R u101 Z1941 101),Z2776⟩,⟨⟨Z546,Z3885,Z546,Z546⟩,(R u57 Z1254 57),(R Z2222 u123 123),(R u57 Z3011 57)⟩,⟨(R u71 Z733 71),Z1514,Z2365,Z3327⟩⟩,⟨⟨⟨Z284,Z3579,Z284,Z284⟩,(R u84 Z904 84),(R Z1763 u97 97),(R Z2618 u52 52)⟩,⟨⟨Z455,Z3780,Z455,Z455⟩,Z1124,(R Z2058 u103 103),Z2804⟩,⟨⟨Z599,Z4002,Z599,Z599⟩,(R Z1311 u58 58),Z2256,(R u121 Z3136 121)⟩,⟨Z770,Z1536,Z2388,Z3382⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3632,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z952 84),(R Z1844 u52 52),(R (R u116 Z2694 116) u124 124)⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,(R u95 (R u71 Z1175 71) 95),Z2117,Z2850⟩,⟨⟨(R Z649 u69 69),(R (R Z4062 u60 60) u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1365,(R u37 Z2291 37),(R Z3209 u122 122)⟩,⟨Z796,(R u95 Z1580 95),(R Z2434 u103 103),Z3432⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
