import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (lf 155653) (lf 129205167055019) (lf 8389369933) (lf 3227943)) (node (lf 1187857) (lf 9076626847213796245654) (lf 1892455) (lf 3408241)) (node (lf 7895918115861830975622) (lf 876623) (lf 139104127590605) (lf 12483493912)) (node (lf 29139809902627) (lf 12544200348022960848916) (lf 8389615707) (lf 1695939))) (node (node (lf 78582687194285503361908741) (lf 16040452263) (lf 12913153249393756520526) (lf 3522881)) (node (lf 1812111379) (lf 12685099188) (lf 7584161895) (lf 3375485)) (node (lf 720660063086346376) (lf 7315529805) (lf 1080995317913600174) (lf 13087604776)) (node (lf 125906229436579) (lf 122609976631495) (lf 141304224522429) (lf 14228774996))) (node (node (lf 1368199) (lf 3557187603) (lf 1153045214564843680) (lf 3342675)) (node (lf 46732801122323) (lf 55531042021381) (lf 16175145129) (lf 11274616839)) (node (lf 1279072873855795212) (lf 909391) (lf 9445818464107209818288) (lf 116560312827956)) (node (lf 127005875314855) (lf 53332287332377) (lf 3195139) (lf 126458065109076))) (node (node (lf 106501) (lf 169328347742228) (lf 57731139264549) (lf 3490145)) (node (lf 117110136283269) (lf 15503909063) (lf 8389501035) (lf 14228185172)) (node (lf 123705863954585) (lf 5839167571) (lf 1859795) (lf 15436529766)) (node (lf 92919941079177) (lf 16846119067) (lf 3211535) (lf 138553901154406)))) (node (node (node (lf 1335429) (lf 128655344124075) (lf 123709890928845) (lf 3457325)) (node (lf 5435957257) (lf 101717107974297) (lf 127008828350631) (lf 3359091)) (node (lf 10330320810210796666888) (lf 1679555) (lf 1135037413930598604) (lf 13892780056)) (node (lf 55528894275619) (lf 120960574963860) (lf 16980599003) (lf 14362894422))) (node (node (lf 10000375941) (lf 7583703081) (lf 1008928926708908190) (lf 3227973)) (node (lf 10134659219) (lf 21475229728) (lf 62129454227497) (lf 3473789)) (node (lf 828750302635262088) (lf 14027432133) (lf 62129856716849) (lf 117659019165736)) (node (lf 125906229436549) (lf 1108007568553951430) (lf 1153060609606779068) (lf 15034081376))) (node (node (lf 22541666230281) (lf 12148170899) (lf 7181475939) (lf 3359063)) (node (lf 29138736029701) (lf 15369609413) (lf 16846266603) (lf 1490951)) (node (lf 14966595743) (lf 1958095) (lf 1007699) (lf 126455917625396)) (node (lf 127005875364007) (lf 6376104027) (lf 3350935) (lf 125358687682646))) (node (node (lf 647185) (lf 101716973625493) (lf 13134568226422340206660) (lf 3391845)) (node (lf 47830433718291) (lf 13356277897) (lf 68727060930637) (lf 15033491552)) (node (lf 1335331) (lf 14430150867) (lf 16577781975) (lf 1597626)) (node (lf 128105521160359) (lf 6510321755) (lf 3326223) (lf 128105521160359)))) (node (node (node (lf 1597587) (lf 7315267597) (lf 1008927827197329612) (lf 3424565)) (node (lf 11879456909) (lf 101717040857240) (lf 8781695141208057757862) (lf 3408249)) (node (lf 10330573015638421438472) (lf 1925327) (lf 7584211051) (lf 125354526933016)) (node (lf 55528894308389) (lf 1761367) (lf 2072701) (lf 15302418532))) (node (node (lf 7231862348606289805445) (lf 7583703081) (lf 12986944728738600517664) (lf 3342663)) (node (lf 14161207443) (lf 680003) (lf 15638257893) (lf 3383707)) (node (lf 120409073901723) (lf 15906480325) (lf 13577312604388730732592) (lf 131952670539816)) (node (lf 1368103) (lf 1108007568553853078) (lf 1007711) (lf 15436734566))) (node (node (lf 10268778629) (lf 12550824099) (lf 15504023779) (lf 3440987)) (node (lf 5704425477) (lf 15369543813) (lf 15772442795) (lf 548871)) (node (lf 1318945) (lf 15101206733) (lf 679987) (lf 1491011)) (node (lf 8486322024707295297670) (lf 14967087323) (lf 3490053) (lf 125359358771296))) (node (node (lf 1433745) (lf 828761849185206420) (lf 13134568226422339960868) (lf 3424615)) (node (lf 100615582834835) (lf 1044949476048404616) (lf 7315693645) (lf 15436144742)) (node (lf 11476967587) (lf 14430134419) (lf 3080296) (lf 14362820694)) (node (lf 6789194545579406164104) (lf 68725987057749) (lf 3326231) (lf 6789194545579406164104)))) (node (node (node (lf 4630585349) (lf 11879702695) (lf 53332690034775) (lf 3350935)) (node (lf 14027071633) (lf 1126003273486450842) (lf 1908841) (lf 3506553)) (node (lf 101715631349911) (lf 1053962173398220994) (lf 132507192090855) (lf 98967321215016)) (node (lf 6778298373) (lf 12617996333166656897046) (lf 208915598770268) (lf 16107724912))) (node (node (lf 319495) (lf 97318457376912) (lf 141302345490653) (lf 3178833)) (node (lf 29138736029715) (lf 1728707) (lf 15638257833) (lf 3506559)) (node (lf 119859250970779) (lf 1695823) (lf 141303419314385) (lf 12080144436)) (node (lf 100616656707747) (lf 6510288983) (lf 17249042672) (lf 16913129596))) (node (node (lf 11342585993) (lf 169328347856932) (lf 15504007331) (lf 3318163)) (node (lf 117110136283283) (lf 8412670172895966150788) (lf 68727060930667) (lf 1695751)) (node (lf 794657) (lf 15101206673) (lf 2023635) (lf 14228570196)) (node (lf 10920940892388331929636) (lf 14967070931) (lf 3211529) (lf 126459138850916))) (node (node (lf 1433759) (lf 135801968320663) (lf 1062977070778040484) (lf 3244399)) (node (lf 118209782161559) (lf 647245) (lf 139104127639781) (lf 16912539772)) (node (lf 12013887651) (lf 48933972254741) (lf 25233784920) (lf 16107651184)) (node (lf 8560118009301034123400) (lf 8389402717) (lf 3244315) (lf 8560118009301034123400))))) (node (node (node (node (lf 286725) (lf 129205167022243) (lf 123709890978005) (lf 3424553)) (node (lf 3288473613) (lf 1107986675685179542) (lf 13208364209916567371846) (lf 3441009)) (node (lf 7896026205551422750854) (lf 876635) (lf 1135039063399416036) (lf 10201096216)) (node (lf 55528088969251) (lf 12544200349672429617172) (lf 1007723) (lf 14227767363))) (node (node (lf 10000343173) (lf 1071953480082866342) (lf 123710025195735) (lf 3547567)) (node (lf 3422724115) (lf 16912982202) (lf 62129454243881) (lf 3391869)) (node (lf 828750302635278484) (lf 6241755205) (lf 1076488969238724782) (lf 11274936360)) (node (lf 99517145063557) (lf 118211661586583) (lf 139104127525053) (lf 14362001487))) (node (node (lf 1630343) (lf 12282405043) (lf 1153045214430625952) (lf 3391829)) (node (lf 1677893637) (lf 11953868503918561476612) (lf 1925227) (lf 11275395112)) (node (lf 1279072873855746060) (lf 1712335) (lf 9445818464106941382832) (lf 117659824472116)) (node (lf 100617059360931) (lf 5973385241) (lf 3227907) (lf 131955623329876))) (node (node (lf 9664831620) (lf 101716973740181) (lf 59930162520133) (lf 3514795)) (node (lf 810731505810817156) (lf 8486466157489704943750) (lf 68727060930661) (lf 14362001415)) (node (lf 123705863905425) (lf 6107603027) (lf 1859763) (lf 16107618416)) (node (lf 128104447402149) (lf 9224371956933029675162) (lf 3244303) (lf 138554572243056)))) (node (node (node (lf 1597573) (lf 128655344099490) (lf 139103322218709) (lf 3522861)) (node (lf 3288604689) (lf 101717107875993) (lf 131407143297191) (lf 3391859)) (node (lf 10330573015638421454868) (lf 1794253) (lf 1135039063399366860) (lf 116558433779736)) (node (lf 3557105701) (lf 117112082825364) (lf 16980598971) (lf 15033172035))) (node (node (lf 11074183301) (lf 401425) (lf 1004422578034032798) (lf 3342661)) (node (lf 10403094675) (lf 1597507) (lf 7047258153) (lf 3506557)) (node (lf 1269787) (lf 14832771277) (lf 13577312605488510992464) (lf 123156577386536)) (node (lf 810740302977712260) (lf 999917328870719638) (lf 1139548160517701820) (lf 15301640271))) (node (node (lf 9739988966106397196292) (lf 12550856883) (lf 6778806307) (lf 3424599)) (node (lf 46730922074117) (lf 13758931077) (lf 15906726059) (lf 1491079)) (node (lf 10671579287) (lf 1712209) (lf 1007667) (lf 131953475846196)) (node (lf 6715398561535624495238) (lf 6376087635) (lf 3416479) (lf 126458199326806))) (node (node (lf 148439304372230) (lf 103915996881045) (lf 13134568226422340206628) (lf 3424613)) (node (lf 1252013892092182534) (lf 15637979273) (lf 8389533805) (lf 15301640199)) (node (lf 2617548835) (lf 14698586323) (lf 16577781943) (lf 1523791)) (node (lf 101716705222821) (lf 68725718605909) (lf 3211543) (lf 101716705222821)))) (node (node (node (lf 1597603) (lf 1351139265060618276) (lf 1135030266232520908) (lf 3473717)) (node (lf 10805715081) (lf 101717040758936) (lf 9076843046387410583718) (lf 3424633)) (node (lf 88520954929301) (lf 1794243) (lf 7584211047) (lf 126454038577176)) (node (lf 55528088969221) (lf 52232775721031) (lf 1711436586065690716) (lf 15435874371))) (node (node (lf 1105927) (lf 7583703057) (lf 12986944728738600452128) (lf 3195211)) (node (lf 14161240211) (lf 811075) (lf 128108608659625) (lf 3408255)) (node (lf 120409073868947) (lf 15906611405) (lf 141303419363565) (lf 138549740404776)) (node (lf 56627600613411) (lf 53332287348821) (lf 909407) (lf 16107044943))) (node (node (lf 11342520453) (lf 12550824083) (lf 15772459235) (lf 3211615)) (node (lf 5704687637) (lf 125908377247941) (lf 9224444023324234498218) (lf 1597447)) (node (lf 270361) (lf 16174948557) (lf 1666398938913718322) (lf 1597622)) (node (lf 1384489) (lf 14832853203) (lf 3514795) (lf 126458870415456))) (node (node (lf 1695889) (lf 846776247694688404) (lf 130307497681061) (lf 3457383)) (node (lf 118207768879251) (lf 127556637982856) (lf 8389501005) (lf 16107044871)) (node (lf 12013838499) (lf 14698569875) (lf 3080280) (lf 15033909344)) (node (lf 8560118009301034123428) (lf 6510321749) (lf 3490073) (lf 8560118009301034123428)))) (node (node (node (lf 4630618117) (lf 16040468655) (lf 6510338139) (lf 3408193)) (node (lf 14027202705) (lf 9224218816401005428890) (lf 62129454243941) (lf 3539321)) (node (lf 88520954912905) (lf 1679437) (lf 132507192090799) (lf 12215189544)) (node (lf 55528894275589) (lf 12617969311018801217558) (lf 139105067180253) (lf 16912449603))) (node (node (lf 581639) (lf 131953275027600) (lf 1153045214564942032) (lf 3244369)) (node (lf 46730922074131) (lf 1859779) (lf 16175145189) (lf 3539327)) (node (lf 2214764557) (lf 663631) (lf 9445818464107210014928) (lf 13087703092)) (node (lf 127004935774371) (lf 53332287348761) (lf 17249042656) (lf 117661971955796))) (node (node (lf 11342651529) (lf 169328347856916) (lf 15772442787) (lf 3375457)) (node (lf 99516071190661) (lf 1630279) (lf 7584194667) (lf 1105999)) (node (lf 2214797329) (lf 16174948497) (lf 2023603) (lf 14362787926)) (node (lf 10920940892388331929608) (lf 16846151899) (lf 3227913) (lf 131956697071716))) (node (node (lf 1695903) (lf 828762948696850582) (lf 1044961022799544484) (lf 3285391)) (node (lf 118209782145171) (lf 745549) (lf 139104396091621) (lf 92369177608216)) (node (lf 15235113123) (lf 12544200349672429731908) (lf 2056315) (lf 16912957564)) (node (lf 8560118009301034107016) (lf 68725718556749) (lf 3277083) (lf 8560118009301034107016))))) (node (node (node (node (lf 9518817198302440767492) (lf 102266259726498) (lf 139103322218715) (lf 3522857)) (node (lf 2214731785) (lf 1107986125593821334) (lf 13208364209916567371814) (lf 3457393)) (node (lf 1253401) (lf 12175328519692063703106) (lf 1080994218402152652) (lf 13087473688)) (node (lf 3557072931) (lf 121510330785989) (lf 1007707) (lf 14228676692))) (node (node (lf 11074084997) (lf 1450033) (lf 123710025195679) (lf 3178821)) (node (lf 1812127763) (lf 16912982196) (lf 7047274537) (lf 3416479)) (node (lf 828746454143238280) (lf 7315497029) (lf 1974385) (lf 13892911144)) (node (lf 125906229469349) (lf 135804653068487) (lf 1153060609606910172) (lf 14362992726))) (node (node (lf 1122313) (lf 12550840499) (lf 1859683) (lf 3424597)) (node (lf 3556974613) (lf 11953940561512599404548) (lf 16040960235) (lf 12080021511)) (node (lf 10805829787) (lf 1695943) (lf 9445818463007429755056) (lf 123157382692916)) (node (lf 127005338427555) (lf 6510288921) (lf 3252619) (lf 138552693194836))) (node (node (lf 13691388045) (lf 103916265447589) (lf 59930162520101) (lf 3539297)) (node (lf 954846693886673028) (lf 14027382981) (lf 62129722662989) (lf 14362402902)) (node (lf 88521290481808) (lf 5704933395) (lf 1728691) (lf 16912924796)) (node (lf 101716705222823) (lf 1810525) (lf 3260687) (lf 101716705222823)))) (node (node (node (lf 1204359) (lf 3288637453) (lf 139103322218701) (lf 3375413)) (node (lf 5436088337) (lf 101716973658265) (lf 9076870068535266394310) (lf 3252619)) (node (lf 10330573011789929414664) (lf 1925325) (lf 1957999) (lf 117657945423896)) (node (lf 6778331173) (lf 990909030104334484) (lf 16846250171) (lf 15033983072))) (node (node (lf 13221666949) (lf 925745) (lf 1843297) (lf 3211591)) (node (lf 12013707411) (lf 565315) (lf 7584161833) (lf 3539325)) (node (lf 155037179535378) (lf 15906513101) (lf 13577312605488510992432) (lf 125355600674856)) (node (lf 1026913085091496068) (lf 1108007568553951382) (lf 1153060608667254972) (lf 15302516836))) (node (node (lf 9740061023700435124228) (lf 12282388643) (lf 7181492323) (lf 3490135)) (node (lf 46732801155093) (lf 15369674949) (lf 16040943843) (lf 1523719)) (node (lf 14966579355) (lf 12396644407632502292496) (lf 811091) (lf 138550545711156)) (node (lf 8486285992611741450374) (lf 6107586587) (lf 3449251) (lf 131955757547606))) (node (node (lf 1187975) (lf 846777897163571364) (lf 13134550210374361710628) (lf 3457381)) (node (lf 1252047976952643590) (lf 127557309087940) (lf 68726792429645) (lf 15301927012)) (node (lf 3422855203) (lf 14295916691) (lf 16577650871) (lf 1695930)) (node (lf 97318121808009) (lf 6241869909) (lf 3227927) (lf 97318121808009)))) (node (node (node (lf 873787397950718084) (lf 1351139265060569100) (lf 1135028616763703500) (lf 3506485)) (node (lf 14026940553) (lf 101716906541208) (lf 9076870068535266164902) (lf 3449251)) (node (lf 84122774184073) (lf 1925315) (lf 7449960551) (lf 131951596797976)) (node (lf 3557072901) (lf 52232641372183) (lf 208915598884972) (lf 15436636262))) (node (node (lf 73735) (lf 132503030849705) (lf 12986944728738332016672) (lf 3244363)) (node (lf 7748434236364146507923) (lf 1614019) (lf 16175145191) (lf 3441023)) (node (lf 102265185853586) (lf 14832738445) (lf 141303419347177) (lf 12215287860)) (node (lf 1324080283297005574) (lf 5973401685) (lf 210014909087838) (lf 16107823216))) (node (node (lf 92919001391241) (lf 1482805) (lf 15369789603) (lf 3244383)) (node (lf 99516071190675) (lf 125907840311429) (lf 1941613) (lf 1105987)) (node (lf 6509830169) (lf 132506252353741) (lf 2056439) (lf 1491023)) (node (lf 26940786663461) (lf 16846135515) (lf 3547567) (lf 131956428636256))) (node (node (lf 1302663) (lf 846777897163456660) (lf 130307497435301) (lf 3506535)) (node (lf 100615985504407) (lf 127557309087880) (lf 132507057873125) (lf 16107233392)) (node (lf 11476983971) (lf 8043744303020015894674) (lf 25233784920) (lf 15302344804)) (node (lf 8560081976655523119240) (lf 68725987057741) (lf 3522841) (lf 8560081976655523119240)))) (node (node (node (lf 4630683653) (lf 11745452199) (lf 6510338135) (lf 3440961)) (node (lf 7674638256168252833928) (lf 1126002723126591642) (lf 7047274597) (lf 3187075)) (node (lf 101715631349909) (lf 5436448837) (lf 132507192058031) (lf 12483625000)) (node (lf 99517145063587) (lf 12617996333166656798742) (lf 139105067049149) (lf 16913031292))) (node (node (lf 1122439) (lf 1466419) (lf 1013431976714698912) (lf 3342673)) (node (lf 3556941843) (lf 1613893) (lf 132506789388457) (lf 10200743943)) (node (lf 1279039888104259596) (lf 647239) (lf 9445818464107210014896) (lf 12080242740)) (node (lf 100617059377319) (lf 5973401625) (lf 17248944352) (lf 123159530176596))) (node (node (lf 6198790635083801870468) (lf 1387137825643986964) (lf 1876069) (lf 3408225)) (node (lf 117108257235077) (lf 12027664488512300269574) (lf 68726792478821) (lf 1695879)) (node (lf 6509830169) (lf 132506252353681) (lf 2056419) (lf 15033876576)) (node (lf 10920940892388331913224) (lf 14967070875) (lf 3326217) (lf 138553766936676))) (node (node (lf 1695919) (lf 1107986675685277862) (lf 1062975421309026468) (lf 3309935)) (node (lf 118209782210711) (lf 876621) (lf 132507057823949) (lf 98966247473176)) (node (lf 8338730055520019054755) (lf 12544200349672429731860) (lf 1024123) (lf 1695811)) (node (lf 1400875) (lf 6241820749) (lf 3522845) (lf 1400875))))) (node (node (node (node (lf 1204357) (lf 128654538793122) (lf 139103053766869) (lf 3440941)) (node (lf 3288473609) (lf 101717107974313) (lf 13208337187768711561254) (lf 3482023)) (node (lf 48930482233365) (lf 1695949) (lf 1135039063399416012) (lf 10201194520)) (node (lf 6778298403) (lf 120960574963908) (lf 16980599019) (lf 14362001475))) (node (node (lf 13221568645) (lf 401449) (lf 123710025162911) (lf 3195205)) (node (lf 3422740499) (lf 401441) (lf 7584161893) (lf 3441021)) (node (lf 828750302635278472) (lf 7315628109) (lf 62129856946281) (lf 116559507521576)) (node (lf 125905424130181) (lf 122609976533143) (lf 1153060609606910140) (lf 15033172047))) (node (node (lf 22541666164741) (lf 12148170915) (lf 6913040483) (lf 3490133)) (node (lf 5704458261) (lf 14295867589) (lf 15906726115) (lf 12080701492)) (node (lf 10805829783) (lf 1827023) (lf 1007715) (lf 125356405981236)) (node (lf 127005875298467) (lf 1794139) (lf 3326211) (lf 123159664394326))) (node (node (lf 13691363460) (lf 103916265447573) (lf 59930430971941) (lf 3375461)) (node (lf 1237015) (lf 15637995717) (lf 7584194661) (lf 15033171975)) (node (lf 123156108132496) (lf 102157552558725185994768402) (lf 1126035161941164210) (lf 1523779)) (node (lf 97318121824393) (lf 68725987057755) (lf 3293455) (lf 97318121824393)))) (node (node (node (lf 1335443) (lf 7315267621) (lf 139103053717709) (lf 3391797)) (node (lf 5436219409) (lf 101717040857256) (lf 9076870068535266394278) (lf 3375481)) (node (lf 10330573015638421454856) (lf 1794255) (lf 62129856929895) (lf 123155503644696)) (node (lf 29139809902597) (lf 120960574849172) (lf 16846119099) (lf 15301640259))) (node (node (lf 13221798021) (lf 3288670225) (lf 12986944728738600517712) (lf 3227975)) (node (lf 10403111059) (lf 581699) (lf 132506789404901) (lf 3359103)) (node (lf 102815008776339) (lf 14832738501) (lf 13577312605488242360368) (lf 126455112319016)) (node (lf 1026919682161262724) (lf 1108003719927611542) (lf 1007727) (lf 15435874383))) (node (node (lf 92919001325701) (lf 12282388627) (lf 6913024035) (lf 3539287)) (node (lf 3556941829) (lf 14295801989) (lf 16040943787) (lf 1523847)) (node (lf 14966579351) (lf 12396716465226540220432) (lf 811059) (lf 1523894)) (node (lf 8486322024707362447494) (lf 104576584825608357357961242) (lf 3482023) (lf 138552827412566))) (node (node (lf 1302673) (lf 846777897163571348) (lf 13134568224772871192612) (lf 3359079)) (node (lf 87421443301523) (lf 114362498449544) (lf 8389501029) (lf 15435874311)) (node (lf 11208532131) (lf 14698602707) (lf 25233784920) (lf 14228602964)) (node (lf 128104984289445) (lf 8389369947) (lf 3277079) (lf 128104984289445)))) (node (node (node (lf 2483101701) (lf 11879702699) (lf 1826911) (lf 3522869)) (node (lf 11879587985) (lf 1126003273486450858) (lf 9076870067985174806694) (lf 3473785)) (node (lf 101715094462613) (lf 1925339) (lf 13503521126143666995278) (lf 138548666662936)) (node (lf 6778429477) (lf 12617996333166656897094) (lf 208915598884956) (lf 16107044931))) (node (node (lf 188423) (lf 132503030800529) (lf 12986944727638820388896) (lf 3342667)) (node (lf 1220629) (lf 1630403) (lf 132506789404841) (lf 3473791)) (node (lf 119857371898002) (lf 8707854109071898083468) (lf 141303419347153) (lf 12483723316)) (node (lf 1324114368157466630) (lf 48934106603545) (lf 141304224686305) (lf 16912449615))) (node (node (lf 10268844169) (lf 29140480991253) (lf 15772475619) (lf 3277151)) (node (lf 117108257235091) (lf 125908377182341) (lf 62129722712165) (lf 1597575)) (node (lf 270353) (lf 16175079633) (lf 2023651) (lf 1695926)) (node (lf 10920688686960707141640) (lf 14832853147) (lf 3178761) (lf 138553498501216))) (node (node (lf 1433735) (lf 101717107859607) (lf 1062977070778040516) (lf 3211631)) (node (lf 118208171548823) (lf 127557309071496) (lf 139104396091627) (lf 16912449543)) (node (lf 15235080355) (lf 1744981) (lf 25233784920) (lf 15436562534)) (node (lf 8560118005452542083208) (lf 6510321741) (lf 3195163) (lf 8560118005452542083208)))) (node (node (node (lf 4630814725) (lf 16040452267) (lf 6376087639) (lf 3473729)) (node (lf 1543675923) (lf 139100906021045) (lf 57731273498665) (lf 3219847)) (node (lf 6789122479188201341064) (lf 6241787981) (lf 131407411994799) (lf 11274838056)) (node (lf 125905424130211) (lf 12617996332616565440534) (lf 141304224653501) (lf 14227767375))) (node (node (lf 1237127) (lf 3557187619) (lf 1153045214564941984) (lf 3227987)) (node (lf 5704425491) (lf 55531042086981) (lf 15638241449) (lf 10201653272)) (node (lf 1279072873855795220) (lf 778319) (lf 8892402629997261095088) (lf 13893009460)) (node (lf 127005338443943) (lf 6510288981) (lf 3162371) (lf 125358553464916))) (node (node (lf 139277) (lf 1387137825643986964) (lf 59930430972003) (lf 3440993)) (node (lf 117110136316053) (lf 12027736546106338197510) (lf 7315742821) (lf 14227767303)) (node (lf 6509830161) (lf 1728595) (lf 2056403) (lf 15302312036)) (node (lf 97318121824421) (lf 14698569883) (lf 3162383) (lf 131956831289446))) (node (node (lf 927837191354318982) (lf 1107986675685277846) (lf 1062977070777794724) (lf 3375473)) (node (lf 6715326495144419672198) (lf 745551) (lf 139104396091597) (lf 12215058456)) (node (lf 1351717) (lf 12544182333624451366932) (lf 8389615723) (lf 1597519)) (node (lf 102816082649251) (lf 8389369941) (lf 3211559) (lf 102816082649251))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x131418c499f87a60f441d4499d838224ac388499b865e0cac17649998ad20b84228848d076220d62868834932f065c0c5872c932b0ad415b82ec93270d6422049918c921a3a351c6a30b31207602d881c931f015404e498d86920d0c2a1498b86c20e6a4c4c4ef09d61f6a4c3c4ad0ae12616228848c930712ec23b491d80a62472308c61104b525de2b987ff12ed26062be897f8d46165a479c6cf00fd184630888f30b2d25f62b6856692f7133c1034979834e11e24bbc8e7125116fe34e85bf000918a6346862890f7129c2b746958382016c0fc46938d261a5434145db8d1a176a325c87b06f5173621885cd0c9525d61d783b106de10a2415c82b06f9190e2b986910d4a190c06988a9125125ce1fc85968c6f18dc182497183620a124b7c207053925b626a85aa92d715641c347fd86d20e22351c6a30ffa15ca4b4c38b0aca09ca4b3c2710aca0e2a4b2c0cd0221258e02d82f292c31134227880691d715241be48a98aa20df2336c8eb06f917d6454866c8bab17542fa495f845a25422f0c5e100d525761e2822d12a5256e223848292b324942ba4957877e254a4aac34f00d618e434e85de92a705644a8c8590af1253e1b0857510f60df2301c60303b9204625784788c072044301494d81f60a0231ac6350609252e2af8555129303e41d74947836207624a2c04503b9250e1e0894182ba042a49fc0f904fd24f62ae84bf08f124ee07c828b04fd24e62598478926f03341bf4929925215ca49ac4c10a8924ce0dc827c926306c424348ff8abe23fa497c579021617ce34c86630be520262ae845310121692496c2d108f520960b08824925711442b482e10962124a494c7fb04b5249e2b5856d0f820ed43e548d188d6151c2ca48cf919e169c19788d0924b1fec12c4919880e2462491c0cd04c119263588648924302ac1eb8136923f1ffc2ca491d834e07da48dc149012e01fa48cc36b0719245e22882cd096211ea48ac1a705ae11ea489c4f70a3214ea488c4f70a75243e28c845709192436211836f0751242e1b58386921308d403f490789ea24162298476920703741c5490180a20b3c17948ff858e0e1a47ec0f905c20eba47dc44708d523e634f85c091ef12e417148f58afa1652479c6950d4d233e2d685a909ee13fc467414d829a0f7421448f186c20e62477c7c30b6e1ef2476c221043607e2475c6a70c8b1a5432248e98a2a16d2473c54b0b2d2396166847691c715b413f48e188aa11e246fc633060923760d2827091b721642b948d9877e15ca46bc1bd04f523562b0838891a70d4422148d18b0e233e2c48318919b0ee42b948cb8d5e1a8233fc1f902de07ea337c67f0cdd23260de807e918f08d40fc48c5833e07da461c7fb0ae123062288476917f135429f48bd89f611e245dc43b088605240b248b986620cbc2d2460f838207da2e5c2610b96183a45bc5130909173e33685710b9e1a5a45ac2e10ad20eba42cc8130551172e2e58858916715f427785949163035c457c36d071522b6451866910f122ae25086218c420aa2304c2150c121652454c6870d51229e166847a914b06e412682809147111c24e846c9143005444fc2b5056e0bca141c55b050522760dc824d04f5226e1a1834505e917f62ea85fc8c131aa434386088cd31ff433448998d02225e3528668912b06741364893848e09b2448c36b07110ca617a82f306520b622e6c5cd0cbd223e1fc814290d7158422a886b071522361da888b86c20dfa40ec2e105e91886310881d0ae12226166847e910f0b84249488587e60efc1c145f78d3e17da441c0d910d1220612480d504dd21fe348857090fb035c092487b90161a4243cc49d0ae11e163c2801490ef069423f487586ae0bd22bbc4a10aed21ce1da857290e312842b8486f8ac20e1a436c357088521ae06b801490d30db405a466b8d2a19aa3b4c7690d9e0052433c0df0249219625f828d034a07da431c5b50d5e196a430c14d026d19fe358867e90bf01ac18285e10d3e18ca42ec40b0711206e40d82a88cc3198c330485b88621a8c352865c90b3186c154485786d20eba42ac8190d01214e357867e90a3092406c826e909f08b415446718d2a19c2426c3b310970fcc0ac84308d5f1ac43574849848609fa423c58b0acd211634a869290871144259848e9083205c347483f8a2614b241ec41d086120ee34985cd0c3a20e6113883782a60aa241ac4170b6920ce1218831838209f2417c6b50d2a192a30bc5d50c2d20b61b483a89057174c30a482981ae0db41c4482787fe165a412c16300fd1a2634485528baf01ac02685df0d3a175a2f4c6310b9301ac2e485e890470fe421848218316096240fc19704b120762ea869a8c8f200c35345d38ba6191a40dc61b10331a9435148178d6219ba40ac007001e06b2409c69310231a5430e45c5800a01ac2e0869f0bc1170e00285c50b85203e343866c901b1754310480b8d4a190a404c405081a0c62403c005060a170c3468634900b102c2d248038b9a18421aec35d046e150a400c5950ae21ffe35187fd8d4a1a423fdc6910ff31a9430747f7896e07040fc47f582e2081c18ac315002910661f4841908611fce1dc83c50e191fc63dd83b90f791fbe3b084a10ec51fb616683868fd71d6c1dc875c8fd31f9c3ec84a10fb51f9e253849d0fbd1f963af84a70ec5) (q (ReplayFast.packedGroup 6 0x170a528c3ff1301293e25a8a4d8ad611640e3848e94971a4440c8826949313842ca4a47845e29160ad82a894870fec274859294830cec19f842e8307112c0c14a3f8f561e3c375885e92bf054c4af450f8a1e120a1cdc649073528f60ad85c69477115423e4813902615ca272c1dd02d6076a26bc1b703b50afe26b82bf09ca189a51cc7b90026002c008868c8dbb1e8436e48f78b12161c384800b11ed28de27d85a4944f089c51349d393a628d627d850114671ed4009800b002200524e9c7db0f5a13fc009800b13a528c63a584fb0e8d28be073827e945b05744a84a2b8e4218d20c1c18308d528a61e1883b0ae5289e0a9895091ef1c242c3858911ed28960bf81d89447076400b81da944300dc01a810e943f09cc13a82430525287619d83410a5d286e18f831d0705286615c82bb0acd285e19d833f086928561be832306fd284e00f85c10bfd2826504842094230ac4156837e93b315a425889d8941f1e9c2db87b2941b01240ad81109417194c2104a0986c60f241be4a07883a03b247cc8f901d928161a0833f0b69280e15882b30ced0afe26b8471057e189a4ffc72513fd280626a85a493ff002c00980110ca127f630081b693f7105c4fcc5130b69135e26b844908d527de073810a93070b244c149f5859212c423b49f388d6076422281b1091d27c62c384f90b551b7600586dc93df0a842d6410d806e00d408649e193c20eba4f6c18b0b9527ae118883693d3140427c89cf8e7e273a4f3c18d08d527963ab80130016004434349e3913214b24f0c0fd08520ea24efc0c712852776121826c93b7123424982210a4127661708451125612341108521039613140b78478905f16d4417839693af0564154483f912e1a0441f49d58b8e18bc16f48df8016237a4e9c0110cb127461b2837c939f004c008800b0d092736066825a9333091c34648f78026004434548df802600443b446dd80261b72419c7d109561caa3cec7230e3e17123ccc55f07111e5626c885e8f23035c07880ef023e235c02a807e8f1b0db41c347898d160ef43394785878a1bfa3c0c69d078a1a2a3bfc7f30f8e0ef4387475388a6159a39dc25304a20c4a390c23f0482170a382c33306620e32099c58f02660a6237ac72d09c61cc2077c25306da03bc09780b48ddb16642ca83ef080215fc31a46e187ae163c370825105351b862c783130266094c14d44918922155c24a413382660c4a36ec0110d491b5e15a838c8da715ac41940158dea005234ec6e90d391a3637c868c8d171afc34546878d961a1a342c6c70d091a9637087848ce71b9433946638de2198a32cc6ed0cb1194636186508d3f0d1447b43198dba0c62320c6db0c8118660198618856f010c15b42ab8daa0aaa171c34505c5193636e864c85bf0cf416f42dd867a0b7216fc2af05bd0b7615782dc86331b5c18c401380260c62005c00b063100460088318802b1e6400a469d8f1a0052346c79d00291a2e38280148d0f1d4c00a46858e760052339c7890029198e3ca80148cb31e4400a46518e420052326c781002919063bf80148c331b4c00a43138626005215bc2b700290aae155801485730ae400a43098612005215ac2b500290aee15d8014800b186400245f18c3217c22eec6190bb901ae32c806a86cf1a341b346018d1a18022f6c68d0bd918be346862e8c4f1a7c46f45c18d3e1702311c69f0c4d174634e85d08c0b188c302460b8c46182a2a9c6a50aa5008633180208c7f198c32645e78d0e1a122f1c6870ce5154e3458552879f19441e743678c7e0d9a2efc64106cd01ae2f3806a8ba3177c03545c78bc601aa010c5d1004100162e38004932b12c44cc4833850e20ca464c28b119125864c68994860b0d04182494f85662582467c3b5129d227e15a88ce90d70aec4354329913e0ca22ebc0350bad25961e1896490130aec40448fb893a23ea47bc2b711ed235e12588d690cb016c43241b7807206da0dac039036903ae01b80ea86cf0ac41b3434f86760d3a162c2ad0589145e1a0851688430cfc21042c3855a0b0a026c0350099012e01a804a85bf00ec16f42dd80760b721a6c33b069903b601b80ec92370d1c48d405d807a0172080c03f0201040e01f810281ff00fc07f41cf8082073a0e6c0410399072e02081ca83a301040e847f1934e1fc2214c34708510dd615c83748a430d24290442b868e10aa171c2b705c5148e1a4852292f7087c4bd414d868e05324e3c3470686271a4e5c513088e12124e4c56905c212324b1c2e112c517962f2806a91f3001447c85ea8c230ffc30845c18b8200124e3c43d0f51271625584ad0fb5270e14a827c9383153c23546b181f609fa344c357087519de35886888c67163414b4305860a145c319869f0ced263e1ab843c866b01544c78129066a00a403349bf882e0ea24dec3b507861c324ddc56d01fa09fa454c8a904b526e62cb89b78c8e0982336c66d0b2d25164a2812891e71db447949b580b604a24d9c5b51363107c42f461181a618424d7c0f7084e0eaa1d8c347068611021d5c3ab0ab20ec24d6c57d0b2d26ae2b482e1076119ee02281208bcb19ec2f249a9877e0f0c38749a7877e0ed43e349a187aa0f5c14c4995932a268216cc2b505b1269602282f48c970d841da864b0ae5268e07c83ac919309fc13e80f5119126862a185450666) (ReplayFast.packedGroup 6 0x18961dc87708b7f16fc31282c28bb31ffc47a451d8cd211aa22fc45f0ede1da43bb849d01a61b343b385710d36203430b85d504c2096c0bf81910312066c11e82410e421c743a785c10bb226cc28e870102a60444154808700991476366876b00b60a2c28e85c693670ed41e187710e0215b449d476988be1dbc06987690e3a12ac0c888c3918609823b4c45f0ede034c3b4870102a60f0c4948573047a1a6c3a785d5038215ac4fb82848ed3016c25c845f0ede034c45f87730ed2096c3fc8691125215c41da84a70ee21de41708874917f0efc1f9864288bf065c22f460f8516183a367c8450ae514760ab82a9044a08cc0fd84c10ef1117e57788c315de1fe4348845f0932127425387770ef2147438086cf0ee620761e285728d9f1b3c3b883bd0ae51b3e1ab876d05c22bdc2b482ed121a2b8a28ec4a70ef212743bb84ab0e3a12643fc86910c26203c30686af0eda1b3c36687670ed6016c40e88bf12122c1c3b9835714de0bd415e82e108de1dc426a85450a7e16dc286851d0ef601fc2be84ed09ba02044d94b078ff21a44466877105c229b43a748bf80b61d3c14580f5024d207624e8777160e12ac38e805b094e1de424e877709321db43678909103a0d5c5378825057a147445f846e903b1dcc0b3835b103a15ca583c16102921dcc2b983b90ee20b842b4882c960b05441544b038252051c0924aff851607040fc8129024a051c4844aef88be1db436786cd0ece0964130823d047e090406280cf0e9e16fc380862515de1264255849d094e1c743bb87790516070402d856b050207e407a890895df0ddc2b88691112e11b4548c46b064a0b0a540c437011e171a4f7c6010b8d244e3908b008ed308f43a78465838215ac145827c88bf111c3bb845f0972118c38e445f888e1ddc2a7844508be1dcc0ac84630e3a119434d8573077e0ee41e2876f0ee21c042b482e10926215c48081bb01e61da2232c80d0c2e0aa412d8259044a03140bf870100b607ec145874e88c7153c2558191124a15c222fc4630ef20d5c22f446388c6153c36687670ed6129c2b8869b0d2e185c2f38aff04b2119429882330b8d117e22f877b088e1ddc3b685b7150227bc48988de93df117c3bd85b704aa13fc20689ee9503117c3bd84050b1216dc12a82a10b51118e1a5845f0ef6111c3bb854f04aa118c24c84ab094e118438e877904b21fe43488573103a1dcc2db82a115221dc41da8a8095231db42b482e115ee0bb448682f511be016c02c832f117520761dc83c50ee2207438044638a9e15c4548869a88bf151c581859508be118c5774b038a9e1ab43538617108a0964230857095df153c2b8869b0d22185c44b881904b211945774b01817a096a57fc54f0896096c05e80cf0b852bf612c854f08d92bee0c485c295f312bc4604af78a32115c4e44af58a32115c2474a59895a29640e0871c95e707841784a8195021dba52cc4a714b12bc604380890a612bbe56b859495db0b845364aeb894a15c2574c34b0a852b9e3348574949315fc5244ae5848e09243b44ae3858e237a065c0bb01961702570c54b0b292b7e2ac838a95bb16042cb4adb8b2e165419383e70c692b661178aa895af151c2344ad587ca0e22569c26104b2032439048a993820962415c0cd10561ab435386170c8a22a2415c0cd11ce165c4e6854910552b4626e8634959f0f944d64acd8cd61a9c47a4acb859a245c1c7817f159302dc1304ac7857a0e32562c4d915891e563ca885f158b15fc2ca45118a22217a42dc85b0b2d208e30b825882ab05544114ac389ba23d2545ca8b0cb92b061b487ec957f13ac2cc409f813e03aa4adc49b0a26256a4e5c49b13952af6166838e95772af455d825a957b02e42e24abb8e42171a55cc3f913592ade2898854956b09342b581c705092ace2d485350b5503fe1d783a9029e02a407f4ab1875e25d42b289ba955f037c1c4458584660aa22c1c5830b092ab61b08396955708f413e4aa982be0aa2553c369070d226644c84688b0b161442f4aa588ae159a551c0dd0716009c0924aa1880e0e2254fc2cf070d2a7616789028c07089c3014a9b8a8a14ec10d85229533089c1544a97818a0982337c66f0a5d2a56273852c951b0dac3f64a8b90160df2337c66f09052a063b68a8b09ee13fc5408a8d11bd2a4e2a48a629523185c40f4a8f829210aa546c5890b512a2e2d385ad0b0e2a02544c247050e24ca540c76d080e2a0244fc4fb0b4e227c2ae847694f70cbc23f496784e2259c124824714f52a1e22884928c07180c1544a85859a0e2a541c56507112a0620788de94ff0e3423a85aa94fb12f445e4a7b85ae0ad219bc353066d29de10e8a7694f3007c49b425d8336097253bc175040d242611b890894eb0af41774a73901a27aa2f4c5e905b929c60a380fe94df0d5c17b40c39186096a023c04701860442536c56d01f2215a535c20302f929a6126824f0569299e07485c48c4700641e283bf00960b0c31185d894cb0b3423d85610715206e40d859894bf16d4429852a90ab23d442a852c8d53297c277880f0d521652531c41d0b6929862ca88550a55297e27789e6839708840e5486390c610ba445c0fb06e222d21dbc3b71115297648f857294b70efc1f8897e906f1ab4406883694b324ac3ba4a578f9a24ac3ef4a55836209f2529c6350896))) (q (q (ReplayFast.packedGroup 6 0x1eb425e82388a6b2d8c2b8447587f226020f2c345068e0ef41e181e482f30c3c26a8475093205e451a8b770f7105e623a81790f6a1eb426a84b5031a14d223ac17908ea1eb425584d5031a089c0bd85710f621a6c3178605128d11d60bc84d5068a0c3c1a48a350f7215f448f87570f6215ac4c241e58f4a1e842b6882c82f31c943da817903ca1354187831108ea1ee44e9859f0bb1226e02d889a8bb31d5c0e08b850a6b05ec3d844758a6a135418883070b2214242ec84748c9b08ac42f4475868a0d0c44d805b0e1215cc1e18b8083d310b42dd41e58f6a05e40f287ad097a26340f3889a83cb079426a8311060e117428484750c9a1cfa0f2c1e903ca2632326c19702f61ec40e0875688eb13044c681df0c9a11d41a2807d0692158c1218247091a0742326c1df0ab611d6136829f0ed911ce0a983bd11b505e63da8311060e05e43dc8509170e069c0cf864d08e612f45c586a7171221140f584749717135447a4b898d4e21145c58757129a1e925c3c311060e14243dc8b8d097a13541a283470bb22e2c3d283a9113615845c34475868a0d0c5c4847505d92e362ab84bd09aa0d141a185d905da226c23a8b8697170d141a18573076a2e063d082cd05d905e63da8b8b0f6205e4187831113a62e043b64b8582fe065c39f828713b92e0626a8b810b16082439f8245052d2e0626a829f0e7e08260cb817b893a2e120bcc7b5061e01f4188817b13a608241038a7702f213545c08725031a2e3c3178b8c971f1c940c684d5096a2e363d8872511f6225c3488aea97032e043d88b8b896e18ba5c2c5cf11f52e06007858b09aa12742b88691112e23ec0cb873f053e0a64187807b026d05ee26a87b500fa0c4418387b91702081c284817102f62e1439284bd11ea1a9c4228b8711352e260fa8b878ae6229c02d87a107861c225c2c57d123d2e0e0ac83f910352e063da8311060e1ec42848311095e29dc317491f923e2baa4f1c22d09ce2cf424d89e295272714398483f8e8e12ac38c480f907e2a4a309c6131006203c35388d096ff15ac0e38ab5022e09f25bec72709561efa5bdc6a70a9e19ac2354b79843614824fec9fd0b8d2dde2ec85709643144c5904b758e9608c438c4b738e1e2dc606281530b952dbe2d383330b51239e3fc881911ce096a5b6c24504dd2dae203840f13c92da6154826104b208bc5b3c5c713a3033c39040bb8176274228ec5790a3a1a425b2c4bb0c7d2d8e3ff88b296c306543904b5f834209ca28ec80b103214725aec4f508f11e16265863287e31e143a7858b0eca16342c789e513020f941f888ff0eb11e16082878496b717942f780ec96b313b41fa85988303063c0c085c296af13f427a8a38967f111c57389e68f230024071463f8ac211da1d9c3b30c7d0036006879091fb15b447e4133801a04ca42ec36910b929ae22d8a6a8c5f0d141a484908a170fc42be85970d421abc53183b30c920d8420e83970d4e19141bd86ab0cc223c41a08037086210bc04685c70c5e0b7c18e85d10c72144c1a745038a060c34285479584661e5241ac56910692a0650b8a8095ff12dc57f451186821442533c03714cd26c619f89b08f230a2c3c84b2b8ac22cfa2dfc2ad0b7d27862b689e08f3b1b043ce428389660a0a592c4bf16552be625f8b24929315b44a4481188a22042535c25114d527d622889f4930713f44c14af7876a23c24a6c56d12992b9625a8af694a713ec57c4a3589f228d246fc76d11bd03be06b80ee8d3f16345294631848a2b92287c0430d3d0b8e02182e285bb0d8c1b280050c6218dc16e850e96ab0f442154b5381b62d460d18270969f2c0c0814b4d812a01725a5c4fb11c92d2614f85a884a713542cc413384a6003c0038132968f07042b58a86923b12fc48e4b45859a241625f8904950f12cc5434b4389f2169a5a0c24b037a09f259fc387071200b405482ba967b065c2738a92967711640dd848e95b72b0c56d46718ce21c5a59cc57d0b692cde1b68b350aca09c259ac19d03460ae2599c03f00820a02598c17f04e12cbe0f9802503f124ce1268932965b0db4054838c899f133c14e4b2b80a60b441784b2983820a02080c4eb11e902be0578100964f09f440b81b11625154e11e8552906b0b844e4883507512c960298b23834e07ea545c15907e62a2a44ac24711292c862718854963f162c122829f053122f60d288bc92e720644b94b178ce21aca31fca550c7d2b362718acd162d18fe517863e963b0b042eb4b1b85c20bca58cc389070e036415a4b1789c62a4a58ac8b30e212a4e223849b08d52a2e54584308ceb13142914671903222ca31fc41d0a262c4c33a86710c7e1ad454983989627111c24d8484829701640fd410182960402588c24d038e0a02587c1230046049a12fc9c104bd0b6601382d8961b1c9c39583b30e512c2e12682b69613003c00381aa960f034c062870a95df06bc0fb4ae3883a216e0ac857d07f2216a4a6c24f12990a0e22881a7033e0adc249427b850609ea56ec5490b6912562b484b905c21252529c58b0b1e28e2449c1a1112523ae1b980ab07c515d6008800b01c5147647585928837153c28e857487d30fa420d8430889311245294ad187f203141e2897693ef0fbc56e49b384c2096405e80cf0a9608fc47385c30b2a0fbc2008ad08ed3065c2778ae104b1) (ReplayFast.packedGroup 6 0xffc3364bff8a161d325fec24b04fd2fee23a87c497f30abc1588787083a0e5a5fbc5ab0b5213ec2de4bf5806e00ec1ce4957844e255a5f9c743117e1eea5d8c22b055100f601e8bb097e313ec25d847897df1a6c5f6c80d17992fae39b8be9917e1dba5f3c685117e1a925f2c4ab0add2f8e2be85950b2e2f861938bdf93ee292454c863702ae17225eec93f17b70a7c3b94bd995721cca187c4750f9e0c3c3e24b338512090c599829f0b1624fc06a80db14312f5e34d861715552f5620e81c10ad616d4286827d0ac6143a555c28b038215ac02d84b90c1e05fc555825897a708bc2e340eb82ae171a05ec18113a1029e12080bd1251027e04f80eb014e24a25e8c41d1559275619e89d4979f00dc01d898b0dc527464e88258979b089c4eb4b118ad62c4252dc57d14b52de6249849108ae2de2545ca8b0f912f2e3948727151710745454305860a16d25e4c617112e2bf2545c361151527b611389ec8cdb034c2be86110aa219b25e3c56b03920a123abc24f06e203ec3ab80b4954b161c5524bb588b22ed25e2c0d901c228625d4c0f914da2a8c15b491d838224745d44a8b81a62a2a5e1c40f1773002c0098bb8978323f444584b112560dbc02081c7146a0ae4168863e977f00e44fe490385ae240a5dec3e512e92eee02b8128977300443454bb78016004400986588fef1eb43fb4bb5838e124a462c1b911892ece3a982d29763015c03f49718516070413d41d792e2075a287c4970a1e123a5d7c4f908f92cbe2b181c109262cbc5854bad8966114448a8ba90acd06be0d781f49757103c5c64ba983822c2c5434ba788a20b34472891909f214045cc4ba5837a01fa443c2d308f501ee03d88869617093c5854ba380e60e2a5ccc00b0022004c3394b8d8022002c009869c865b002c0d542f19256010417084b108a20dbc1b882b90dba0b444fa832d08f6009417842d385ae0b4c590c3191637004400982b495ff0044009800b0cc5242616684510962294c47287cd146a0da44844ab1859e0ad2309c61304b1271e2058ac0937f02a40714921846224824bac2cf071d250e1258566924312b44a84909880e1fb2464c03f00860eba44fc03f008209ea44dc1b104f5209615a8386904315841c2847c8aeb0b844df407380e615d2404c07315611ee60398afe8f6301cc44f47ad80e62422005c073001500460398010801b01cc006401380e6004a3d4c07311911e9603989748f4301cc404477d80e6209203fc07300fd1db602982cb16351d5e0a683ac8e7f01cc4d0801100160c6450c470988de0af41c746d9819a250a34fc8030d4e22ca1a2c095013607e21a1c3db0acd0ce603d82e110ae09dc249431f8c2e2082188c4b506ae0bb2183c92b04ee26aa0b6c431063e10d203dc4590ac20b8445a882d13c200fc1e88b2a80e70c1c3d0816d00e601ec25084a70f621eb41a288730f4901ee18387a102da01ec38483c30add01ee0b6807b00e6226c25f8ba10f590c1e0b683390ae105b60b6873f06861d5c5cc87b900e6149403d8311060e0a1c121876d0d3e0a7c2d5826d034a14121a1c16d0e7e1db45cc87b9053e0c1c34f892082db01cc34d880d17321ee40b6834308161ea42e2c159109d0d0e039869b101a08b4154815102b2271a19cc0730942129c3d883430f5905b634d87a10c2e2034039877d0db20ce411680d30552096c130815702da09040ca85c4927715b4125893a95e706c4317c0e704f50d260d18b8c868b01ec1a283490ad21144259848c868701ec259862f068a0d0c1668af3122d1c9624d8b2080f701ec3924ba1894e15c25cfc4a10a261ed611687b497331d5c5cf87b100e62e6447a86a7108a21c25cfc07300f61c941a281c10ad62a1c31787ad09322d9a5cec4eb10012e6e27484010b312d9e2718b7680f72d9c03d8b9989d601ca5b3c07300f629ce2568b76861f1074478407b8f7201ec3ab420794e61a6a03ec0df127d01ee188830f060e237c2c5824b16ce0a5c14c8311061e01f403d8137001e081a4e8c9d104c12d9e188830f060e237c0398231095a1df436c8339053e1cfc0c585710d36203430b82a904c220840ab8b66972f0da406f838a972b15244fc4b93834206a45c8c36d05712e3e1b0841d15152e3606d827490ab062c5b847b589d621521a3c447093e1aa20f2c0e7073905e60d28a7c80e701cc3848349068605e43da83470a7e08940f28b8982a6236a0f2c1e50ead01ce1a3807311361c925c3c8450ae12e16121828904e101ce03981790f6a0d0c1a4853f00fa074c11c49738ae625cc348498d8316098249fc243051209ba1d8c56d127d0d1e1a387b9131a0d0c0bc83490f6a16dc2a08225093215c434d880d055205441d8498d893215c44c6869a9243091403e807b06220a5c14c8207124205c41394b81844e254a4c6c7a9068e1ee43da898d0e7e20340ac830f00fa0c4418382a9044e1c9446f87570b160a7c1228297050e22541034aa9853e09ba4c6c7a909321df436c83390ae21a6c348880d0c2e225c25d87ad032e0964130854f08da007439085c70bb308ac55443478bb215f43da8499068e1c9425e87ad130b13bc4004347893215c42be86911032165c1f287a9044e15c434d880d06860d1c15481510879251e0af85c88bb310b42c881790f6a0d0c1a485bb0a82126403e80730a6a)) (q (ReplayFast.packedGroup 6 0x212e34d81d710962f843a0484b8fe2305c5f945ef981a1f020ebc11700860e442b680f903ae037406b885706d2252415b85ef16fe1dda2f7c84708b211543a487d9185e12ac244c69b0ae1075e021848903ae2faa244c8d918061f020ebc39100861a6c0eb8c2f0e81075e07c80431096303208bc11703ae090c14483b10e5210741dc8bd104860a24554871c83af045c38c81d70e52233434c86610d3620343478649077210743608723020a12240ac843508620aa404783e50bca0e242f7835f181d122608b81d70e520ee45e5871883af045c021872f03ae2364576872683af045c021872f0d22206438e8bd90e3222fc2448726822f2fbc0eb8117119a1dc208bcbef11b2010c1c880f9022e15c42568aed05e312642b68b7d0f8622d41708ae5176a0bc2601c571095a30ca0ebc24b03ae0a2455483b117de05644668ae995d22ff219cc7f10ae5075e0218bef03ae1d2446c874115da23343a141d7849622fc46685710ae6045c19c81d718052e9e3568ab8867312ac24c8ba70ad612b424c824b07620ce4619cbc116f930c633d869a831f1a4440c818f15721d32425c6990cc20efc4258417135530be30b880d117e252c5f084890f461b8c3c38956891315ac12580f9050a215c1b48489108d2f8630b880d0f3e1b7c3c189569297185c40686ef0f261ebc4ab414d85c2252c0a641d7876212642b5833901f215ac3e28b7d03ae15f435d8994974f1fc45d387c8822f1f2c2b983bf022e1f020a6c0f9049626ac0a6829883af181440681d68087010c3b9804317c202dc39584a5185e1d1414480df0f7a30c446783b507ca0ffc3eb858b053e2fdc2d587d109aa2cfa618c24b07621f1a5f0c7730e561294373878b0f4e092c617874505122aa43eb857d0ae21a6c348880d103220045f089ac985f1b9c3c587a717a72bac580c69b131b203430b8957883202f605e8241160110660758bd3055106060b6841910bd05de2b680f910120ec46178124808726344ab804302ee02dc06f80dd18621dc41dc871d03021cda618c56d01f2252413f4177931a255c08b8176985b163c2b34c2b859a12ec1764c05883a0ee442d4c0397fa05645744bfd95721f3a0c7c69110321a6c30b880d031d2636021824b0762244c391871f0d8223a43944957931a255c3b7498d8902010c5fe898d0fe2300c3938c2b180a1d02601c04317fa1fc44c680b712262e3c3944bfd8ada03e45fe4be9853e09b24c6c04317d226345f5824307621dbc3bd850b0ee1263612583b10fe2300c3cf86df0f061eec4c687c49807092c1d88573182e296c3e74be980862fa4616848117d6090c1d887f112ae300c39349578e3a12944ab4c2d84962aa43a083b10fe2092c1d887190e862bac60bc41d182d2fa66168be8985f01445854c2d8086092c1d88c2b84aa22fc5f98c298f3e1b7c3c188e895d31ab433dc80d1531075611f81b3864a16fa021c289008606cc39b81d50e3906ce021828903661cda08bc0f9022d06ce02181b301f205da0d9c0430cf61c720bbc76b0d9a1d9c4748770822f15b442b8369075a0e241c583d105d210a40a48120808706cc1448ae90e321d04021811701ba035c34281770e9a309e5758b698d22206455c41778e7a1ce4362817711d21d0a0bbc58b049615b41b481770acd2ba612581b312261c8c38f86c10e4e010c05b811701ba035c32888e90e5215b41b48177108e1ccc1fc88e70d220a1443c857102de1cb42ddc499114d05de0bb8284808706cc48987270d821c7c391815911d21ca42b680f906d2010c1d685bb0e66105c2be83f915721a8435686a70d561abc40688450cc22ce44fc82a90ae210cc2868731044a126457440438496162c02148e982b210741dc88cd11b61a3c34c86af0cc210d40b6841911d1010e2b6875710ae0da40218389075a159c1c582c7059e0f4415d845b13fd263620e83b9119a2604347869b0d320fd41f386af101a198459c851510be057c154822f811e10d20eacaeb0d36185c05b898c83032bac34d861704c21a3c3578817094a24a42a5854f048228144a9822f03aa121c01d82af0302171a489cbef15d519ee575869b0c0a2034252867a831f0564154822f15721edc3cd86f716d2171c0c78913017919ee113818b153219ec0ee41d7844e062c54c81d70cf7054433d4c25917e1c620d9c3bf0366107460b857283670a241bb8bf3051215b407c88bf0d8a1ce439e8719094a15cc34786910d32205c405866102b20fcc42583e9086e105c1d683ab06be0b6c1be837b017e034418e894f090e120c0d98515100d308e1a58436929315945858948936326c44fc4a8b8e8e2a2c3df4c21833a068c34e4c1f851622722ffc5c10bfe06d260dcc1b04e130760ce81a30d49306e0ce81a30ce530663308698982f1a64330884a9137192440b83970a9a226c2434c15832a170a609c22b0b8d23a6047858311d2217a608c16d142e1b8c2c185c907d216d428a8636981f027c1cc46d785721b5a5ffca5b0fc128c61bb8bf3117e2ffa4c8c9910ae519761bb8bf306c2107460688bf0aae0fcc218865d0cbe202c422837b0ade15dc15e8499093a1d1c5188476974b227c5d2827a981b22fc3a44c0b8352068434e4c0987fe26b25e8c85b0e6517360ac83f30b9a2f42603c4750f9d301606f8c038f8230062528b808cdb) (ReplayFast.packedGroup 6 0x5dc08b88a5061d17be34c86611099155606a80f1024914a614587ad01ea09fa0f2c0430516079437487450a5207042aa8bd70ae209ec07880f505061fdc3ea84a70fa117a60cb82608aab07042b5828b009e155407889330d3915562b58b110502093c34e452983ca1f4c3a286e900860a2c29485ef0bd20b8c02d89a70fa212742b88691112e15522f7c7f112761dca294c7d30dd21b9c3c587a700860a2c2b98691112e14a43de85e905c6016c4d387d10aab17bc07880f50aaa2cf43ea484b972a0e622f7c05b0516049443e80dd183e1a722f4c28b0ada03e40bb8369114a035c5d445298ae61a44405869b0c2e034c49482610aa20dfc00f872101d6304c46d41e5808617a40f2804310960b8c2f7852907721f2c5fe805b134e1a9c3e48825908a21e2294c05b180e107442d85730d1e19245fa86990cc21a6c30b86af0bde0a2c41280e701ea0e641ce85510a920cf412d8a63016e04a40a8816711b610d40b680810a522552412c28b024a049c05b80dd01ae0544412485b90b61d32412c57312521a6411e86610862227c13f889d07ca156441245ef94621fc42f787409097010c145856d1095278e43e80dd056d17be45f8bfa83cb17bc0f24283838215ac25982830c1d17be02185e98bd2278c1dc85ee93c707042b5828b0ee21976125827c8bdf1074021828b0bd207042b9868f0c921abc5ea85490c5e0e622f4c0f912e1155602d865c84f3144c4f141e58bde17a42b682e30aaa010c13c841d077207943a48447093a056402d856f0d221a6444b8661086a10c41a583e505ea0bbc26082bd0b7a280423441e587721074466868f0d361a6432486170cc22fe45fa81e50f5e056421a88db011e23a62e3819713a1079620e83b9119a1a3c3248bf50516127447481e48cbb13043d68901159109e651785ef0bd215b42ac804305161f2c24e81590ae21a6c40682a9044a016c32e827903f2130411687cc8cbb0a2c551865c945f17bc2f4856d00860a2c517494b80b6269a2f7c5e90ada0b8c02185ef00b6252c4d3c2cd097e0bca32ec28b024a227406b86728bdf17a42b682e300860a2c5f985ef0fe22a2c02d84bf05e623141688be701e2049c0a8865d185120263ec84bf05e6231416886628bd3010c145880900b6269c17185e90e921d0c24e841d077205642b7868f0d32198439b843504960d2c19c82f5156313043a545e980860a2c40489a7145e227c2f4418f8982063a2f4c2e300b60a2c2f487cb179610741dc815908be1a641258661086a0d2c499827f05de03c455845e98516111c24e88790d1e205c55a83b90f461b8c22f824b04fa1ea40d880810bd2121a55ac8790d1e192424e844705162fe455a841d03ca2fd44744ac98cfe228255ac68f0c922fe434c86610d5e205c14581590ee2092c13e87a90362020424285b3182128be5f9841d0bde1fc424e88cd0d1e19240f28bf517f223a619e88e8908321042b749a780860a2c425c0f900b609ec0d88809114a212c08b82db0bde111c24e85711082121a404c0430516227c40482e31236252e3ec87ab0dd61e3c47487c89237016c14584bf118a0bcc16888a114d222be078827e9013016c14580f9114a2024425889b8e8e22fc3df484b81f20da443e8ba890130a2c44f828b00b603e4093827f04f615944a481bd075a246c57c47a587fe263435689ac83cb19240f2889a8cdb0d7c1cb43ab8fba1eac375878f02990ce62898b26831f0d6c17a411781f22022021c043022e1f4c395833904860a240c780df04e20eac3eb866d0ae220cc0d081a9059a22bc34e466d8dce1e2c3d3869b0d22203440c8be28757037c5ee418f85361ef43f8818f14a21f5a0c7c18f0ee50ce608b872b00861f4c3a2884b0fae0eac3de8339130e15c43ea84991066114448b82cd11ca260c0bf84d509ea23d45c686ad06d6185c564838a875715ac374866d134e222c17088fd01f21e941d58149156a0ae40288121016e00b417983ff0932239c43f484b822e1d1439580430fa6212c19c8571093220cc256845116961f52425c1170e56010c3e987bd109615cc2b889a7106612b45e0484b8e8a0ce639586e70f161e9c580430f81b60ada14dc28903af090c1d8418f8512090c2b58b33053e162c136800f001211640b881d70ace0a6c1ef8374829b2ae44c686ac822f010c08b80b7029a1cbc0c7828901aa036c06f81d70e4e1ca45868b8e831f0534021872f022e063c39380dd01ae1944178c24d16fd063e612814d822e010c0c782430512035406d80df029a0bc42b581d706721fc43478649145e0c3a178cbff0f8105360a68bef11b21dba0ebc56b01f2202458882b6829b0a2414f8bef11b21a943e08893029a2df43f88b80831f045c02181d715d2063c46c88cd0ae615c425682f101ba1dc44a4884b12961d22574c24b031e236446685730ae212b4178884b0e922bb43a1484b82b2212c574894b81ae03742b680f910ae2dfc15b484b8fc2252c5d342f18fe21f0407c82f083af010c0eb8bd110961a6c40686170e6e1dac366876712ad212e0eb804310962f4619c8bcb119a15c425584ad12121f225e5c8cd0f95212e0eb811700861a3c34d86990c92203430b86611096037406b8bcb17a2092c5bf868497a3203430b8c2f083a0ee45fa8bf902b2285c4ab4bcb8dde1e4c3d789570e91)))) (q (q (ReplayFast.packedGroup 6 0x9145f4404d86ee0132218c03716b50f061b880fb0759013602185eb00362ccc218804d14b60f043b285730d3617544428c170f9d221614382430ada09fc07389de8eaf232c2c944318086006c026843114b61cca218c22702ba0f0446d404d94b61c5a00dc04d00362f6c0268757008626a42b9869b101a006c0a98773048a2a643958b1f0eba0a1c2f7826d015630821f9c1a3033a0052076c2e10eb501361f9804c8177090c143826e809b1d5c0ae804d078202ec11588da817705741e088d90d32198450b869110161a6c2ea80bb086210742e385ed01da277a2f9c4fb097a14fa026c3c1144217cc46c401b95c61d5c2f5874502ba0f0440e869b0d221a642ea85fd1016198446d80c707e622140a1822d00360132574c21f0a452b8e3ab85eb0e8a2364348880b0d3617540ae83c10e7a1b1406383f3141a2e3c08580bb16b51d5e02185eb0dfa1d5c37d8ae30dfe1c041218287053e2c7c13680ab14352b8e02186fb0dfa1bfc38082870bdd286e0ce81a30d151d5e021870f11b22fbc38745dd8ada1d5a044c6ff0e02092c2c5829f163e169c2d48b6f07ae1e145dc404d878210dc088808914360d3c02685dd0c791936524864c86cf1c841b3867694571fe4473825b07d628aa56ac629058524de4e68b6112451b662b581c1108517ae02185eb0e1e1e9c3c586e70f7a03344d485730d361a4430b85d5101624a41308551126e007c390815311b6044404385c68bd7010c55185730d361a4434c86170baa202c33086d9056222fc385879f02ba236c2f580c51252044411f8a07810e005c55d45eb82ba09641308ad3047e090406485c70b82021c04585eb140e043a158c2b1055a1e0c49b87028db300dc36f86d90d792a8e1e289a90e1518be2af858f0b1a18ba550c0db035209d2500c2cd1402245a4b4c2cd12d228065c9838a92f3037443542a38d66206456a89ac8087010c151875c9207092406a82709193114c5d747eb88a613e44bc469f8d3e207a2bac36b15410a8e588814d00861fac2ba8a01051a037c4648ae9054605da464c369071609d41378851112a068c2ad88c9056915d63f580431402010c39a8b1100861fac0a683690d961d941fc815915721ab435386ab101a185c4228661055215c424c85750ebe2a14166890301ae21ac571847a8aeb05643aa87510d9223a443c808f0ec210cc2b485748fd71fac0a6804315ed05de146805b02ed1fae02187eb0e6922f625b88bc8fd72c440a6804315461d6c3f5841d119a1a6c34c866102b22d2c21880dd17792a8e1b48159153a1d3c5a5869b0ae2126459e80d70d0e2dfc3af849d15461d825bfcae308aa229a5a5c6cb0eaa1d44364880d0c2e0aa4115822d0b8e23a43b189d10ebe05fc53e82cd10d52cf61b4838b07120b345b587e50ebe2b9443c8760950310dc540808f13a217942fd812d041a0502588cb1100861d62151c24505452c46588804314b61d92599ca5b0e992c9e0278124917b114445e4b13834609d2571c1a715c52c460218759029a22fc586c73515ef2aa43a74ae9851a0354079805b02492aa6146829f048a22545548b5301aa1a1a571c19f0d0d2b26390818504b10536021814d0eb92ad6580857294eb116c53a4aa38ad22a2a501c79b0afa280a545c45914eb09444234a018eca1d6c3f58ae2829b0534021871b00861d6c5f788cc87671a9c2558b86829b010c38d8043076605341b4873502b228043af8a31895621f2500c0df15090536021871b029a010c36487510eaa1d6c58088cc829b010c500814d0e3528be2558570829b1b243a88755029a1d92500c0430e36010c36487510eaa263434d8aeb0ae21d8425587f10ebd2556168847e861f144c187491b89ee1b721d9c04307661c6a43ecc310ae10ece02181590eb230c446c419383260eca42dc1db1446012a426c1a10352198a3f8c2e10ad212c422889d90a522fc2374c40717550ce60d083388c5f0b4c1c645ef848a2aa2294c493091a05bc0e5450b82fe11b2117c245108d022e045822e87670b04236438383520684328433983521a1a194c22d11b507961a58a74822f090c145805b0aaa05da021c04300b607941218043051615540bb86d3022d05de06f812504e22d4c01f819d166a0ad41c5411780860a2c0f285550486045c2b682e316a60b7424c84c1097e05dc34e87d50fa21f4c61081b90a261fc40f88577044a1a5c2f38a9482ef0b8c145824316a60b7425f84c1093205dc1dc83390ade0ca43e04339883a0a2c2aa856f0d1e192435783290f861a9442581b90c5d0ca634c8661083a213216ec28b0aaa0bcc194828b10ca231416880410569045e021828b03ca155444f811705c6246c16e83390fa21f543e98c210942144c3f8856f0d1e1a5c40b85e7162606c40f8822515290ce6171828b0aaa05dc20e83b9067220243e087df0bde21ea19cc41d04860a2c1c183b30f8615dc19c868e87671074121828b07661fa42b7868f0c922bdc28580e70ef21f8c4528b328707090c14587db0fd2144c2bb827d0d1e06c4187c8170d5e12142a389f885bb246c121828b098214a419481a303f505de171828b0aaa090c3d186e30f0e1f2c3dd87c90fe2111c24e8c1b0ade02dc06d868f0d221a640ac83f3065219cc40b880b0cc20e0c260816906fa10dc18e82c105ba1f3208bc28b01f2) (q (ReplayFast.packedGroup 6 0x18040ab844f00050d8e1b183ed079d148e2c88ae30bd5113e38386bd0ba218e4118801b085a107e28983fb8a5a14bc190834c836f08cc086c157055103a64e88a1d04b5000e26b804b000606dc51140858a920212040c10d0fc60fac04087b70f361bdc074439589aa14b2074c0cd078615cc34d85d50c2e20340a989651252248c00b852281030434040874c810b28542c14081810a04343f1808107d5032e0a980c7021502061e185730d22202c34786af102e19243db86f703a6006c216877b0eca221412288310fc2144c250808107f616d420f8361078615cc348880b0d361754347881702a6031c446892f0222285407483950032253c241408190621f8428988170df21edc3cd86f70f9e15b44dd8b4104fa01fc0d88081090a0c3c2f285e1089e195c0658a088a4f016c49582e105ea06fc4d7804c87d7021408687e30e2e1e6c37b81d306ee1dec3b2824b12760a2c3e78831076a21cc3f0868f0d2e128432488170d5e179c1f5874d07260fee28985470b621214579884a872721cc348880b0d36185c34786af102e128428985b501a60e4a1f5c24b051620c43f0851312760b8c116850b0a5e1f741a58b2516950436604810d010a1a9c422857307860ed438a82b10f990b7e5b089d085631de449d8762821b20dc2be837705be041406683c3125220ac2b9855107f61a3c34d86910d5e185c2ea880b10322814491810d05620dfc562801f14550b7e2be8827010a20dc16f86ff0afa1a8435386af108a15c443984990fca1fbc3ad89631256265416881bb01e61a1a16fc9ef11ea138c37a82df0e021ddc3ba828b0ad6247441842df93de1bd44d683eb11ea138c562857d1486006c216824b13b215cc34786490d5e281450986370c4e23c42f8862d0ca6149c04f82df0b6a262c2104a138e0611943c948f18afa27bc47a84e30dea27642b9868f0d5e281432489f90d2e179c34d880d049626b41f58ac5148618dc3ca885f0be20aa4046809f0a5e14342d988f10db20a2c49d88310f951b6638986d90e2127be35686a70c2e21142b885730942129c4ec820715561dda291c23f0a450e4e1b0825b04c2153c11f8241090612141c981b514260dfa41bc83713dd29e62b5827c94c31ab4525c80d109d27e635e8bcf12761b324f7c0850afa294441383b50d421a9c35788450ae2126425084a713de1ddc3a78a590ee127be1da89d90ec21d7c37f86cb0e6a1d6c2b482e108a224ac4ca8245051a03cc4ed8b5303760c524ecc3b506ee092c4938207051624ec13e899d83821f2a103c713133a26f2042c085040e1ccc37b879b0f6e1f8c4e5c4ad09472c042b84207810a081c3d987970e621bcc3d2420789461b0438f8723040e03341e18929105615cc2a883fb0d361a444f78617101629e4491420789461bec38d86f50e5e081c253872d0afa294441383b50d421abc394872581f2265237ac57d0942272a251c4ad040f13ac5bb40858dea1ccc3f18085095a081c2b840858dea1ccc3f1874d09461c5c25685710d361814406868f0c9208c43f086f70ef61d9412282890ad609fc13e82a901ce03e40d887cf03b60ed44c5808513a91bd625186f50e961f7c39287150ef21d8c12282890ad609fc07c8a51076a1f324e5ca4b0ae11bd639284a313961c6437d872f0dea29441da87290536276237ac57d0e5a1bd42538800939715f452589868e4b0f0c52844a38b72006c39287330dee1e6c3db87e3094608c457585130d1e1a6c34b86af101a179c297852d06960c8454c815702a2160c4fc841708811c962be8b9f0e491ed625087b48e4b1cc42c2ca4b15d5148e3908abb147a16120b5c49b0a26138c2be88f5159a1c9453086a104660cec40b89cb007205ac2914837845a20dc0804ba98a26126c28544cb8e9e162c1228b1f052e16a42d38b6f07ae132c4f24ba78b160a7c2d385a916de13dc5cac405177120be3d18361067a0d0419f882e89af139426b4b9381a6098250ec01f0e41214e502885314392e3e40c810093df20645628a2a8a4727bc0da41df837a077c2a1854509ee148a5c0c4c10f5a052c0de81f2829713043d6814b00fd2dfe0dc81f28433069410c4b5b881a169257bc05b0f712a5602d8875024a03e4171480985c621d210cc5b715ed07ee260805b03ee07ec10c85538f5a1df407b812686f7225c40583610aa60dea285c22d1529079600d81d704861bbc3d7879305c61f2c02d83b50aaa21d440487e70fbe15bc34886971016225c2f3822d06f6139c0f2853088931df4091812901ea00f21bdc361111a0dec05b80d1017e0ff41f682710892142a5a5c05b097e0b7259ec29f0bd622041c14b33833a1a32588c2e30f9a21d6260887492630b6c49842b3855e0acc2414af789f61e8453e4a5b84d6227c14f8733033a068c52d868c95c71c0438b85ef053e162c58f802b052e02ac0b8868a8477090c14f873304e224ec44f824301b6035434681b9126622742ab80f5022604540be81f103fe1eb411d85b9013611045aa84428beb22cc27785f511f5296e078827b11ae07843be811e870706941c149e7888e127c4f348e184fe03e447049df86c20ed41be48e18e5224cc33948318ad620c21e6c023005a29ba1b2c3cd06ca04b2026c35900fd006e0268377008626a4528801b0fad232e0d088e0910b1d9414387328bd7) (ReplayFast.packedGroup 6 0x2bdc39443ed8486035406d88e083cb079439743c185aa0f043f0862d07da1f72316c56b048609fc13e80f1038e1a34243c0db035209c21f6c56b048612ac2b8869b0c0a06341138a5503b10f0616a82dd8afa006c1bb882714a21a8435383b5124e1abc422857109560b7444f824307821c94121827f04fa03c40e381c90ce6036c22443c187621f2a16ec24307621f2216ac3eb04861c4c38b81a310621bea0d1c57d0ad6006c4138a510d4e26f44228571096a0d5c44582e115ca12ac0eb82ed0d1624345dc82d50e2102fe1f5801b0b0a02fc0d184810afa1ccc14d82e304772a5426083cd05b9068e0d1877b0902090c00d8527047629420d1c4810486006c293837703460df4528873305360c3c1718b4a86fb090c11dc3b507621ca402d8b108347006c1f6873304760f041be81a3166508ee52d823a87db209c52886a7076a21142b8849d05361f2205fcaeb0d362034348880b0d1e205c252824307da152c2a3857d140600ec3db8419044e2a640ab83b10b061f3c1fe80bf13bd0fb6575869b101a1a4440c868f0d5e090c50288270dee106457586911032209c37b879b0d1e1abc502880b0d36203425283eb0036089c54c815102ae0ec43e78361076a02fc50a89df07ca0fb442f85150b6a105c4c7403b807600e4243419395d61a4444b84a5088e064c34d8605101a06341138a9903ba055c025458587d61c5c2c286010e2116162c286fb0486069444f8a51137a26ec5c046018afa12744c245858afa16122fcc56b03820a122f8c0a5086117b62a58a048ba3054c194405f8102031c0a989370bf2171c02f813d028604b61f6812c8b671a6c40685af82a6213a2adc287106109be143856b165103ee14385550ada09b41378895113e03ec0158a188a47162c14f8245052e2c7c143852304da09bc44a889f005602ac18a4555850e238a293c22d00060f0c5c44523850e29dc13d4511919200b413944d78016004c50c44cf84960ec413e899d0e51000e292800283c703e44d541df83c6077a16ec05b05b9060650b818081d30ab407441df8382077a16ec11705b9126e24d880e893f127c59f441f8b6e2e9a1fdc56b17590f0614489dc8737156c597439589721db21c9c16313250df61448880831f01640c7436385121552187c28d16a50b7e2ad891c857f00fc59542af8ada0f02153c42d154508ce20586e883b7092c5e341d78ad62ed20dac4fb16ad030614584990d2a1fa204fc4ad0df5020606080178482096a001c08100061bfc3a7801715521cd404f869b101a185c0db80d181a6096c36487510eaa0b7c2e3409f8d96006c2b8887309321f943f785270eb5005e38d84ad0ae21a6c4068a9902ae1d5436485c70e9e162c3a8871b13961cd414f8b1f025612b42b886970bce1a4444b869b0c0a2114118801b085a027c3ad87550d92174431c85c70c02176c2f0871b04621d441fd85130b5e16cc3b084d706c61fc4025875f002e0afa04fc4ad0ae21a5c2f3869110160d841da80bf142a0e541be40038006034c04f80d10ed61d9c36689cb0e3a0a2c0da869b0c2e096c11e854b10620ec43bb83930ee106d62b8887309421dc452c877681a3000c04f824b01a20a2c49d883103ae1a3c34d8649101a076c0db81b483b727e41da86e2836b027c145883103ae1a3c35780d30d36185c12d854b140a08fc348880b102e074c2e38601036a076c2508a130f9603a444641db81a6096c2a781db01d2223445b87ca83b70abc2438a1283af15c443984a10f950346068869b101a06dc09b4035806a00e43608231095a076a09bc0d30c2e096c120823f04c2062c0ca879c81a3092c040858b00360ddc2b888730ae6126425684a1094e1ca439789270e5a0ec447e8451060e0b8444589c906de109c4ed8137099d027e35e87030e0e272c37d809f0466055c15488db0c3a21142b884a1094e081a04fc6bd0e061c1c4e586fb01a6006c21685c70bda034425084a70e26081c4ea8711038215cc04f892912561a3c2a8839b0e19034635e87070bca195c30086fb0e06034c2b8868f0d361a4430b880b04b603a44748551047e22341c0837f036a0fb41038421061d000e040801b085a000c06887010ed61cdc366828b0486075c41887710eee08b41da88730942254434b81570bce107a068c24b01a20a2c49d88310a221d0c3a488730d3620340db88730d2e179c250873d0d8a006c216841f054e148a20fc5d10c72107a291c87314961a6a288c24b051620c40e9829f167a17ac5a98895110219640bf866309ce05ea068c24b0dfa0a1c291400380061c7439b84ad0ae21a6c40684e5095a15c434b85e70d22202c380824305120ec43b882310d9a1d9c3b585c7017e1b343b3876b0a2102fe2ed85710d36181405f40038102000c2d8871916ea12b42b8869b101a0344272c1571531034600185b10e7a1b142e385b10e32092c2ed84ad0ae21a5c2f3869110161a6c302873d0d8a1ce42f88511017f034405f85c300961392288c3b506c2233c50a83ed0a22217c26d852c8be3176c25685710d3618143a180f90ada0a140d8885a8b63092c2c5829f163e0a2449f82971102227c2f580db02e20c4c09b80790fe9113e2068b94879f00fc07e807e872b0f941f685ab0a220e52001c6fb095a15c434b85e70d36181440682310e0e1af420c82a90bb6))) (q (q (ReplayFast.packedGroup 6 0x162c14f85a507ca192c05f87190e861b1c02d81eb0aa502fe0698b930b96183430a81510d5e174c2208381082e2b72044c089017e1ccc37b879b0f6e03b42b9869b131a25e43a640ed817e0ed43e783eb009612ec16e8357011202fc39986f70f361edc01789790ef61d943a681db17a61f82074c68f0d5e281205fc02f011202fc3a783c10e3a1b343b3876b0f4a1cda05fc3eb009612ec16e802f011229441da80e918121a9c42280bf0e361d6c575876108a215a41708ae5130624344f240bf87d602fc38c86c70e862bac076874881d302242be8c090c22034c356823f0482203430b8261031606543ce8157176102261f5802f05ba02243b286710ef502261f5802f01d21d3c1e0876b01121cda074c57d07d600bc02582dd01d2022418886cb0e6a0a340d28a51076a07ec3ad431183a6149c125828b127620c452883b506fa1d0a074c75512761e8c1da882e811315f416e802f01120ffc60480d30c221ab43538551101a185c322838101d20de42e340898d9219c436640818b12101437c402f8102012c293871505ba16dc27d87a10d7e022438086ff0dfa162c12586f907ca113c32189bd0ada159c25d8bf106e218fc0178315033e05bc4e142079592170a0d1c2c911c50206025845d0e2e30243568617101a29442be87070e061af437f81a30df6081c18886fd0c222e4c040823f032a17042e185e106f303ac5d84311850e16120d1c71718121a9c42281d315d6068a16ac46711e90b2e07886a484771d24170874283cb202c44640ed8ada2b9447e888b05c215942af836f0622075c50c82cb001502fe12583eb05120b5405f81e5099d012e02580ed0eb21c2c3b785b10e82092c3df87830dbe1e7c16e81e30f860de432c85710e4e2f8434d41e3894e15c434d880d0c2e06dc474404b81da0b74293804b0dfe1d7c3b185b703c61cd4293876301a6262c34d85710ae6127425583b50ec21c6c3ad805b05c221d20f1c8f10e9d012e07682dd083e08ec02589850ee9012e16e80ed083e08ec293824b00961bac3c787ab0fb61d1c1ab86590e5a263434d85710ae62bac24c83b50fb2076c3e4404b85ba03b420f824b0a4e012c069844b06ae19644cb82610ff21a442b885730932127425583b50e5e1ca40edc1db03c5112e1258193083315c4160c98b0d35064e54984650fd1012e125823b0a4e1cf4362874b0cb21c6441f85710d36203420c85db09ca18140c9818d044e0b0402581dc8893034c2f441938ae21a6c40684e50832176c2b88691112e1a6c302818d044e064c23681d9089627f211dc5b112ea0ed42b9869110161a6c406868f0c9216c429387790b6e0a2444f829b06ae08ec1f2840d080a277c46f80b709ee112403c851b085615042208225160908ee29385b10ef20d5c1da85b70512090c436843b02a2105c54c8aad0e3a0b6c2ad823a883f149c07682dd0e221c0438a841f0b6e1bf4583898b0d3615c42b9849d095626f438986fb05c22b9422789269317185c2f4437f86fe1544494498588be1cda1e0c77b07d60a2416a80bf03c903b607682dd8086006c38540ed81da1c44375878f0f561f743df875f0eea0fac12586590e5a0b543d2874683b703e421382e103b600f417a42d5851202fc1e040ed85ba0b54076876f0eb21f143a0824b0afa0de42b888010d36138c3e1865917c21c9a1bcc24b094e2df432c87c281db0fac1bc80ed0ec90de61f583790f6e1e6c37b874d0ef6092c32c8733094712ac25143798afa13bc1bc88010e6e20fc338c24b0cb10b764bc857d05aa0b743b78759048a261424e8b7d0ab61f0216ec3eb05ba03b62be84ef11662004353849d095621143b0871b0ae6016c1da80ed10e90b56385871705aa1bf41bcc4ef1166065c35686a70c2e19ac422881f04c215cc2a7837908dd0b5638b857d0dfe13bc338880105aa12ac14386fa92f31c5c3e287650512090c05f83c1099d0b76121867105120a6c1e082dd076a15cc34888191166133e3f0855b0e650b764ba870d0f9e1f2c14482dd0ad6133a4bac70105361dc20d1c3eb0e2e1c4c0d186fa8ce3127405f8571051219c4348483d8a9e11ba1ddc3bb1079211e2b6884692df162c14f85aa92c701c44b7482382fe208a4a7cb650fd9060616684bf034a11ec53285570aba11545e24095953e0e1c1638b2080bb14540c04025859a0bcc176809500ba00940118a6490971b9c3c587a7109524de2b08459106d24be289850a924f0d5c0c788ba8c73157c2c385890c7119b6324866c923b065c5b848f1853e132a42ac22710a9238e27e847e91c30f9c31bc4f309c218da467c58d0ea5212e45981970d5a212c406861705522b4c51e48b787f21662439c4fd08ed216e07080d90d39213e2c782d2909722cc11586ad0b8e185c569461391ea2dec3094837953e2c62415c0e101b20052301c18d0c05209e276885e901f114c5ae47f5859a12fc3f7c8a712f229923f2c4c10f5a19fa0e1c1c304f51db627384708e4b03744ba46f98b6e28da37ac2d701ba0e3a374c451095e204423b81d70d2b00bc15a46598516016c49d88311011195e25d805105a229ba329c151153118e616983868c5b037400a416b82d61d2a0e7c20314d6134c11081ce8b5b16a42d6855f11ee0cc41c343ed81c2036434541e584860ddc52883b5124e227c0f283ed0762) (ReplayFast.packedGroup 6 0x129c2a9871505222ee404b8574870b1bfc03d87070e061af438b857d070a1bf42c283e50b2e1ab4353898d108a1bec2b881c10aa1161637f802f00f616142a081c109321c5c1c286fd0e0e1c0c35e859d0e22129c2a9871505222ee42e083c70d5a1a9c30b866b0ba6065c2ebc26104b202dc2a787088ba7119c26e84ed13a218d22e0c02f0e2e16142a08499162a167601786bf0471161638b83850dfa00bc38387030d7a15c434d86910c2e161456587108b0b20640cb89b2870b1bfc121802f0afa15ac03d87070e061af42ad87010df616141f284030812165c5dc86a70986115c2c68845074a159c2b889870e220e1424c871509ea23022c2c02f0dfe090c2ad86fb0e0e1c0c35e85410ae21a4440c82d50e222b0c1d243db8ad20da42b38247106d0f361c4838f06d20db4167878885ab1afc500891703420fb211cc451122e1fb448a819f1721086e30686a105aa09620f2c40b06ae16dc43681af887605260a4823880f71bfc10d870f005e15ac0d784b9038201ec24984910e1a1dfc2b1850d119a107434786490d5e298c2a481e5073106be2b5821b035e1bf401787070e061af437d83cd0efe20b41b489e107a22b042518710879b06bc37e87070e061af455a439d883a0e7210dc1af0e1e0b6c170870d0efe233420e868f0c921c041ce80e70dfe15ac125821a835f00bc35f81af06bb1dfc2b4836905c222d4416814f08520f6c1e88837126e091c2b341af8ae61a6c4068701048a1c3c0ac8a990df6156c37f407b8ad601ea04bc357079a16dc20580e310da22ec493800f012e024c1ae848b035d154e01784a70e2a154424c8255058e0e3c1e6878d01c50a4657a85190ab215ac2488389153e0e1c14880e305d2003c5774551893200bc20184091772154438884a70e2a2bd42b586fe8aa31204017845d168a1bfc26286d88a831bec24c84ab013e1c4438a845111ca13d427e87ed06d62ee228dc24b14f11426349856e805f00bc38544cf880e2f0a265c243050e23721d0c36d0742102c41b44a989de22cc35686a70c2e19ac41e82588937080c14b448589ce112c303821288db138c236420b8aba114c14c820a88db129c30944658ff60982227c58b0b51112e2548b86883f0c2c18b85088837139c24d43fd88160e1a1f5c5830b690f0631f838c876f0f144928572874f0f1423a43a5895615c434888190d3620342be84e513ee209c40043a18bba1dfa1c9c4ef11a10e065a7812486ff06a40d082b886fb090c1438b5086f70f143894379922e06840d482b682e705bc0b9827c86cb058c0214207840e065456943118ac6093c48a8312858b0dac07642b1849e1ac2147c2d310e507ce0cf81f284df151c33742078e42096c05c820684cb066c57d40fb904a197a057c24b053203ec057852284730f64215421b84fe17e414a421986b624d2108c4ff16b507ee51a89d309ee1f6a0f2c0e70bf1076e04382270bad04de45c8501118104b625084848243065c20d895881db0c6400884d6810b1e8c04240d394921934522885e819b264455640cb87ba218205fc1a904e502163c386e310bd017e04283c300be29443bd40858786021452883c30ae61a3c357805f014a1a44405869b0baa185c40686f70e9a1e6c0668923139a0dfc11f801f017e2aec51e82a9010e259205fca1d12450296502857d0f6d0216122805f078615cc348880b0d3617f42ea880d02a6031c52880cb0552288408887b701ce021c3b285c70bca18a42fd808514521ccc2aa87cf076e006409b82c4810b0ff450a8365027d017e04280a500be1cda042c0a5017e074c1e185730d22202c34d85d5101a006c2938153018e032c1548a21022228443bc876b01ce1d3c0438219010a090c143826f0aaa1dd43bb8771026e111c24e837a81a3171c51e8bb0814b034c2c580bf078615cc348880b0d3617f42ea8617101a006c0a980c701960aa4510811101ce021c07680d1049617e409080a500be1cf42f085f10bee04b44ef4137810e2c7202fc3c30ae61a4440580c714221a6c2ea8153144217f430b868f0d5e27342f6805e8243031c09e813f042208341f289230df21d1c0bd874881a3034439a40ed878615cc348880b018e284434d85d502a628842fe86170a4e1ecc02f874a81a70a7c05f83c30ae61a6c2ea801b0a4e032c07385230ec616dc26540bf878615cc34d880d017e054c15482270e3902fe05f83c30ae61a6c2ea880d02a6031c1548111010e28a409b8718817f0a7c2c583c30ae61a6c2fe880d0036149c0a980c7163e04ac09f83e50b5216dc54c873081130a1c5c0408182fe05ea026c0bf03a60224017852700960b7404087790a4e0b74025802f011202fc0e980810f661bcc3cb804d0d3626343a585b10ec501360e985710ae62bac24c83b50fbe295c3e687f105c201040e489af009a076a040c4fb0b6e02041ab84bb0cae1e843d885450a762fc423b821b047201b4037816300ae0e4c43682f5085616741d083a7074a0484093856704d629a414740bf811200bc293804b05ba02fc3bc802f0a4e0b740258089017e1cc425f805b0a4e0ac43b187cd0516092c2d88831076a1d2c171857301a60bcc34882bd03c902fe27d85b706ae12ec3d0853b0a8a1ec423c84770a1a086c15e80bf05420864132826b0d8608e43be8bba817f05fc11283570b6e)) (q (ReplayFast.packedGroup 6 0x3424c8659122a198a108c5fb0dea20a433141af86f61f4c05d8749035e16dc3ef8709035e16ec1bd87d3081617ec41480bb0e921ddc2c586f50cc6094422a82cd157a121405b8171070a167c14b41e3814e03ac60a89d0835f16ec3bb858b01761d243d787930dde08443ef81e30fb20dec3e9880509f2102c0d7861484231ddc1bd87d30b16201405d8749081617ec3d787930de21bbc10886f909ee1f6457f84a306d61cbc1c3805b0cd2202230aca8d15fd18464c3869b0c2e17922fdc0bb0e920dec3e986110fc21c4c30a85fb0fb1185630887e10afa18443f084ef0c29119e06284dd09da005c12d8261047e066c23388070ae20fbc47386908c2b18443f080bb0e9216543568617032e02ec3a48a970e251846358837b0fa6102c38980bb0e921854308869b0c2e1ddc2c586f9018a17a43ec46118ae218442b9461581761d2438986150fbe02ec3a487098fb21fa436ccba10d361a4430b88970da5184638983bd0f960da41bd87d30de2184420587e90cd20e1a358c6b10e251b4e40f819709ce2702358c05f0f81086e347821b0ae119d61ad80710982150c33a82188d27013c59141f3837207ca129c0b701ba0984435880308ee1a9c1294689859a1fba1bdc0bb0e9210b43d787930dde010c1bd860d0e2519ee12d823f04c205740888a0711b519c61168859174102ee05d87608ccb03cc433464b89762392317c249110517be1ab8c2a8bbb0ef452e40d581c209d205dc0bb01aa017c3e080d906da2a1405d80d500be1f041b680d9001e17743e986650e5e0a1c2f787d900be1f0408287e10c5e2d8c2b983bd079a192c3e5466580be1f04332838881ab02ec2ee87d30e260354025811710521cbc332c40b0ce1035605d871301aa1a242ac8a85009b01343e040bb817616ee3e083b380be013205dc2430de202ec07080df0cc61c4c1d98287033a06e40c087d90b7615cc1de87cb0ada09f22ddc7770bd62d8c3f043b38176037c389815301c2198c39786650766115441c861d108a16ec2b843b382a60eca332c84d076728c43ec40bb848602ec389828904e2045c426872f0fb212ac2b886910b9e17bc3f040bb8bba1f4c1d987e110ba1f2c1de85730d36203405d4607857a11c205dc1530eee0a7c05d8a990e5d0ece2ee87d30c0e0ef43e5836907120e2c16687d9076618bc325872e8c0f1ebc3c986ef0c0d034e4c089f711ea0c9c06945dd885a010c38985dd074e1f822eec42d00861c4c0ae801b0f82090c349872f0d6203641b685dd0f961ddc14f858b04e619941dd83e514fe2052332c67b0cc91ac6216837b0d261cbc00d87c100861c4c0ae86b10fb230c45f246b18e5e213449082270fbe254c27d849911111a4e216801b0f820a1c34980e101b2198c0ce85eb0eed1a4e14385ef8bde1dda344c289048622ba338c3b30fc1196612583b30cb21cba337c68f0af119a62db8689084615442c384f71009192e26083570afa017c3e083690de20f9420484030b2e2bfc3568153101a17542fe82a90c9608943bb82cf12c21d8432b8439049615b4157856708b60ad2325c3570f5e29bc176804500b60b8c389839106d2054c1c582a9016e050c09f8109010617c21bdc7d300860dea317c7df0fce2d9a148c62f0e5e15ec3bb86570522192c24c84bd100213ac3ef464b8abe15741c3833308ed18be2c8855d0c9618bc25687df13061ddc32bc58f0b1a2bfa317c5910c9615c434888190d36185c2bd859707ca062c13080b70eee18bc1ff87c08c971f843ec864b095615ec400464b8fb213bc3f04485870e28ec464836b0909191627a84fd0015190e2cb88e10b29173e40c8897031a0e4a1d9c7d909560ecc277818d0b9e23421d9c3b30fb118ee255818d1532186c44b88190725185602f87c10c221ebc3c986ef0c1918461e283bd0fa6271c3e5460d82a603142b9892911b61a6c11f86170baa098450381108bf7017c3e082550f5e1e4c37787770ec217ec303c5731302204c348840107de206406945fb849604141de87cb0ada0da456082cd119e10242fbc403174509961328ad28bdb1ffc2cc45e5895a062c2f240178172005a066c3b50199179627582590a9620022edc05b097207da2e9c4511271170602d828b0ada03e453688a513c604922d6c90d0085167625f8954873712dc1cd883086e30dc407983ae8b0b0fe455f4097812e1c4a086cac513ee2e6c42f87950219154e08980a914e1154616782c7163515063fa84bf129624540cf82b686330c642b844858a020b521c2c2cd11ca11f424c817f118506be20588b911a60d441c38aa7035d04862538120863319a423442d58632004c0058011056a0ae41c342918b1a213a134c6290c7507962c68566812f00bc03d87070e061af437f8385012e15c434d8691112e0a4437d898d0dfa07941f681c708161afc49b82430ad609f416a826904ce1c440be85ad03fa16dc38a8231031a12120f2c40b10ba0e3c1c482bd059a07943888715031a1db2148c02f00f6025c2b8869b0c2e0e1420586bf097208e43888291079a02dc1f685e90df90a4635f802f00f60e1420584b904721c4437f80970ae21a5c2f3856b1676075c28682e10e022a2c0f2850b0e29025e017807b070a102c37f854103820a4404b86fc8523102c3698540812f00bc03d840b0a82126412a859d0e22) (ReplayFast.packedGroup 6 0x16c3c6894b033e069c03b865106d2035c1c5446d832e11b2373c45505750de60ff856686e30de406c86da81b70b841b840d58ee6006c3de80d50fa21f5c37387450b160a7c5fb823309f2114c2d3864b0b7902fe06d80be8f5b13ec28f44878512090c243414d80be1ef206ac0d50e5612ac0a6857110761c3a06ac0430dce1d1406a82870eb903563eb86e70e8a03545ed88948d3b11540bc40d58e1e017c3de87d70dce1d145ed88510d3a308406a4095846602523d4c5870402125c26947a789f22d123d2c45908ae09342b3478b816e2462373c6e70e56062c113804316e51b9e3d287d70f521eb4021870f018a1b9c3c587a70c1a1dfc20c87d109f62b045a282328833127420c47ad8f521e943eb848f0f5a1ec4373878b0f4e010c306807a8f631ec4119853900861dfa3d8c0430efe2a9c29c85508f5b010c03d87ad0f5f1b9c3c587a70c191eb61b584070efe2a7c2ba84a309220b8405480ff03ae1a723d4c7a50fae1dcc3d885bd0f51175e30b88970bad1ea63ea87af045a1ea434d880d0f591ea63d485710fa2126427c823304711ebe2c587d50b4a08cc3d7861d108a1ea45a287d08f631f54438869b101a1ebe11687ad8552010c0a9870e8f532e843ea47a580361ef23d0c28b0ddd1e7607a807e84fb071c13e479581be1ff23c9c3690922159a129c40f080e28ca019c03304a51a260198688847300cc11c437f80660dfa1aec03306b90f6e01983da8aa300cc2a843a180660e8234ac0330d2915060198540862300cc18841818066060226bc03309ad022601980888e1300cc384478d80661fd23c4c0330fc9052e019814a8dd300cc3744781806620da3bec03317011b6e01986da8eef00cc4b4476d80662cda36bc0330dad196601986588ec300cc5e2473b80662cd22b4c0330ad11cbe0198a688e4300cc3d646e18066259a33ac0330e750ad601982b4857700cc15d431380660c4a328c03311410c560198314857300cc15c461980661b82184c033061117c601987a88a4700cc435407f806601fa155c3f90bda233201bc03711f107f60628940827f00cc069868b06120c4c18a80430e5e07f2069c105027e1a341fe80d2827f04fc069c0d30ae504fe019805f0d4a0aac34282b90c820ad41de8b1907160f9405b857d02a6165c35686a7101a17542fe8845055204fc0a18571010612642f888a1008a0422155c25500be1a94082867481a700cc069805f0d4a1c8434c86610d360ae415d830906260c5415585230dae08cc0ae83bb0ce6237c343856d045d148e01985fd06120c4c18a80b702a604fc46f812b163d0aae019805f0d4a1c842ea880d06120c4c18a83e50dae02dc0a9810b11be039c343852315321942069c68d0d22206434d880d0c82186415580d28e930a7c227472f885a08cc16a47218d0a04141fe86410c320aac3064713845214b233ac033056a0ae4071838a87fb00cc34582b505720f0c3c083fd0d49120624086748a371204574404d8a36013211cc2390099174e2e9804c86bb0d74026407b80f601321edc3db0099176e2ed804c87370e6c026437986f2013209bc13700991c2649b804c8df3243c02645f98bf201320e7c481039d1ba6374804c8de32cec026455b8ab60132377c83100991b965a3804c8db7280402646d595160132365c8bd00991b1e5bc804c85070a0c02645298a520132361c7f100991afe576804c8d632a9402646699086013216fc2df0099198e484804c8cb31fdc02643fb87f601320ebc1d70099195e4b8804c8a1f143c0264395872a0132178c2f100990c1e183804c8c2b20d4026460f91fa013224ac495009917ee543804c8bcb120454d45bb939201322cfc9db009915ae460804c8ad31ee4026453995ca013229bcaf50099147e408804c8a33294c02644d18c1e013225cc88b009912de4fa804c896b293c02644b3949a0132258c9f3009912be48b804c895324ac02644a3916a01320e2c1c5009907260e4804c837f06fc026448b891601320ddc1bb0099071e0e3804c85c30b8402644978a320132249c51f0099116622c804c8383070402644918ad20132247c4b700991236259804c890b12e402644578ad60132228c4b100990dee25a804c839b12040e641d189020742171c49700990a66248804c8523123c026425d89260132109c48d0099084624087e88403115c02641ff88a2013203bc48105c501d6257804c80db0ddc1d94041894e14ba01fc0c904b900ce365807700ea01b44798033007e0104125828483fb0ecc35240338d9615b437281ff077a227c2b5804d00660a1c36184a5144d00ce1de86d50db600cc0fe41ff913e15ac02686d50db600cc35f828905161b1c5e986c283fb183436341af89422002065c4e31001013602687768177065c254404d817606bc15285fb020a01343b080bb0e9207f42fd837b0fa606bc3f086f1049608041488211052e0a64414845502e207fc065877d087e10f42dc85390a6e11e2100c1af0fc202ec3a485fb06f61f4c3ec819709de184c32c87e883fb02ec3a481af0fc217ec1bd87d30de20f9420484030cae2bfc3b0824b052e07f4100820309a21df424287df09d608b455f86ad0d4e185c30588450bca084c2b8872f02fe1fd43f44485835e1f8405d87490bf60dec3e987af0f261bbc4d686ad0d4e2634422872f0ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x110e221802282c7058c011416182c2008a211c4230045101620280228807100c011435986b2008a1abc3570045109e2138022884b109401144398872008a1aac355004510262048022881b1034011435186a2008a205c40b004515ee2db802288c70ccc53d4233892e24420e5c79f01d2072c3d581ff08a2191c31d41cb8f3e0e543918227072a1c8c25585710d1e1abc2bd833b06821a5c2f380410f66006c231869b101a072c4eb823288c712ac2b88691112e064423141cb81d20cec1a083950e4612ac2b886970bce01043d9837b0d1e1abc2bd820109ee072c2d2801b8b6e006a020c2310081191e27c88e48397102c01183e5072a1c8c07484ab0ae21a643308a410ed60f141dc87070f46124435f85b30b760da436a81ca8af70cfc1a0857b0b69118e2d284d508c611aa31dc39501d2095425b84af059a17bc48c858906d600ac0d587a50ea912de28084b68c270efc46c8c1914810e5600d80e9072a1214226840b047117be009801100161902241c483078a1b3c32f4395803603a4242833f067a17bc2b9868f0c921abc50287550af6152422b81c1072e1dac3d1824b05c216cc25c890d03ae0804320839509ad17be07484850bde1c1c1e183bd0f3e1e8c205849105c20da442e8857153e03fc05481d70c8117be0748105009617bc2fbc4570ea917be2058725105219043aa828b126517662af85870b1202522d9c49105c209722a6c6af16710fde19f8341067615f452f43678c92205c1cb854d01a107f60ac8a1681d30d9c2a381fd0f6603a443841fd8b660fdc0fe872287ef0d9c22387ab0a9e11141fb8a7d10461a6a2d9c367088e1eac05286b5108a21c457587b307ee1c8a1b3c3670f56148e24e851581a2119e40b868f0ae10d9e1b387b30942034440b868f10e10d9e0fe8723097a119c12a870706ce006a241c3c502ba285a1fbc3f70e0e119e25e87b1089b0ecc3cf43f787ee207401143f7820a12f412a836787ee0d9c16685ef08122a9c03b43f780be1e7a1b3c2cd0bde241c03b83690bee2b0218fc4bb05bb0a1447241fd894a2bac0fe868f102e03420fec54f15d60c7c34d40d1867a0d0424140a7845a1f0a03dc2130b3e13142b5401b8046006c1e2815d0ae61a643308a170d36175430b868f0c92236c00b807b17f207f406283910222021c218407b8046006c021c15d078a15cc34d880d0d32198450b85d5144203440ae83c511b608ac2b986990cc2285c34d85d51442185c33d80c915922aea00dc04300461c0c35e870705ba15cc34c86610d3617f430b880d0d1e1abc00d807b02b20fa405389d715020fdc115885f0b8e160c28a844d13a2298c0ca836685bb010c233871705ba008c3f983690a460b34560838b099e02dc27c84530709148e011807b0e0e1af4381871110f21a6c406861713ae08ac47443f58ae6260434883e707ea20643264467804616cc2b985231572191c23345b396d2008a291c17f0046010c2b8857309320f141538ab902b2025c3568879101a17f438889d714ca02dc106888e88cf008c02183c50e061af43838ab913a21ab42e3880d0bb10d7634888190d36185c1ae4285859a148a056c56d015202b41428931075d0ffe007879086bb06444d940ff89220b8407f414d818a12742b880c30d36152c30b8467100103560ff864a804716cc1ff80d500861c3c0a980230e56089c31d84730fa212a43e340238b660534011874500861c3c02f87bd06ba1f440ff81a5069916ce021870f0b661cac41d8aea8b6703542d986010fa116ce0118745034a010c387805f0f7a16cc0a643ff87fe184c39543ff81aa010c38783ff0c021f442be81b100be1ef40a68227094a2bac48f869b059a12ec26a8605144a11fa309c0d500461d14021870f07fe18043e8805f0f7a053430985b3869a158c0c0451d84860a1c13843ff87fe1f441aec0d500861c3c02f87bd00461d1445986a7108a0d742b943ff80461d14021870f00be1ef43ae81c710b61b6a1a6c4bb114d09a618e82c304d20d320a6c7d50b66008c3a2875d029a12b4250855b0e55053606a87d509d6010c387814d0f7a0f0c06383ff0a3905363ea80d5029a008c3a284eb00861c3c42d822d02a6257c40d83e5079916ce0118745048a1dca0a6c0230e8a003c06a87d5029a302c61087d10b661caa2e7c4a70ae220043488547112e2064234846b0b322e6c376801f07fe2b522d9c4a70b9e21fa0a6c14d0fa21f5425380430e1e16cc2b8414d81aa1f54275814d09322dda0a6c45500861c3c453814c8c2b12fc496461381aa008c3a2817f034a17d43e84277890a185211ec2cd15820da41f28033071507d623186a8831713bc0cb849d0c25008e021875d0f5e26a43bf87bd06d2008c395818b03ea0b34560838b016e098440186a70f7107d606a872b03161f4441984ef0c25008e3bf89a90f7a008c40186a70e1e03540fa87d1159e2b020fac84b01a9008e1b4870f0fa61f5401187d1032e2a5a011c4c106d215b412a82cd15820e2c05b825b04c208f43b9817f119e11fc27e8b8d07a20abc1d680e301fa008c390877d04ee07d23e9c0d509d611b43e882cd071602dc12d82610a9605fc0d784ae8f9715cc34d86910c2e20643b447af8f5e1c3a3e0c4bd09ea114c467880f08ee0db40cf8694865f0cbc19582f68f732b3c06a47b1859a) (q (ReplayFast.packedGroup 6 0x158c2b0855d0aae0cec3d5808507360e2c3d980d10e7a0a8c14c8761093a1162068c56107160e1c2b1855d0aae03a407d820105c2128c1bd839f133602a426b408580d215842ab80850e7a03a422c820105c2128c1fd82be810b01a419d87ab014a021438383c506aa1ecc06a849d1082034206ac42f0e11021616782bd00d21584222833b0f56037c0c083890e4612ac04284330f65021602087b709c6226406a406986761eac02087b700d20d9c3d9406982aa029418082ff05f201a413183b9078a021438382cf072a1c8c26081810e7a03a424885b301b606ec320418180b60604146866502ed0e5619d87ab09560e52219c42f08ce0342217c49105c214e41fdc99f0aa10ed62a6868e87370cec3d580410f6e0d9e27184a706cd0d56253850901a9055619d87ab00821edc052833f06822ce435c86b70cc2178c2f380d50f6603441aa8707078a05521aac0a506020bfc17c806906aa29041dc808506d20e6a068c49d01a10e6e1bd85b30b760b84251822105e603dc01e4355814a01041fc87b6867701043db80a5067e0d0419d873d01d207fc22882cd08ee13542be8b390d6620641fc859286770b34151826384c60292151c0a506020bfc17c806907720f140428b970e0d0a6602087b7014a0cfc19d856f0d3219841fc842e830309240c0426380821edc19f8341067615f41fc88628303091c32040d580821edc1a0833b09c6129c29540a580820a642dc8041014a1acc40c87b703021cf407488f509aa035445987aa83030e5418082ff05f201a40c0872309560ed451f41818082029435a88450f6e15cc1ca830105fe0be403483550e0e0ef4042836907360a8c143836904c603fc0c0849d0f550e6e180806905f20bfc02080a50d6a21143db857306aa1c1c1de808506d20e5435d880d0546038406c8641048e054c0c082a90f56089424e839b0ea90d5606f828d0eda0a8a14cc3550f5601043db8b170149079e2a181e705310fde1ab842305c214e42a882ec86c3063425840d1888e03421aac36106aa0b3425d8907073e17bc204886f13050e7e1e883d9070d0d561cf836106aa0d5c16684bb0876241c20185ee876b12941b8439f8f560e7c2238522873f01043db836106aa0dec1ab843b07ca100c2f784970a7613542be875701490e5602083950ae10d561aa840908750e5634786af01490d8602087b70f660d841a0833b0ae21a5c2f384eb0a550dc6228837086c30d8425387aa86c3128424c83610e7a0dc61b882cd095e1b6c17982ed034a06a406f8b4c86c30c0417f82f900d203a41b08367093212b42538723147e08e40ff84af11ca24542048403033e17bc32084c906da0fec3aa436780820fdc3db436181d201043db830105fe0be403484d509c628fc137c45103fe239207dc36901d21244066c2e10751026621f80990875010607d804108161132020c44d01f6033413784230082283c3d98369067b02542ec84f70b4909be07d8041141e1ecc0fec3570875010602084a101f60334074873d0a4e1e7c1b4840b0f020e540fe82310e462254143875483fb0d0419e833b04de214a07dc0fb06c21a6433081fc86c30d8402080cd06020bfc17c806911b221e43cf8ac1147d0d8607d804106020bfc17c806907ca2904309865f0f3e211420784070af221e42f78499147e075e229864681f703ec06683bf078a1e7c38385c10ea903ee066804101d21cf419f833b03ae0efc1e2879f0e0e0da406f87fd071605641f282cd086603ec3d541d78e460d840eb833f068215e434786af0b690d86252804083af01042a38514819b0104074873d06020bfc17c806903ae1e7c0668499094a128424e87230f6628fc16684fb10ed033606687a3077201041b3865b03f9075e19e833f0f4603341dc85cc819b1e8c0668041067e0cf41cf879f00be0d841da8707072e192434785770f660d5c2b78a0f0876008c202816103ad0e7e1cf83950b6d0e7e2058041141e128402080e9073e1cf2066c7a3008203a439e80cd0872283c29384a10f3e0e7e2de83bd0e0e037c1c48abd0ab20e7c3d545bd86ce19ba066c7a3072a16dc066879e872b0104074873d053e1daa1b3c33f067a0d9a0ebc04109321294250849d0e461ecc0fd872103970d5c2a2404186020bfc17c806900821cf41ca81cb06ee017c0668707010a124417080db0b5a012c293845d0d861ecc0fd86e880830d0419d85f703ae12641bd848508a21ecc39187ab0082120e5c3868283af075c3d185ff0b7a1e7c36d87ab09061c1c2ba839f07162a742a886310d610e7e19f833d0aca0d7c1b681770e4612ac2b8868f0c920e7c0738755051209fa241c33f067a0ef4241857308161a3c33683888bff075c3d185bd0f3e0cfc19e80e101b2037c09f8707048e11641de84830ae61764347866d0acd075e2de879f05c20da41d7882d029e17fc38385cf01c2036407f81d701a5173e2ba85cf071117fe06f87fd0aea173e214840a8b7b0c0417f82f900d20ddc293805f00961ecc066870703fe2fc428c80850342036c34a40cd867e0cf406645b78bb2123620585a8885b138c2e74039807217fa090c4e702410a3e185828e815f16c40574239891a08e20b3c42d02cd104e2168412882310b42084441885a16f2214c42d0851008e2208022887b10f4011443f887e008a21dc43b0045) (ReplayFast.packedGroup 6 0xb663e28b770ae213cc34d8691101a20641cf42cb82320a7c2d3427783be13ec3e281e709aa15f448f8727034a16f424088f50d4e2114165857304ee1c2c15383bd0b6e0d5c3dd83d1004605940a385550eb109de0d285bd051a219418789030d4a06e43ac41e783be079c38583d30e4e0b6413b84fb0f890f4e0ff81a5051a18542ed890303761a9216cc1df03fe260c03a825508f215ac46581a50d2a1c9c09b827709521f1213bc1370dbe1e0c2c1858e83cf077c0f386cb0f8a06942e982cb09aa15f40ff88f50d421a9c35788450ae60ef42db87bb07a609da0f3c727044e04dc0d5848883bf17340ef85310f7e012c459857d0a6a1a84353849916fa1abc422881d0ae60d5c1de87bb05c2029417a81e705b214344cd85b5082e10ea298c04b0f8a112c29887270f8a1dbc2f0c7590b1602ba298c7bf0956077c2e68227026e1226082853083bf1efc24e846b0e16077c11384890a630a9c516440d880a103436e41df8e4e077c3ac4481846e12020efc1df09131efc24e85cd0a4a15c4348881911661f14244844b05d2161c16841df8a620a1c121846b0e161efc24e85cd054e15bc3488699103219840ae88b30f8a1224225826d07ca30740ef83bb129a1eea298c46b0e161efc24e85cd06960d5c153856f0d221a6440c866102ba22cc21b83e50911112e14f876e84d3129c2b8844b0d361a443418605112e139c0c6822903ba11c42988af1003209a22e6c7c3014e1efc02584a70b93054c310446b820a012a222c46b11f6111429545bd8ac6092412386150d49166e24882e1133d163e0d5857089131f142a9804b0b3612242c785bd0e82171e5a4876e8b6f0ef41e285b68b7b1b7c3c1804308ce0ef42dbc7bb06ae16c6211843a8b37163c2d287c48b1f1f142c5876e8aa7046451b448989fe246a23bc1ab0dbe1e0c1e3c74106e70d9c24442d18f8623bc2d385a916de13dc168436386ae0bd20e5c4c103950b2e27a84fd0db90a8e22b82a283630ef43dd4137835606c4082804b03a61d643b781370f8a15f42b8869b0d22200440c89ad064e203414ac6df0f060e7a09bc075023215ec2d88a37026e1eb4269840501f506c60d581d3005e0b2c3df85710d361a44302889710321d643b784571166063411387c503b207742c581b100920dec29b804d08720ba414a8183053e25b2174c405081a0602165c357059607fc4c186dd044e14e423987ba859701d436f878306160f1c2cd87c50afa15c434d8801101a291c1b141ab8dbe1e0c0e98499094a12b45be87c303fe260c0d583570b361f1417486dd078e0b2c01782c90d361a444068819148e23d41b1c32d08650b2e25281d316fa07fc25687c313060ba436e849903560d5c2cd87c5059623d426a847908ee1d643b784570496163c06a8567053a0dcc2a942e9895a1f0c25281d316fa12640d583570a72125c27a87bb0a7e0894239870b120e203c24b87590ede115c25a84d30df21a5417483628b3704642bd8a3704660b4620286dc835712940e98b7d03fe12b43e189830932166c3e284fb17e215ac16881ab0e82232c34a84a98ede1d0414f896f026610420d5c1ff17e21b7c3c181d304aa06ac0b784a906ce1eec34d88cc8b371b7c3c1859b005e160c164459b894a074c5be81ff13061b7c3c18583119a1eec29c86dd06de183c3ac45838afa1a6c348880d10322b6419684b08af30d9c34d42cb83a612945be85790e821dbc3ac824508ae0a24243827f04fa0b2a2bccbe10d59134e0ff8497101e241c27a858d09a62c242a9c1710d29150e0ff82cd0a9a12bc1b88983120e03ea164c573078a0f0c1de85430aa61eec4c3857115d61f0c24c849105c20d5c29c80a505921b741b784230751154e2a183bd078a04140e98aeb130e15c424c85528aef203c443455383fe0b341b884af004a0b843e68983120e03ec2a6c36b08061fb22a1c3c303a6153457585428a9b2df42b84543877a0f142b884ab138a14ee3e483f786d2124417083a906f60fda295c24308ae159a291c2cd0c8e246400845158eee0a9a066c49106d20332284c2c30c520bfa1edc70907b50436348881902190e063fe88290701135e2e182f8823304642c5829887eb0ecc3a0404180820fd21aec04106b90536020814c885b010421644b18082190a233c0410c19078e02081e2889b010433d443980822efa1f5c04107d50436020810c874b01041d241db8082076a219c0410c6d10c6020880687f7010451e43e1808223a21efc0410c990ed60208430873f01045ef439b8082160a1cac04112ad0d9e020898c86ab01044a340eb808203aa1a1c04115b50d060208a66867f010442f433b8082189a196c0410b910c0602085e080d7010403542ff808218d217cc0410b8d0bb602086ec839b05bc0e642a3838219a214cc3b30edd05562c485870301046608c85870b120b4c2ae847d05320554009840f0c710a662c485870abe00ac005840f071905562c4855f0b0e1574169847d053205542078309071a03640d541558b12161c0aa4299897e161c2c482d30aba046423b42638a0206060088013001604fa0aac011027d04662cd863881f7004c19640e987b20d0a06ac3df07c2159a068c1190aa609c2052c2e105d902161ab82ec80d306944814041889a01a43d180410f6e02941dc833f06820ed42b9406980d2))) (q (q (ReplayFast.packedGroup 6 0x24e1458093113a01ca049c28b024a015405a81d4801b1dc4097828b03c203c406b800d024a024c05a41e18ee204bc14581e101ea07cc3398073009e04a40a883650c4201fc11281bd168207c434a8ade83e715c434d86170f0e1b8c14582150c420894116822b00a60f843e484bd03e508560b48151042a02dc12d8261048206542ce4215851626d20f0c28b03ab22743398073164d04be1d987ba816b093c09780b50ab209fa097c12f11ae01fa046c5710d2e179c34786af0a2608b429786210a5a0c8404684db073626c2051c197009610644568377003a15c434888970d36185c0cb8419103e0f4c47d80a303a9064e0de807e812b0a2c0dc81f30e4203d413d407381ae037433940598e9612f43a3405380b201cc3f187790b1601b43e1840b04aa1d8c12580530f9a0da4553856d07122a7c05b809501c60abc2118bb3097210643ed409588160da41c4856d154e03e42de83ad14ea108c2a840538ef21d8c12580730fc6016403687c30816014c05b80c507120e3c38a855906da0af404a869b0ba60a2c0c986f5126600520c9c7db032e22b43d0409580da1f0c03987e300b2102c2b88abd0325014e3bc8763049601b43e180730fc60164205805303c20ef438a8725012a1a6c2b8849905ba064a0f0c76300da1f0c3cb86f30ae6119c34d8715012b185c2e985e90b6e1f6a029c0730fc601b43e1805900a61f6c2a681fa80a7135403987e30b1601b43e180590816095422e819702f603042b8849915261d8c125845703820784282830b06a20b1c04a838f05ee0db4029805b01c5078610084c50f26143a067c30b06a20b1c221843b014a2a3a060c69b0bae1a4202cc0c100b21c52060c0c10d36175430b87970de60f14067414d845606140ca84d680b3030434d805900da1f0c3b185b70ba5033e062844c8183016403687c300e61f8c2b88573119a12641e287cd0e2a0da45608a9d04a60a14323405980da1f0c02c87db0d36185c3b1881f048208fc2a785e9032e1a4444b880d00da1e5c37989d70ba6033c0628225000a1c5431580c115220f4a039c0730d361a4430b881903c101ce0a6807300da1f0c02cc5710ae623343e6836900b107860a687690fb505360a687630a9601b43e1856b0e6201cc3cb86f3097e0b342db8715078a15cc4bf869b0d220f9430b85d5103211342ca80b709aa0f020a6c1e100e601b43e183b704b21c543fc86910ae223340a641e182fe15ac398807300da1f0c1d3878d0e29053624c823d0f9901ce10a871500da1f0c06281530ad61cc4039814d0d361a44406861710320aa4130825b0a96083c2ca414d8ae215cc1de87cd06d212441708059134e17ec0f084ae80e715ac39882150e2a01b43e182550f2e1bcc0a687db0b06200c3fc86a70d2215cc1de87cd0a9a0b341b48ac107160f94204859900e6135448245838de61e5c10a8715029a1f6c2b58731018a01b43e1825504c205fc2a684810b06158422980730bbb10243f6456b842a215438a435d82c6058403f421580da1f0c3b182150bba1cc42e9835d0d360b342b88aeb09322e2c2b545dd80da1f0c2db88b30fb516de02d85c1129601dc141435d8e621e5c37987db15260d742b84215842a1d8a268c36d0571085635388450ae21264356860b0c2e203403687c30ba616dc02d828b03820a0c26881f90fb626240bf82250bd2085409d82a88ba7185c40687970de60e5439845c780be0ddc08c804a8b7708ac17c40f386da0b3c15c40598932084454981bb05c2124425183a9029e174c2e385b30b76088403f805905e60bd41678359002a0f1407987148b8f08042e382be8ba71f0c2e6c05f009506ee22c81bb0b65171e2cd82e1133628ca2dec0d70c5916de24c87b1042116762e180ea8b1f0d5c2214583897e29922aac40b10510e763478649073914c60d3861489531d0437e871912961d1a245c4fb0b55022e20e808a8613036407083088913006c2204487891614fa240c4bf114d003e007878088f313bc2cc444b834a203a206c4c106ae0bda0dfc1bf118d0f9e24781c10a6d00260d2828d0012013c349848703ee08d40e8401f803e00741304069851a01a21e9c19715f90cc620585a485970f9c19f42838cae03c4141408589820212114c571021b1a6c406810c83bf079c05381df0f8a1f0c275822909422ada0efc1e70f8608a425081df02320f4c385876f053e0b2c19885a887a70f4c0ef844b05290f4e0f380a704521f0c250875905121724385433189f22574206427782b21882114c22903be07fc0f3845104ee1c9c0d283d30ba611ec385833108f2046427c82e90b8d11e626a845103fe1f14283857d098a16ec2ee87ba84ef079c3e181df04ee135427584790f8909de11481df04ee1f1425b81df0232120427c86dd080a171a240c1df08f30b2c3b7427783ce29cc3e142298902079c3e184790e4e12b411481df03fe09dc3dd849105c211442cf448183be0c3418b84810f8a046427c84110b4912060f387c309d611e4539872688f3077c0f387c307a60a9c38583d182ba0ca214ac89311022a8435242778772254a0f3c76f04ee077c25d88cb03ce0b2c3e28295094a1c9c0d2859d101e1a942f28357074e1c2c1468902852b077c13b82cb0f8a12ec0f38b770ae213cc34d8691101a206414a8727034a203c2f28ab906ad) (ReplayFast.packedGroup 6 0xb9416c407382b21af4381857311b61a6c30b8701053e01cc37e42ef82b213ec25e82e50dfa006c0d9857311b60f9434c82250cc2308c2a242e5853e1c0216fc6fb05ca13ec16f42e58e2a0564490425b805e135412d87f306d22a1416687ed016e133c22988c904d60e1437e425b823202b626a802f066215ec38a8097094200bc20586bd0e061c0414f86fd011a15c4386868f0d361ff45538369102e185c05b83ff005a096c1fe86ff0a9e02b216fc02f0df6089c4a984a504dd0a5e08c802f0dfe1c04125829f12de0a5c1698515099e080c1f642dd8ae62bac04b42d98ae61a6c40685c505750b4e20585aa80af0d6c02b82f6858f000c39a42c58b9a2df2161c05306e21d2a15dc0530e950abe1d987c2854f017c3e2429989560b843e442838026002c00882b684bf116415d42538e1a017c3dd41d18cfe074211dc2df0ddd08760ab833e80cb04141e283bd07861d0c3a0821d08162b043a3825304be15ec3a585710d1e205c141806505b6256c11d42838ada1cd212fc3c5077a1d0c1e18741043a102c560874704a62a9c15e85d9020a169426a825f00ca124413fc447063109ee1ab85b10679097e2ec840b0b4a13543a18ac10e8e094c55382bd06d20b6c11d82e5088e10ec23484230cce0cf440b895b0e950196205836900ca215a129c49d04a508763a683c30e820ef43a187390d8a097c5608747043a1c6441f8b7709ba0e9212fc74d07861d041de874306d20f141f28403081226b44e786a7108a0b2439b87190e6a092c2c6821d0ada1d4c3a3425387ee129c3a5421d8e9a15f41e18741077a1d0c1e2873902a610b43a5835707ee130424e88010ae2188426a84dd09da1a3c34882250d5e206429f89f70a1a0cec50585b480f707fc03d420592f6081410e8290849f092c15387f306d2211a0aac1550661093626f84f1067508f63b282238e362c3437f42178d361a4430b889704bd08562af85870b1215441c641f78232115c22881ff0b3e2c2c162837883e7161c5a141f18b1604643ba41ef8b1a094424d410386da0da408141e58b3607520f0c2cf01c20e2a0eac491013507365d084e3094e1a44400889715ad0066161801d003204420e3c0df071d06f606f828d136906ee24e8ae7114506e60ff847b08fa01d428341b38036154a0c9c57f0b020bfa0bec1190b51026e1b4809a82e32e6c4fb80bd158a0bfa0b5c4bd0ab20dac31f87c105a5058e1458457038219720a7c25915fa22a411f8241003e06ca09cc36d0ab2090c143873b04e224cc3b040f388161e04079838e824b071c22c837b0b65047e20b841d081615ec0fe40f9890a06ea05ac4550901025622b8094813b0d5c1b880771855026e17084a3012620b204ac20103c9024e0a7842880cf101c4854065953e26fc1c440598982047a027c50109f20042018c2891091001e07a80790512090c003827104da037c1d987830dbe1c9c0d58299053e0b62003c27b04fe073422b4003800604140258003012600341c8828b000e037402d80f901ea044c018804f06b21d1c24e844700ee016411b874b09ce0bbc15e84690cd61a0c4974059813a0cd4033843d061610aa027c03100b60a2c00380dd01ae1a1407c80f50372024c0018747001a0e4422b865908b2143c3a5850d094e139c2858681112e0d6424285db05ee05fc3034031800e037406b868505e2001c06e80d70d0a09342f8809300061d1c02d828b000e037406b868501f203d4126807f032600c43a6840b0372155c4b582bd009e07c410b817c809f12640bf817103de228c111866b0a1a1a0c2858ab0800f016c04980030e8e0a2c581812902c601fc0c980310e9a102c00383888063074c260816b0909001e2b285590be1000e049828b0006013c003874101ba1bd409480310812058c03240078a4e000c003845d01260a2c3a58059024a03d40b08b0e8007117404a80f101ea000c3a580590249000e08280030b6e1d0204ac45d001a0e4408281d30cae01dc04a80030951025604d845d01260a2c3a58059012a1a1412783f501ae0db44348123071202d40b084030271047e02d83628137024c145809a8127024c2db811e824b0a2c39080950d261a1208fc00d0772047c07a80e705161d1c0de807f00aa07540928457038219640fc874b0d8e21ec16d839c83ab003420e83b9023e039c0ea41bd801a10743a383b9023e03d407381bd03ab12642b7868f0c921abc1cc85490e6e298c12587a10a262ac20dec05b032706f40068391051623b40fb81f902fe0894390874b0836115c28785630f4104960068093023e03c41c8807700aa0a2c48082f50d0a06e41a24093823e041402580f501e200341c8828b00b612fc14188c500ee1a140d38093032607da08fc3f501f30a2c44e80f90d0a093c06b8869023e2e940a289b4823f01541b2811e81f30a2c02780dd024900c616b81a70061026e02a8163024d0036006856d01f20a2c1d88565013625241d68b0f084e058c5d2409b801a170404d845d08d5026e00685c105160ec42b1829b129214c444d409395f2026c592400d820a00343a18093022e012a049c4cb01be04ba006c12f001a16dc3e4407384560f82006c07300a6129c0064073825e024c03987708127016c2b4849d001901ce049828b016e037c03981150e8606e4026828b001a106424c88c50f91)) (q (ReplayFast.packedGroup 6 0x166440083230325071600981c484f712f44074221859e102c1c3413988ae090c09c87a5088a1d840bf851c838b0044005811581a61a2a05ac8151205005600a877900a61d2c122855b0ec5005605a87150ef200543f180530e960a7c1104015857602d438a828d0b221de413d8285002a0714281811501be0aba142c779048a02d4187871484f702d438a80690c021f6a0e2c27b038a2dda13dc499119608420e2c0b50e2a1de426a80530e9609144c48069061e005425f88ca816b02d43ed8447042207143f1879700be15c43488897103217d44c4819908d20bb42cc832315a902d615d805f0f8602d441584cb0ec502d602f87c3034a02d20e2c0530e9607141438762838b1de4029805f0e961f0c14f81c484eb069437041c5912a214441581c484430a341a4822084bb1db41c44221912a220400a41c587e609d208ac1a5048a09c201ec03d077e1d641e286ff022a1c6c0e287650426062c3af4213897e1ec20e2c1150e3600f41df875907721d6c36481c516d61e9c04b875e810b15c434d86910c2e225c04241c595822a9c3af82bd032e22b208ac03d0ea21b2407bc57915d500f61df875907721d6c1b483c50dfe124425180db01ee2a74343825f0426045401e81c50b660bac0f2838e84270f1437f83b90eb60efc3ac82790e36124406d86c904be084c24c837b08a21d8c3af8ba10322053e34d86910c2e225c0a74213878a1bfc1dc875b077e1d6413c871b06d2128c07b849105c20bcc17a821304ba0af416682210ebe01fc255819106b61d8c5d0869b17921a4213cc49101b60b8402d848501f2240432841278a2623ba032c0650df902a609380a90251098e1ab84bb0a89096e2b08a9d0509093e1ab857b0816037c2c7843b0aea0584215420983be1d020f9c4d50e25078e14f82450e922dbc2d389a10f0a2eda0bec7db0fba1efc3e4857b02e3102c1b4827a82d720640b840af865a18f2051c24716bd027e211843e812f21e434888970d36185c24e8085832e053a039c1a908a224b2017c70101461c5c04b8085005e1af438180af0dfa12242b9869b06ce1bec37f824b02d601cc38882ef013d05ae2c5844f0b4e1e1426740af812e028c38b829f0b1602142b9869b101a056454c86fb015e1bfa0afc4f709fe0602051c0850afa25cc04b40418ae61a4440c869b101a15f402084b106aa0aa204bc6ff012e1c5c04285730d22206447a84f30d36203435e870301460e7c37d40a38e02092c04b8717010a15cc348881911ea1354080871511661c442be897f07ca00bc0b587ec812f00bc2ec802f0816025c38880a30e2a057c37e80850ae61a6c30b86bd0e060ca40f180eb030a27420afc02f08160a5c017840b012e1c4427c817c815b13e413140a38af628da04bc02f0816025c38a857b06621354051825b0df9028e042802f032e03042b94097810a129c2b7869b0d22185c44b80970da61bf204bc70109ce0214253856f0d22225c017840b06ee09a437d80970bd60a1c37f409782fe067450d847107da0db45634085805e025c0af871503e6021437e801b0146102c0d987110e02162c22780ad0411028e0f9815f0e2a021437e8097005e028c12784cf079a06cc05b84190e21093e01787f306d207cc04280a3099e0ffc1c440a3810a1bf40f9815f0e2a093c04b802f0d7a13dc5a28711093a028a042c24f03e6057c38a8097005e09e415e808506d22a9c1c5840f099e0fb447b82ca84f3025c127802f02be1c540f98279099e13dc2058b450e221fcc20788f7115a05fc16583ed0a3a1bfa165c02f06d2091c22d85670ada1bfa13cc1f3012e00bc13c87f3154e0b343888447093a15c4348889708d2135414bc96f0e0109e60f9815f0e2a15ec12dc7490e01093e0f9815f0e2a025c01786fb049e1bf412d8297059615ec2a9827885971fcc55382cd04f10a5e20584cf0fe60da40f0829707da0ff4542824907421c441498b3111590a5e27b86fb08b6192c13cc711031a22b212dc701005e07cc15e8067049e1bf40af825b0e2207ec14b425b8df60b743488897012e279c34d880d0df613940f9824f0dfa0a7c2c58097094a00bc26a832505a6188c0ac8602849f1bec35e87030af20b720f9c717012e07cc37d857d049e0d1c388424f8e2e025c0f986fb094a15c434888190afa057c38a802f123e26b426a83e5059a253a0f9c71702be1c5404b802f03e61c4437f82cd010a0da42b6838b049e2a241f6424f8e2e15f40f98711012e057c38a802f0dfe0b340428aa706d20e2c2b684bd120e1bf412784fd17720f5415283ff0e020c4439f424f897a021423f863f07162a9c0bf80b707ca26e20f9c4ef012e12745bb408580ee1fcc042415f812e144c0af87b50e2d057e3808525012e00bc2c581f30e221bfc13c825b0882093c2d4815f0b4d09e614f82790df9096e04b802f045a162c16984d50942144c16541f38a4a00bc116809f012e128428981f304b60b2e241852c83e7102c2c582d313e205f62808a8d0301057e26384ce813f05f438a802f013e046416f87f306d21bfc38087ed049615b43a984ce813f1bec118809f0d7a1c0c38b898716ee188434884e909b2057c40c82cb135905f638a817d0e2e07cc16cc573171e1a420f9cb9f012d05f6220802f02fa0b643f983690fda133c2d18b4482fb05f40f984ce85b3) (ReplayFast.packedGroup 6 0x47627589b711e9027622a81a1114d026e20381b280d707ec0da87e2804b126425284ab095a009404d809d0fb61bac3c7806b0e8e04743ee800f0af2233208ec78f0dd6032c03587470f1e1bac3ed811b86ae074c4cb857d06ce1ab435d8acf149216544d689f7064e0bfc18289d1082e200c21e861d0ca501ae07787dd180a1f6c1ab807f03a601ac164811380c600ba035c57d0f1e1bac03f81d30d361a44406881900c629242ca89ad0e220c9c523806a81df090c03f87db08ae03bc1b58589080e0802077c00f077201fc08f80ef0df21ac416d835f072e2fb432740ef82be01fc0c0840f12de1dd2054c36b0b1214aa04ec09b095a129424c81ff0152027407782bb0fc601cc25b864703ed03be04d80a9013a12940ff845704de13ec0da836b019e1dea054c09d094a0094256849903a602a2067c24b185902a6161826f09aa23d43538845119a150a04dc025095a129404d81ff0ec61b243a880a9013a09bc4c184f513ca1534065c3b9008102a62568763094a1d9428c82cd0139026e255875e804b02a425684ab094a126401287cd0f9207fc04d87cf025e0b3447284d5044e241c27e8b9917061532063c2cd13060dac4838b988137129425580250f9212b4331809c804b129425684ab004a026c25284ad0cc606ac02f802f01820aba04dc45700fe1f6c1b4800f09460334092809b097203f42e78067005a0c4a012c4a5095a12ac012807f0fb61f741b4860f07ee0e9c3884025894a12640e9809d06d20b8430780248183115c170812501b6183c15c836f0c8a1ba2054c4ab094a12640e9875b0ebe124417081ff0a52229c04ec3b30355026625380ca80f7114424882e100f502461e181b08023031c0628740801f003c04c8735002215ec04e836b01321014048802f1052224454f83130b1e02dc08e811b02a205844f687890e35024604c87510d920244233809f877a1d6a04ec0990af6004420285530b9a1d6204cc57b002210140078589062e0274082809906d612340338891153e0d5c2c7872f087610941ee82a107fe258c0b24099813a0264007857b002210142a985cd0e821b7c3c187bb077a119a04ec011013a0f64212802f013215ec202855306ae0b941ae804b1052224454f8113023a070c189409d8af6004420281fc81330044211836f0ada02444d1802e812304140088405084616241b783e3001e15ec2d482a1026210fc04c8164801f15ec00884050aa6024420284230b120dbc1f1809f0b52051400780c0812300442bd84050aa6030404881050af6004420285890b521d241ab858f08762244212826704d60594038814b00da089c239877081230044202802f01221e5412740918af600442028553009500462bd815f012200442bd80c10af6004403f809d015204dc3a087270396012c112891c81531734008c09d0af6154c00882e8813b15ec04e855309f6102c17480cf07660fd436f878301ee1c9c25e827b0fd6098c0bf81eb033e07b418a8225046a2dc4017835d0151033e04e857b0aa6102c1d981de813b15ec1ab809d0816163c19e843b02e2052204ec09d0af603062e681de813b15ec060830d09ee055404e40c18af6060427f8091013b01fc2e687410096031420c40918bb20cc203fc5cd0f7d004e24e84a50e5900462bd835706f608ca005c013001600440e289ff056e0162007c29f001e04d2036c71d053e1ccc03687270e3e01fc04e83f9019e21fc40c80910b0a1cb414b84bb0181033e06f849901821cb4253849d08f20a5c3538845119a1ca41b48795085e0e2a060c0df01810276036872700fe037c04e8499003a1cb4060ca8505be1a2204ec06d0e4e01fc06f871d053e1ccc38f809d00a21cb42b880910d21027638e829f0e6601b439386c10e3e15c434880910e5a0dc404e82dd052d024640c89f71492225c27784790726165420081990a8e1424234407f8e3a0a7c399806d0d821c7c37d83a702a601fc2b8869b0d22203440c82a91492015e4fb822b00ad01fe39386c10e3e126400e872d06e20b342a6802505ba01dc14b8ac1120e10244ff4057867e13cc5bb405186d22a12014c38304e100760148733093a1c6c22b84a7052e0d5c24c845d11660b1435686a707ee185c42287290ae60ef437d80630e3202ec00e82bd0e3a125c29b805705ee12d40e48051062a03bc03f406388ae037c121828900622e1413e80f1035a1a5402882f6803b0ddc360869f032e02ec130823f04820af400e80b70b7e0e3c18d840313fd00a638d84a7052e0d5c24e849908ba15ec11980290e320b1417481970bb20fdc2d280cf08761ca426a818107b2030403387a5044215cc15a83bd0aaa1bea014c1750abe161c2e3858903ce27fc2a884ff081e0d4c19b838d0a8a00a4048806282eb115c12182eb03ce05d427b84ff01da101c1b582018e1214aa0bac5a70b4a0a7c207840713fe08043d4853702ea0812175c3770b990b962218b550045027e202809e82470b34458854080ab0d74094812300aa1e720b5c7f902d50b7e1b6837e85bb1284114406b8d22206434786af0afa26b419f806b079219f428b85b481a7037c06c80e101a60fb2165c3690945025618b83750129064e3fc80170ff22064132834316b2064a023c04706810a9e153871683a307440fc4297802a1cc2142c49d0ae21a4444b844708d2)))) (q (q (ReplayFast.packedGroup 6 0x134a02ac28b00a90076255801c81170ee40454009897a0022052c4a5053101ce0ff80728147123c0df4099846e0862035c45d00d50256070837c8123115c1f340878922036a041c56d056101ee121855a80f30054549406f8b9a0042029c3090e09010e2ac8aae8043096c0914005808600143cd86f700dd001603c80530042001400781b302ba15cc1f288db0d36185c2fe80c502860834130407982a60084194406f8042119a021c05f0022008402185730d22206400287ed157a158405b838512521354570404387ca03144bb4021800a017c00883c5077a00dc029822d00de010c01084eb0c2201e41f28153103501e60088ac10dc61ca416e823880df153420587ed157a158405b80ad0709010e1e2805f0022001401b8053077a08b416687cf02a622ac03d40178ada03f421383ac800b017c008806f0b2200143c786eb02a60314082825508ce010c00b83bd08161d7c34d817d0f922a9c3fe8871059e12e4071406f800a1e3c3758153018a1f7400b86ad11ea29244fb89ad064e0bfc10388030c3a0aa4115833e802f203430b82a904c2005c0a6405794c20402002c153018a00140cb85ca800b0014062805f0022015c1e283bd045a106402983f7001e1f3a02bc0c5058215ca027c7c90ebe1dd41b4856d1285012e008805f005d0126186828e805b0ecc0084027894a21f2012c4ad0451006e25386d88023006c2c8801100961efc00282090b7207a445985350c021a9c24c8b7d108a15cc1ab8091014a0b8407c82f5004e1a9425c87588023004436f8783003600b401282f9065a081c40186a711ea27dc2194011803600b40ad86df0f06009412a801104560aa42e5861b032a06143fc881911ce005c47a89f714920c9c2184025803600b42be87830dbe012439382c9004a1a6c3488801101a20642cb8327073d01263ac8741034a006c2c882090b72012428f8533054501263a084cb0036164410485b9097a112c0d281e901120d5c0d1807900de1b7421280490f7615b41b783cf075901260d2801b005a15f41c883bd00ee15cc4c08b250d220f9440c859509aa232c49e88eb0d4900b60178049005a0abc012872700361e0c36f8759001a0a2c1c8823b00ee032c02c40498092006c2be88010ae21a4440c87830dbe138402b4049803615c4310857d10021a4440c8597064e1e0c36f84e113ee0872016c01b0afa2e743b784ad09421c9c0b1875880371e0c36f87c50ede0124393801b001e0abc016802f0eb200340b184a1011900b601687410f8a006c00782af009e1efc2538ba1032e139c3388121020e085a027c7590f8a006c00780a7055e0124393876f009e12842e4404f8496162c22b85f90dca0de41d180b1012a020c1ba401b810e012c00d8049009e1c9a043c7830dbe0f142338741005b1f143b7829f00921784393401b844a012439387c50ede162c01680a7001e13ec25e801b0366151429e832b08220c5c1eb8087033e069c4bd86750539021e2c58a7d0f5a158c28d829c805b1f1402487270ede08b43a081a5053e091413982090b160abc47784fb02f21a7425e848b08c611fc208802d0c320f5c105408383fe0a8c22b852101aa087c14e404f805e056446d83b9001a1d62024c7c50ede162c02787bf08ee0a7c024826905a10126113876f08ee09143e2829f03be009402785710d22225c34d86050baa012c3df86df02ba0f1422085250eb2021c024818d0105021e14f81df004a15c434c86610d22225c34d86050b1610dc21a83e5083a25bc55987bb09aa14cc2b6849f06c101261e2804902fe09cc05b8a0d015d01260ee8049015d020e18e832108e1013e01287830dbe0f1c3e2876f053e091402780990106021c051813e81330a54136889303520452043c04f0eb2020c14480e481071f143b781df01061104027829f010e27c44b785010dba0abc122802503a602fc0178293144e27ac58f80910c3e0f7418385e7024e07ca043c245053e0ba431982030d4a06a4288404f8f8a1dbc0ef808308820a7c2c58133009e16ac1748453010e02ac58f40878ede1f1414f802516da2c7c059822f0eb20a242b6802f04a60ef451340838f8a003c01fc159004a21f2010c05f0f0600143c783a700421e5c01bc54d059a0d5c25d8c2b120e0a0c14785610bb9008602f8783000a1e3c29285d1077a1e1c1668ac1018a0f94473807b0d2221c2002c005078a1f2a00fc36906f6033417084a3082e039c21a810f06962692002c00500be1f2c1de8124800b13bc00f800508da014a00fc15d078a15cc34d86910baa28840c940058afa017c05c87cb077a00fc29285950d5a185c00b8265003e19e4010851706060012010c5950d5a185c00f801704ca1a9c33585d5101a1a8435786ab0b6a00141e58021006d00fe36f83f70dc5007e2a7854704b2118440040058c2e005c02f801f04b200fc0c480050bbe00de2be86770435007e40683fb0552185c00b85d50cf2195405c805f0a9602642ca86a10d4e1aac357866b108a15cc1e282f90842021c04185b50a2e0bf400f4021802e017c17d82f907f60aa40438083003f00dc0cd80c9003e008201bc23f0b7e00dc2378257021102e624e8447100215c42a5868f0d361a4406188170c2e206405c803b04ca0a12092c2ad0f061e1c0e6879703160fda08fc36b08060e22057c0af069d) (q (ReplayFast.packedGroup 6 0x6401780050e8e207434c86610d36203400286c50e72007c40e86990cc21a4444b869b0baa20340ae83c500ba0f942078407086e07540c083e913ae0284261808f09e20cfa02ec7fd154e02dc15e810b01ce0b2c24e8447037611a41078620803f0014362815d078a1d0c20e843502da19c4041401980de000400c8159003e01740358743119a1cd434d8003010d01ae037805d02b20e44040887900d61a6c0068087901a2a6438c408186d22a740ea80cd010e124433a825f01d101ae037873500bb0ddc02e806b06d2025404586c90101022e1b48377001a183c0458061093a111c34788170075025636887510117025c307408180d60ddc01e85730d360d9c38d809704f101ae02e875b00ba1e1c371800d00c215e4394405d82b20e441dc841d119a236c347869b0d32192430b866117f22fd404583e0803f00640008747003e1f2402e824b0ebd0176466869b101a1a64330868f0d5e1d7c20e83b90f1e1bac0ac836713ae05b4396808b07d601743d0401f80021d1c0378391003e1e3c37580f70e5a00343af4019800200643ba401f83aa0b8424885ac803301bc1bb8019003d018643c8a2f119a011e35f8728803f1cdc366806b0e3900663a7845f0005000600c806f0002007c04a8061050e045c023802f053e0f140ae87750d9a1d9c43c867111b61a6400a82250456198426080cb06020fa4069824d01021472030c0190002025400f875f093a111c43c868f102e00ec34c86610d22225c34d85fd0baa074c12a874f163e1d4411e829f02560f140ae895107d2026405b8111027a01840ed4099848a09cc115817f0602093447d4095803e01bc03d875f012a00bc14680df037a016c023876d0712054458185a10b46059c3388099002902561e2815d103a1a6c34c880d0baa198451083f10e9e025414f875b083a0eec21a816d07ca02ba023c89510a2034c589813e803f01bc00f8047053e1dd2058c1170ebd011e037801f008e034c44a82870ebd011e20580f315060674139401f801e005425385710d2e179c34888970bb2074c12a8ba909ce19c409c81530445000600c801f0002003c0238a2f0161011e00780b9005e1a6c40681530b5e2a6414b40018032031c05c802f00de20741e2815d0d1e1a6c34c8649101a17543308a2100020e4420e83bb17f210d40b683e5008e02be2d484410a4a020e4eb808b015d011e2c582150e3a02dc069810b141a05a40234001817201bc00085870b12071420788fe800302e4017881d0d3620340ae806f0002020c04ac1e507b5000600f80c7017201bc000802f02ba207434d880d01072a643944001805e207434d85d5101a05741e28369010602dc088810b13ae08ac1da800103b5007e39680c9017200bc34d85d50d321984070801f0026089c04a401f878a057407187db00de0dec00f80db0f91038e292844103e2078c3ba40e181921a5c2f3872d018e02e4017806f001e102c2ec82d3138a1f6c26a82310a5a144c1ed87c9077a257a06dc0ef0ebd032605c802f103a1cb400789c50ae1031e05c802f053e01b40a980c8817302e4063829f00da0564064ca990c3a21145178774818f02e403780df127e1c6c3af8227095609da05cc06f01be15d420581c700862a0c46a82bd0aa2031c49f827301721d7c0bf88ac818f01bc0078377053e01b43ba82690ef102e607985d905a609cc262816f05c60b9c14840b197420a5a00cc06f0fba032400c87330ae21a6c40680b9179a0ddc13480458fc602c402240b9819200642b8869b101a1ccc41c87168107287c1c5817f010502560ae83c512a1020e15e88ac803303243ee806f0ae21a5c2f3869b0baa074c37b83770172031c31082250eca221404a8ba90b761f8c31484c1022e1c5c06580d30d1a1474041817f0f9e22b40bd83bd09e20062065c19d16fd03263ee849d095602e439940c782a2054c0de8716817301ec3b2406b832212ac0a78570808b003c0168045006e1f72022c00f005a037c22e806b06da240c414838b057a05fc456804480d700b40358565048e0784346406b8fba037c0bb82710e6605fc2558571044e1a6c310860502a22512022c04508ba01ba022c00f0f361bdc0358733003a063411385710c421a6c0a881530c0a0d9c38b81dd0e9a037c022812901630a243b2406b801e102420180c71471013e1f2800f0a4a135419980b9009e1bdc3cd806b14721f740588733019200bc0a980c7014312740bd85710c42061c0cc869b045608342fe82f90282050c05085c28193013c00784d50172149403587dd01621ccc2608357066628e402d82f7057a032424e827e8193003c063c0910ec902c6255818d044e15c40bd86210d361a440ab8605112e07640c18438809f031c26a83e50afa164c35388450ae21a8c05c8333006e02c424e8013176e132426380c9005e0ef402740c9806e016403b85c10ebd02c626a857d0b261a9c42285710d5a1a8c06481d307ee00dc0058091013e00bc02d80a301621cd415e80bb0ebd028e02d828d037a028c1ae40c987ee00dc1ab80c9107e032c24c84ab0f920ef4089875e81930324065c01d0e59032625586eb0f1e0d9a063c0b90666003c20a40c58bda15c205fc24312f902e6201802c816707fc29540b186ae0dec17b40ad894e142a049c093075d02ae22d81ce814f1584063407580ea) (ReplayFast.packedGroup 6 0x563a88019002a102c06080b9012e01e416a40158032005404780930122025c029808301b202c2029c6ff018201e404b802502fe03ec3c5873508ca207200ac015009e013200ac02f0032025400a805307a10186030801480a71fcc1b480ff00a100f63b28003007a023c0bf857d04aa00dc15d84eb00ae08b408e813b0c1100f600186c9007a010200cc003000a00ba009c0190ae1000e009800300ca0304048809d00e6134405980530992141a032c01700c901c61d3802e80cb024c1bd80650092090c22b8025013a029426881c50166035418983d5165a18ba032c06500e201da000c6e7000102ce059800080930124000409b8136000201bc0370001029e0538000813b0274000402980520002010c021000101460288000819b09d400040cb950a0002039c073000103260d98000818f06e400040c184de000205fc1190001002600480008177122c00040b98a9a000205ac577000101a603480008163148c000407580ea0002057c1d7000102b61098000814b241c00040a3863e0002050c69d0001027e325800081330d340004097896e000204ac7ad0001024e0ff800081231144000408f895e0002046cabd000100ce019800081170dfc000408989960002043c5f3000102163bb800081070ce400040819192000203fc821000101f6560800080f727a4000407989f2000203bc47b000101c60d4800080df12ec000406b8a020002032c2d70001018e229800080c312f4000405f89f60002027c1a50001009616680008007004c3a6804f0002000c38c86c5004a0aec01b80010d8a01041dc80c10e85013e00080650ae61a4440c86c50082040401b82ba803b0dac06740178002037c36d40138e6a00461b88000801b15c43ff8ace8017267c04983a88003000400585250019002e000800b001b005c030400b8002018c009804f0016017c008800d07ee22cc353884500d6007429a406b8ae601ec04f405f80be018e0098001009e00bc031801d00c1018e005800d009e028c037400d801a0002027c04f002e0004030c5350025013e00582eb0002004c55c86a7108a00441d3802f009e28bc02d404f8b22013a02dc7270df601b403e871a801b1804009400b80260034005874b001e1d3445986a7108a016c032857280b7004c007874d11661a9c422805b0ae1002e009800d000215f403182970026062c04088b30d5a185c2be8063032e02ec2248261057a004405b838f0812100c005400d801a01ac000400d8002004c55c86a7108a2b4423a803d005e13bc15588bf001a0184008405b8026127441f805b0e6901ae2be801309de1ce43628735008220041dc8065001a20fa031c4ab03e9016e145805b0cb203d432b4059848e0ad2027c05b051a130406f81bd022e2c0c1c0832f0e42059c20981f900e20d6c0c7841f03a2121a026c6ff000a1cd200bc013094e01e2009c06b0fba004c3a3801715721a9c422804d000a23343af800d0e210136396801700261d1c03583aa802f013c3af80130e8e01fc00287110516016c2e0801700b2103403b82cf08ae070432c8b0b01ea0a0200bc75f009e004c3a380050e220a2c03587dd0afa005c0e0804d0ee9013e396806b0fba004c3a3878f0dd603dc1b9804f02362712027c98702d61a4200bc7db131206ba009c07f0026013c00b871101be0a3412e401780021e3c37580170f920ef423989810ae610041f7869110320f7a00bc001074e013c00983690f020674000815300ae1f6c3af80170111013e000878f0dd61cb411380250fb6013c3888153074e11cc013853a809f1d7c0098289016a037c5c28289038e1a54021817280270f94041840b0fba013c4d686a7108a15c424c80b10e5a004c3af89c506ae018a027c71102a6020c2018409176e102c3ee804f07ca26044d68057077a1ab435387db06ae1f24406884506d20aa42b88775044a12643af858d0a7e133405f4083810a020c3884085810a02c4396408582b22a643af861d04862114041871105120ec446687c881070e9c000408181021a6c0008b630ebe1e3c3758617101a02441ca872c8103000400285710ae600bc0408a2f010a001401785390e52020c048803c810b02040008571119a020e00e805b081a0af405d4081800215c424c85250dd61e3c3af845701221be439680a5119a046a035c59100010176146805b022e06f4010886701be051c3ee81030716078415e805d115a05fc068405d84922662027c04f0a0501562b2810500be004402a8249048e078408a4055800a1cdc002824b0e69007e0028742803700143a64019895a1ccc25387dd003200840164019895a1ccc25387dd09421c5c1538005095e06943a6400180de000400c87dd0e9a1bdc00d83770109006e3bd874d000a1c5c255849d0e66058c3b24019800201bc00c800f08160aec00f805d000a00bc2aa8725027e094400d86eb0f1e01542b8869b0ebe01ac1b3872c80d70014017800d011a1e8202ac06f001e102c002802f0e4a155409f821100d601bc2058005005e1c942aa813f001e084400d89c50e5a12642ba8389071e15642a886f1092601543af406b8036001401782f10ebd017600f800f057601bc2058747094e15c434b85e706ee09a45d480ad0e32143424287350496115c25981c10bf2125415f850e803f003c15d873700361dd200cc06f0002))) (q (q (ReplayFast.packedGroup 5 0x181401a8025036e00a4010879b017a0be2010c021000500a600184a5001a1d32012c005003a0024000811f10521c941c786d70aa2008c308877b054a07ba011c1d3130e1a6c30280350e7204343a64021894a003200ec0010026006e205808c8027000c00484a100561c6439986c10025002600080370575000600280010012037c04680cb010a168c1b6808b00fd006614680cc802f001406f802100da0212000c003000a0024000803f00ba1cca004c0031226000c00484a102b20062004c2bb0012017c00d80c90136103c015801713fd006e0028003015a1c62004c0050006000405687328003000401180028003000c6138005003a006c06f837700b6000c002829700d200240278061051a0004014805900ed006e001801b00472da4438401b8006001400d80dd07f20aec01184a501461354062402385760fe405b801f11ce1a442b88499000a037406b8001004a02640bf80328037006c15d83b90196014403780a68037006c01183b900560144394402b800602b40024023803e15cc409897313ae1a6c348854b0c2e206412c820f116d007e00282c70e310076082800480373004001401582a2008a002c003005e00140a98015094200661168620802b000c01382968017000c438868f102e144c2a7823f007204b2002c04b006e000c002802f078a01c40058015017e006405d8c0100d900660028071005e002c00a805f081e101c0e2801780c6027a00ac003005e0f14600873280170154292804f00c2002c05080d3011209cc14f874e8017002c04e80d2801702243b240058096000c01780150036003c1e280050016300438c400b805e005400d800f078a00142b986990cc21a6c406868f0d5e1b1439c815d009a002c00f841d086a05b41a582a9044a08ac1f5850d010d005601b802f078a001439c86c50081002e01280bf06d201f4028856d080e103c00580150506159c040802b161500562ae856300c603b2008cb85006203c40454003805a004400b803d00060094048808f012e02bc03380fa8027184438f82288007024c00c84570006095401e80150e661bdc3cd877b003a011c15d85790025011e049837b0092014a00ac003007a095400a80370576184408080570d821c7c3568617011e05fc4e880ea802b000c01e82550022005415d861105b20ee4023401586f6024c024803d04aa115c00880250d7e03041fc80a5002a1354351801d0c4900f601080108007004400b8739000500663a8803c802b03ec0634011802a1c0c002801500221ce200ac02f000a005400c8457017e024c060806b00f2019412180a901d9019603d801d0e6d014e03a80fb0169) (ReplayFast.packedGroup 3 0xf943028043071200d400887510451003e00280df0031003600280010012037c00d8005001600240008045000a000c25281d30002002406f811f001a071c02188290e4a1e641c486d716ee1544008808b0e9e1354055400b802e0026001801d016e002c2528009001e030c4c3854f0d1e205c01d8513056603da007c0030002003c20586c50e72002400584a5130e1a3c34b80270d5e179c0a88157000608c400085130a5e14b41a58321087a0e6c4fd400f8016008c004400b8006007405b80010026003c15d84a1003e030c43882410d36185c130802b0e3e0654005401d8002006c00e81d30012261c34d880d0c2e)) (q (ReplayFast.packedGroup 1 0x3400582310012003c25085250002037c08f85130b721d94297800705360d2c21580151531004600280030012003c00684a101be15c427580c50d36) (ReplayFast.packedGroup 0 0xb400280010012037c00d800300162bac00180050d2e179c34d880d0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h22 h28 h31 h32 h58 h59 h60 h63 h64 h100 h108 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1064,(R u14 Z2349 14),Z3501⟩,⟨Z334,Z1391,Z2594,Z3827⟩,⟨Z541,(R u37 Z1880 37),Z2796,(R Z3944 u29 29)⟩,⟨Z866,(R Z2142 u58 58),(R u57 Z3111 57),Z4084⟩⟩,⟨⟨Z61,(R u71 Z1174 71),(R Z2404 u15 15),Z3619⟩,⟨(R u1 Z392 1),(R (R (R Z1547 u78 78) u86 86) u96 96),(R u60 Z2652 60),Z3873⟩,⟨(R Z594 u108 108),(R u37 Z1908 37),(R Z2856 u127 127),Z3986⟩,⟨Z899,Z2207,Z3200,Z4115⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1245 57),(R Z2486 u108 108),Z3706⟩,⟨Z450,Z1732,(R u100 Z2692 100),Z3899⟩,⟨(R (R u14 Z676 14) u30 30),(R u37 (R u7 Z1974 7) 37),Z2909,Z4025⟩,⟨Z952,Z2236,Z3319,Z4135⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2545,Z3762⟩,⟨Z486,(R u100 Z1799 100),(R u22 Z2762 22),Z3922⟩,⟨Z791,(R u57 Z2067 57),(R u121 Z2942 121),(R Z4045 u27 27)⟩,⟨Z999,(R u101 Z2322 101),Z3384,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1073 u69 69) u86 86),Z2366,Z3531⟩,⟨(R u7 Z341 7),Z1423,Z2636,Z3833⟩,⟨(R Z567 u28 28),(R u101 Z1890 101),(R Z2804 u86 86),Z3950⟩,⟨Z873,(R (R Z2166 u108 108) u122 122),(R u121 Z3137 121),Z4088⟩⟩,⟨⟨(R u65 Z66 65),(R u22 Z1195 22),(R Z2432 u127 127),Z3635⟩,⟨(R u65 Z415 65),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2660,Z3877⟩,⟨(R Z598 u108 108),(R u101 Z1932 101),Z2869,Z3991⟩,⟨Z910,(R Z2217 u108 108),(R Z3207 u122 122),Z4119⟩⟩,⟨⟨Z158,(R u121 Z1271 121),(R u57 Z2493 57),Z3716⟩,⟨Z454,(R u100 Z1750 100),(R u101 Z2734 101),(R Z3905 u27 27)⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57),Z4029⟩,⟨Z961,(R u37 Z2278 37),Z3328,Z4141⟩⟩,⟨⟨(R u7 Z306 7),Z1328,(R Z2562 u58 58),Z3776⟩,⟨Z497,(R u100 Z1848 100),Z2767,Z3926⟩,⟨Z811,(R u121 Z2093 121),(R u121 Z3039 121),(R Z4052 u29 29)⟩,⟨Z1005,(R u14 Z2333 14),Z3390,Z1005⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u22 Z1092 22),(R Z2377 u78 78),Z3566⟩,⟨(R u71 Z363 71),(R (R Z1443 u96 96) u124 124),Z2643,Z3859⟩,⟨(R Z572 u28 28),(R u101 Z1896 101),(R u63 Z2808 63),Z3954⟩,⟨Z879,Z2170,Z3158,Z4092⟩⟩,⟨⟨Z87,(R u32 Z1200 32),(R Z2458 u64 64),Z3651⟩,⟨(R u65 Z428 65),(R u37 (R u1 Z1677 1) 37),(R u100 Z2676 100),Z3881⟩,⟨Z641,(R u101 Z1937 101),(R Z2885 u64 64),Z3995⟩,⟨Z917,(R Z2221 u108 108),(R u63 (R u31 Z3227 31) 63),Z4123⟩⟩,⟨⟨(R u100 Z182 100),(R u121 Z1279 121),(R u121 Z2516 121),Z3737⟩,⟨(R u14 Z458 14),(R u100 Z1754 100),(R u101 Z2745 101),Z3911⟩,⟨Z758,(R u100 Z2048 100),(R u57 Z2928 57),(R Z4036 u27 27)⟩,⟨Z969,(R u101 Z2304 101),Z3336,Z4147⟩⟩,⟨⟨(R u71 Z321 71),(R Z1338 u122 122),(R Z2567 u58 58),Z3787⟩,⟨Z522,(R u100 Z1867 100),(R u22 Z2772 22),Z3930⟩,⟨(R u65 Z843 65),(R u121 Z2106 121),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),(R Z4057 u29 29)⟩,⟨Z1017,Z2341,Z3430,Z1017⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1161 71),Z2383,Z3613⟩,⟨(R u71 Z369 71),(R Z1496 u95 95),Z2647,Z3863⟩,⟨Z578,(R u101 (R Z1904 u69 69) 101),Z2833,Z3981⟩,⟨(R u22 Z883 22),(R Z2193 u59 59),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4096⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1229 u86 86) u96 96),Z2464,Z3689⟩,⟨Z443,(R u101 (R u65 Z1703 65) 101),(R u100 Z2683 100),Z3885⟩,⟨(R (R Z649 u69 69) u78 78),Z1958,Z2902,Z4020⟩,⟨Z945,(R u60 Z2229 60),(R (R (R Z3312 u96 96) u124 124) u127 127),Z4129⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2529 121),Z3756⟩,⟨Z476,Z1763,Z2755,Z3918⟩,⟨(R u32 (R u14 Z774 14) 32),(R u100 Z2055 100),(R u121 Z2937 121),(R Z4041 u27 27)⟩,⟨(R Z992 u28 28),(R u101 Z2313 101),Z3352,Z4153⟩⟩,⟨⟨(R u71 Z330 71),Z1387,(R Z2589 u122 122),Z3821⟩,⟨Z529,(R u37 Z1873 37),Z2784,Z3936⟩,⟨(R u65 Z854 65),Z2132,(R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64),(R Z4061 u29 29)⟩,⟨Z1021,(R u14 Z2345 14),Z3445,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1067,Z2356,Z3510⟩,⟨(R u7 Z337 7),(R Z1392 u95 95),(R Z2615 u59 59),Z3828⟩,⟨Z545,(R u37 Z1885 37),(R Z2801 u86 86),Z3946⟩,⟨Z868,(R Z2143 u58 58),(R u63 (R u57 Z3116 57) 63),Z4085⟩⟩,⟨⟨(R u65 Z63 65),(R Z1177 u95 95),Z2409,Z3620⟩,⟨(R u1 Z395 1),(R (R (R Z1550 u78 78) u86 86) u96 96),Z2654,Z3874⟩,⟨(R Z595 u108 108),(R u37 Z1910 37),(R Z2858 u127 127),Z3988⟩,⟨Z904,Z2211,Z3204,Z4116⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1265 121),(R Z2487 u108 108),Z3708⟩,⟨(R u14 Z451 14),(R Z1734 u36 36),Z2700,Z3900⟩,⟨(R (R u14 Z678 14) u30 30),(R u101 (R u71 Z1988 71) 101),Z2910,Z4026⟩,⟨Z954,(R u60 Z2239 60),Z3321,Z4136⟩⟩,⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z1317,Z2547,Z3763⟩,⟨(R Z487 u78 78),Z1817,Z2764,Z3923⟩,⟨Z802,(R u57 Z2070 57),(R u121 Z2943 121),(R Z4046 u27 27)⟩,⟨Z1000,Z2325,Z3385,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1074 u69 69) u86 86),Z2367,Z3534⟩,⟨(R u7 Z342 7),Z1428,Z2639,Z3835⟩,⟨(R Z569 u28 28),(R u101 Z1891 101),(R Z2805 u86 86),Z3951⟩,⟨(R u22 Z875 22),(R (R Z2167 u108 108) u122 122),(R u121 Z3138 121),Z4089⟩⟩,⟨⟨(R u65 Z69 65),(R u32 (R u22 Z1196 22) 32),(R Z2434 u127 127),Z3641⟩,⟨(R u65 Z418 65),Z1659,(R u60 Z2662 60),Z3878⟩,⟨Z599,(R u101 Z1933 101),(R Z2880 u64 64),Z3992⟩,⟨(R Z911 u86 86),(R Z2218 u108 108),(R Z3209 u122 122),Z4120⟩⟩,⟨⟨(R Z163 u36 36),(R u121 Z1274 121),(R u57 Z2497 57),Z3719⟩,⟨Z455,(R u100 Z1751 100),(R u101 Z2736 101),(R Z3906 u27 27)⟩,⟨(R u71 Z742 71),Z2011,(R u57 Z2925 57),Z4030⟩,⟨Z964,(R u37 Z2287 37),Z3331,Z4142⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),Z1331,(R Z2563 u58 58),Z3778⟩,⟨(R (R Z514 u15 15) u27 27),(R u100 Z1860 100),(R u22 Z2768 22),Z3927⟩,⟨(R u1 Z814 1),(R u121 Z2096 121),(R u121 Z3040 121),(R Z4054 u29 29)⟩,⟨Z1007,Z2335,Z3424,Z1007⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u22 Z1098 22) u30 30),(R Z2379 u78 78),Z3568⟩,⟨(R u71 Z365 71),(R (R Z1445 u96 96) u124 124),Z2644,Z3860⟩,⟨Z573,(R u101 Z1898 101),(R u63 Z2811 63),Z3955⟩,⟨Z880,Z2175,(R (R Z3179 u58 58) u64 64),Z4093⟩⟩,⟨⟨Z88,(R u32 Z1202 32),(R Z2459 u64 64),Z3663⟩,⟨(R u65 Z431 65),(R u37 (R u1 Z1678 1) 37),Z2677,Z3882⟩,⟨Z644,(R u101 Z1939 101),Z2887,Z3997⟩,⟨Z921,Z2224,(R u63 (R u31 Z3231 31) 63),Z4124⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1280 121),(R u121 Z2519 121),Z3752⟩,⟨(R u14 Z459 14),Z1755,Z2748,Z3912⟩,⟨(R u32 (R u14 Z770 14) 32),(R u100 Z2049 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4037 u27 27)⟩,⟨Z970,(R u101 Z2307 101),Z3337,Z4148⟩⟩,⟨⟨(R u71 Z322 71),(R Z1339 u122 122),Z2574,Z3789⟩,⟨Z523,(R (R u100 Z1868 100) u108 108),(R u22 Z2773 22),Z3931⟩,⟨(R u65 Z845 65),(R u121 Z2109 121),(R (R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60) u64 64),(R Z4058 u29 29)⟩,⟨Z1018,(R u14 Z2342 14),Z3437,Z1018⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u71 Z1165 71),(R u63 Z2385 63),Z3615⟩,⟨(R u71 Z370 71),Z1498,Z2648,Z3864⟩,⟨Z583,Z1905,Z2836,(R Z3982 u27 27)⟩,⟨Z884,(R Z2194 u59 59),Z3192,Z4099⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1232 u86 86) u96 96),(R Z2482 u108 108),Z3691⟩,⟨Z444,(R u101 (R u65 Z1704 65) 101),(R u100 Z2685 100),Z3886⟩,⟨(R u14 Z663 14),(R u37 (R u7 Z1962 7) 37),Z2906,Z4021⟩,⟨Z947,Z2230,(R (R (R Z3313 u96 96) u124 124) u127 127),Z4132⟩⟩,⟨⟨(R u100 Z187 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z2532 121),Z3758⟩,⟨Z480,Z1765,(R u22 Z2757 22),Z3919⟩,⟨(R u32 Z775 32),(R u100 Z2056 100),(R u121 Z2938 121),(R Z4042 u27 27)⟩,⟨(R Z995 u28 28),(R u101 Z2316 101),Z3353,Z4154⟩⟩,⟨⟨(R u71 Z331 71),(R Z1388 u95 95),(R Z2591 u122 122),Z3823⟩,⟨Z535,(R u37 Z1875 37),Z2790,Z3940⟩,⟨(R u65 Z856 65),(R Z2138 u58 58),Z3105,(R Z4063 u29 29)⟩,⟨Z1022,Z2346,Z3446,Z1022⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1070 u69 69) u86 86),Z2358,Z3515⟩,⟨(R u7 Z339 7),(R Z1393 u95 95),(R Z2616 u59 59),Z3829⟩,⟨Z546,(R u37 (R Z1888 u5 5) 37),(R Z2802 u86 86),Z3947⟩,⟨(R u22 Z869 22),Z2148,(R u63 (R u57 Z3117 57) 63),Z4086⟩⟩,⟨⟨(R u65 Z64 65),Z1182,Z2412,Z3632⟩,⟨(R u1 Z398 1),(R (R (R Z1552 u78 78) u86 86) u96 96),(R u60 Z2656 60),Z3875⟩,⟨(R Z596 u108 108),(R u37 Z1911 37),Z2859,Z3989⟩,⟨Z905,Z2213,(R Z3205 u122 122),Z4117⟩⟩,⟨⟨Z141,(R u121 Z1268 121),Z2488,Z3710⟩,⟨(R u14 Z452 14),(R Z1735 u36 36),(R u101 Z2729 101),Z3903⟩,⟨(R u71 Z733 71),(R u101 (R u71 Z1997 71) 101),Z2911,Z4027⟩,⟨Z956,(R u60 Z2242 60),Z3322,Z4138⟩⟩,⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),Z1325,Z2548,Z3764⟩,⟨(R Z488 u78 78),(R u100 Z1845 100),Z2765,Z3924⟩,⟨(R (R Z805 u78 78) u96 96),(R u57 Z2074 57),(R u121 Z2944 121),(R Z4048 u27 27)⟩,⟨Z1001,Z2329,Z3386,Z1001⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u22 Z1088 22),Z2369,Z3563⟩,⟨(R u7 Z343 7),Z1434,Z2641,Z3854⟩,⟨(R Z570 u28 28),(R u101 Z1892 101),Z2806,Z3952⟩,⟨(R u22 Z877 22),(R Z2168 u122 122),(R u121 Z3149 121),Z4090⟩⟩,⟨⟨(R u65 Z70 65),(R u32 (R u22 Z1197 22) 32),Z2435,Z3644⟩,⟨(R u65 Z421 65),(R u37 (R u1 Z1666 1) 37),(R u60 Z2665 60),Z3879⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R u101 Z1934 101),(R Z2881 u64 64),Z3993⟩,⟨(R Z913 u86 86),(R Z2219 u108 108),(R Z3210 u122 122),Z4121⟩⟩,⟨⟨(R Z164 u36 36),(R u121 Z1276 121),(R u57 Z2499 57),Z3722⟩,⟨Z456,(R u100 Z1752 100),(R u101 Z2738 101),(R Z3907 u29 29)⟩,⟨(R u71 Z746 71),(R Z2033 u36 36),(R u57 Z2926 57),Z4032⟩,⟨Z966,(R u37 Z2294 37),Z3333,Z4143⟩⟩,⟨⟨(R u71 Z319 71),(R Z1336 u122 122),(R Z2565 u58 58),Z3780⟩,⟨(R (R Z519 u15 15) u27 27),(R (R u100 Z1865 100) u108 108),Z2770,Z3928⟩,⟨(R u1 Z819 1),(R u121 Z2100 121),(R u121 Z3041 121),(R Z4055 u29 29)⟩,⟨Z1008,(R u14 Z2336 14),Z3425,Z1008⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u22 Z1102 22) u30 30),(R Z2380 u78 78),Z3569⟩,⟨(R u71 Z367 71),(R (R Z1446 u96 96) u124 124),Z2645,Z3861⟩,⟨Z574,(R u101 Z1899 101),(R u63 Z2817 63),Z3956⟩,⟨(R u22 Z881 22),Z2188,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4094⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1215,(R Z2460 u64 64),Z3665⟩,⟨Z436,(R u101 (R u65 Z1692 65) 101),(R u100 Z2679 100),Z3883⟩,⟨(R (R Z646 u69 69) u78 78),(R u101 Z1940 101),Z2896,(R Z4017 u27 27)⟩,⟨(R (R Z938 u23 23) u27 27),(R u60 Z2226 60),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4125⟩⟩,⟨⟨Z184,Z1288,(R u121 Z2523 121),Z3753⟩,⟨Z469,Z1757,Z2753,Z3913⟩,⟨(R u14 Z771 14),Z2051,(R u121 Z2935 121),(R Z4039 u27 27)⟩,⟨Z971,(R u101 Z2310 101),Z3339,Z4149⟩⟩,⟨⟨(R u71 Z327 71),(R Z1340 u122 122),Z2586,Z3791⟩,⟨Z525,(R (R u100 Z1869 100) u108 108),Z2780,Z3932⟩,⟨(R u65 Z849 65),Z2112,(R u60 (R (R (R Z3076 u28 28) u58 58) u59 59) 60),(R Z4059 u29 29)⟩,⟨Z1019,Z2343,Z3439,Z1019⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1167 71),(R u63 Z2388 63),Z3616⟩,⟨Z386,(R Z1499 u95 95),(R u60 Z2649 60),Z3866⟩,⟨Z584,(R u37 Z1906 37),Z2839,(R Z3983 u29 29)⟩,⟨Z892,(R Z2195 u59 59),Z3194,Z4100⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1235,(R Z2483 u108 108),Z3696⟩,⟨(R u14 Z446 14),Z1712,Z2686,Z3895⟩,⟨(R (R u14 Z673 14) u30 30),(R u37 (R u7 Z1971 7) 37),Z2907,Z4023⟩,⟨Z948,(R u60 Z2233 60),(R (R (R Z3315 u96 96) u124 124) u127 127),Z4133⟩⟩,⟨⟨Z188,(R (R Z1312 u28 28) u58 58),Z2541,Z3759⟩,⟨Z481,(R Z1787 u36 36),Z2758,Z3920⟩,⟨(R u32 Z777 32),Z2057,(R u121 Z2939 121),(R Z4043 u27 27)⟩,⟨(R Z996 u28 28),(R u101 Z2317 101),Z3359,Z4156⟩⟩,⟨⟨(R u71 Z332 71),(R Z1389 u95 95),(R Z2592 u122 122),Z3824⟩,⟨Z538,(R u37 Z1876 37),Z2791,Z3942⟩,⟨Z859,(R Z2140 u58 58),(R u63 (R u57 Z3106 57) 63),Z4082⟩,⟨Z1023,(R u14 Z2347 14),Z3458,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1072 u69 69) u86 86),Z2361,Z3530⟩,⟨(R u7 Z340 7),Z1422,(R Z2618 u59 59),Z3830⟩,⟨Z559,(R u101 Z1889 101),(R Z2803 u86 86),Z3949⟩,⟨(R u22 Z871 22),(R (R Z2164 u108 108) u122 122),(R u121 Z3136 121),Z4087⟩⟩,⟨⟨(R u65 Z65 65),(R u32 (R u22 Z1193 22) 32),Z2415,Z3633⟩,⟨(R u1 Z401 1),(R u32 (R u31 Z1614 31) 32),(R u60 Z2658 60),Z3876⟩,⟨(R Z597 u108 108),(R u37 Z1913 37),Z2860,Z3990⟩,⟨Z906,Z2214,(R Z3206 u122 122),Z4118⟩⟩,⟨⟨Z155,(R u121 Z1270 121),(R u57 Z2490 57),Z3713⟩,⟨(R u14 Z453 14),(R u100 Z1749 100),(R u101 Z2732 101),Z3904⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57),Z4028⟩,⟨Z958,Z2276,Z3327,Z4140⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z1326,Z2554,Z3775⟩,⟨Z493,(R u100 Z1847 100),(R u22 Z2766 22),Z3925⟩,⟨(R (R Z808 u78 78) u96 96),Z2086,(R (R u121 Z2945 121) u122 122),(R Z4051 u29 29)⟩,⟨Z1002,Z2332,Z3388,Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u22 Z1089 22),Z2372,Z3564⟩,⟨(R u7 Z344 7),(R (R Z1442 u96 96) u124 124),Z2642,Z3858⟩,⟨(R Z571 u28 28),(R u101 Z1895 101),Z2807,Z3953⟩,⟨Z878,(R (R Z2169 u108 108) u122 122),(R u121 Z3150 121),Z4091⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1199 32),(R Z2456 u64 64),Z3645⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1672 1) 37),Z2674,Z3880⟩,⟨Z637,(R u101 Z1936 101),(R Z2884 u64 64),Z3994⟩,⟨(R Z915 u86 86),(R Z2220 u108 108),(R u63 (R u31 Z3226 31) 63),Z4122⟩⟩,⟨⟨Z181,(R u121 Z1277 121),(R u57 Z2503 57),Z3724⟩,⟨(R u14 Z457 14),(R u100 Z1753 100),(R u101 Z2742 101),(R Z3908 u29 29)⟩,⟨(R u71 Z749 71),(R Z2034 u36 36),(R u57 Z2927 57),(R (R Z4034 u27 27) u29 29)⟩,⟨Z968,Z2299,Z3335,Z4145⟩⟩,⟨⟨(R u71 Z320 71),(R Z1337 u122 122),(R Z2566 u58 58),Z3784⟩,⟨Z520,(R (R u100 Z1866 100) u108 108),(R u22 Z2771 22),Z3929⟩,⟨(R u65 Z840 65),(R u121 Z2102 121),(R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64),(R Z4056 u29 29)⟩,⟨Z1009,(R u14 Z2339 14),Z3427,Z1009⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1158 71),Z2382,Z3570⟩,⟨(R u71 Z368 71),(R Z1495 u95 95),Z2646,Z3862⟩,⟨Z575,(R u101 Z1901 101),(R Z2829 u23 23),Z3958⟩,⟨(R u22 Z882 22),(R Z2191 u59 59),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4095⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1227,(R Z2461 u64 64),Z3670⟩,⟨Z440,(R u101 (R u65 Z1698 65) 101),Z2680,Z3884⟩,⟨(R (R Z647 u69 69) u78 78),Z1957,Z2899,(R Z4018 u29 29)⟩,⟨(R (R Z943 u23 23) u27 27),Z2227,Z3304,Z4128⟩⟩,⟨⟨(R u100 Z185 100),Z1296,(R u121 Z2525 121),Z3754⟩,⟨Z470,Z1758,Z2754,Z3914⟩,⟨(R u32 (R u14 Z772 14) 32),(R u100 Z2054 100),(R u121 Z2936 121),(R Z4040 u27 27)⟩,⟨(R Z991 u28 28),(R u101 Z2311 101),Z3351,Z4151⟩⟩,⟨⟨(R u71 Z328 71),Z1375,(R Z2588 u122 122),Z3820⟩,⟨Z526,(R (R u100 Z1870 100) u108 108),Z2781,Z3935⟩,⟨(R u65 Z853 65),Z2117,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z4060 u29 29)⟩,⟨Z1020,(R u14 Z2344 14),Z3443,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1171 71),(R u63 Z2394 63),Z3617⟩,⟨(R u1 Z389 1),Z1533,Z2651,Z3868⟩,⟨Z593,(R u37 Z1907 37),Z2845,Z3985⟩,⟨Z894,(R Z2196 u59 59),Z3199,Z4114⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1244 57),(R Z2484 u108 108),Z3701⟩,⟨(R u14 Z447 14),Z1729,(R u100 Z2689 100),Z3896⟩,⟨(R (R u14 Z675 14) u30 30),(R u37 (R u7 Z1973 7) 37),Z2908,Z4024⟩,⟨Z950,(R u60 Z2235 60),Z3317,Z4134⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R (R Z1313 u30 30) u58 58),Z2542,Z3760⟩,⟨Z482,(R Z1788 u36 36),(R u22 Z2760 22),Z3921⟩,⟨(R u32 Z778 32),Z2064,(R u121 Z2940 121),(R Z4044 u27 27)⟩,⟨Z997,(R u101 Z2320 101),Z3382,Z4158⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1390 u95 95),(R Z2593 u122 122),Z3826⟩,⟨Z540,(R u37 Z1879 37),Z2793,(R Z3943 u27 27)⟩,⟨Z864,(R Z2141 u58 58),(R u57 Z3110 57),Z4083⟩,⟨Z1060,(R u14 Z2348 14),Z3500,Z1060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
