import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2462515 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 26941055115281) (lf 139103322218653) (lf 3326221)) (node (lf 5704425491) (lf 12953493661) (lf 61029808136231) (lf 3342663)) (node (lf 106113677893777) (lf 15436677319) (lf 130307497500845) (lf 3391869)) (node (lf 15503515811) (lf 121510330785989) (lf 17114816731) (lf 138550948364346))) (node (node (lf 13221798021) (lf 12550840499) (lf 140202833862875) (lf 3277083)) (node (lf 98966516703364) (lf 69823350956063) (lf 57731273498665) (lf 3473749)) (node (lf 15235113123) (lf 876635) (lf 974931) (lf 123155772080156)) (node (lf 8560118009301034123428) (lf 16711950553) (lf 1153060609606910172) (lf 138551887888456))) (node (node (lf 24740957888517) (lf 1564857) (lf 6913040483) (lf 3244331)) (node (lf 14631256219) (lf 175926223028272) (lf 128108474212521) (lf 3514795)) (node (lf 55528894341157) (lf 100344827939109294114897932) (lf 8523817079) (lf 1376296)) (node (lf 129205167022243) (lf 14967070931) (lf 1148555359906676926) (lf 1867876))) (node (node (lf 5436088337) (lf 11585104751532957909034) (lf 59930430971941) (lf 3440955)) (node (lf 6375858207) (lf 11953940565911115702276) (lf 16846250155) (lf 3482023)) (node (lf 99517413499013) (lf 1728595) (lf 136904768684216) (lf 105565196386356)) (node (lf 7449485359) (lf 53332555702301) (lf 3195139) (lf 7449485359)))) (node (node (node (lf 2483101701) (lf 97318524526761) (lf 139103053652125) (lf 3260687)) (node (lf 3557007381) (lf 16980123805) (lf 108203214782563847118569510) (lf 3244363)) (node (lf 105563922071696) (lf 57729796874309) (lf 69826438324327) (lf 3506557)) (node (lf 22542605918217) (lf 990910679573217476) (lf 9372081034554964132026) (lf 125357211287616))) (node (node (lf 2751602697) (lf 1482805) (lf 1843297) (lf 3440925)) (node (lf 153933775536136) (lf 12953575611) (lf 66527500738633) (lf 3195229)) (node (lf 29139809902627) (lf 1925339) (lf 1007667) (lf 136349911810076)) (node (lf 8560118009301034107016) (lf 136903762026697) (lf 69826975096895) (lf 126458065109076))) (node (node (lf 148437157003280) (lf 104465954128038) (lf 6913024035) (lf 3457325)) (node (lf 10478164982626875818004) (lf 175926222913568) (lf 1925227) (lf 3457381)) (node (lf 95119098552483) (lf 15906480325) (lf 2039929) (lf 102266124582956)) (node (lf 26941055131661) (lf 9224371956933029675162) (lf 141304358969569) (lf 1884262))) (node (node (lf 14026940553) (lf 9224227823600260169882) (lf 13134550210374361710628) (lf 3375425)) (node (lf 4362346527) (lf 125908377215173) (lf 68726792478765) (lf 3277175)) (node (lf 6641602578041397330052) (lf 1745107) (lf 8523849851) (lf 125356405981236)) (node (lf 7449600047) (lf 68725718491165) (lf 3285391) (lf 7449600047)))) (node (node (node (lf 4630683653) (lf 864788446912544912) (lf 9298154428528259072156) (lf 3375385)) (node (lf 5704687637) (lf 16979959965) (lf 1071984270166999238) (lf 3457357)) (node (lf 2885984291) (lf 12101532530700077006856) (lf 1648386740300103726) (lf 3408255)) (node (lf 57727112224777) (lf 990910679573102740) (lf 208915598884956) (lf 138551351017536))) (node (node (lf 9740205152083120300036) (lf 1387137825643986964) (lf 1585320401323032608) (lf 3178789)) (node (lf 153933775536136) (lf 140200686117039) (lf 136904835916005) (lf 3244383)) (node (lf 55528894275619) (lf 6241787981) (lf 13651140118577370775602) (lf 98967321215016)) (node (lf 58826892337187) (lf 6241869907) (lf 14093884496544902398014) (lf 139652204838996))) (node (node (lf 1140957193) (lf 12953526441) (lf 15772475619) (lf 3309873)) (node (lf 14832378013) (lf 55530505183301) (lf 8255299691) (lf 3408231)) (node (lf 125905692565667) (lf 53331750395977) (lf 206716307161192) (lf 123156845821996)) (node (lf 11068262641749675245580) (lf 53332555816989) (lf 141304224751809) (lf 2031736))) (node (node (lf 1812111379) (lf 16980123835) (lf 130307497681093) (lf 3506497)) (node (lf 4362346525) (lf 125907840311429) (lf 68726792233005) (lf 3424633)) (node (lf 56628003282983) (lf 51132995624981) (lf 8523833451) (lf 138550545711156)) (node (lf 16040452267) (lf 123709890977949) (lf 3416479) (lf 16040452267)))) (node (node (node (lf 13221568645) (lf 3557187603) (lf 69825498701855) (lf 3490073)) (node (lf 99516339626117) (lf 35738356244527) (lf 1071983720075411622) (lf 3227987)) (node (lf 11208532131) (lf 7969930299079227113608) (lf 131407344877742) (lf 102265050841116)) (node (lf 10920940888539839889416) (lf 15101272277) (lf 16980599021) (lf 125357748158536))) (node (node (lf 92368641532036) (lf 12416622741) (lf 9445746397716005191840) (lf 3424553)) (node (lf 50031738740763) (lf 1144019871287689390) (lf 136904835915945) (lf 3375457)) (node (lf 29139809902597) (lf 7315497029) (lf 1859795) (lf 116559507521576)) (node (lf 10994736881380318601250) (lf 104576584825608357357961242) (lf 1153061709118554334) (lf 136354475212896))) (node (node (lf 2214731785) (lf 136902151184565) (lf 1876069) (lf 3473717)) (node (lf 4228128799) (lf 55531042086981) (lf 16846266603) (lf 3211631)) (node (lf 125905692598437) (lf 123709085556937) (lf 136904835801273) (lf 136350985551916)) (node (lf 11879686315) (lf 53332555767885) (lf 1157564759124213952) (lf 139654620758136))) (node (node (lf 5570256915) (lf 12550774941) (lf 1044961022799544484) (lf 3195205)) (node (lf 4362346513) (lf 1026932878649892996) (lf 130307900350637) (lf 3539321)) (node (lf 127004935774371) (lf 1531270608053633044) (lf 16980599019) (lf 123157785346106)) (node (lf 26941189365801) (lf 139103322218709) (lf 3547567) (lf 26941189365801))))) (node (node (node (node (lf 1335429) (lf 35737416605713) (lf 139103053717709) (lf 3162383)) (node (lf 29139004465171) (lf 16980123829) (lf 108203214782563847118798918) (lf 3490121)) (node (lf 123705863938193) (lf 1646665) (lf 139104127393965) (lf 3416479)) (node (lf 15503581351) (lf 121510330785941) (lf 17114816699) (lf 109964048269376))) (node (node (lf 1122313) (lf 1532083) (lf 17114603743) (lf 3326235)) (node (lf 116558702747780) (lf 69823216705583) (lf 66527500755017) (lf 3490133)) (node (lf 8338730055520019054755) (lf 181426532859980) (lf 974899) (lf 125354795368476)) (node (lf 8560081976655523119240) (lf 16711885001) (lf 2089087) (lf 139651399532616))) (node (node (lf 42334217805837) (lf 1515687) (lf 7181475939) (lf 3309867)) (node (lf 1286173) (lf 175926223028256) (lf 136904835670185) (lf 3375461)) (node (lf 55528357404677) (lf 14027432133) (lf 8121147495) (lf 136350717116456)) (node (lf 1053944579064430763) (lf 16846151899) (lf 141304359002361) (lf 136354743648356))) (node (node (lf 5436219409) (lf 11585104751532957909018) (lf 59930162274341) (lf 3211583)) (node (lf 1318945) (lf 117111747322053) (lf 1941613) (lf 3359091)) (node (lf 125906229502117) (lf 6107603027) (lf 1153058409375531192) (lf 109963242962996)) (node (lf 7449468971) (lf 68725987057693) (lf 3227907) (lf 7449468971)))) (node (node (node (lf 4630585349) (lf 106114751783081) (lf 9298167940976811344076) (lf 3293455)) (node (lf 5704491029) (lf 12148121757) (lf 128108608643271) (lf 3260747)) (node (lf 123158188531868) (lf 44535120437257) (lf 69826438324271) (lf 3539325)) (node (lf 57727649128487) (lf 990910679573217428) (lf 2072701) (lf 126456722931776))) (node (node (lf 4899086345) (lf 29140480991253) (lf 1585320401457348688) (lf 3490077)) (node (lf 18790744084) (lf 140200686117051) (lf 66527500738601) (lf 3277149)) (node (lf 55528088969251) (lf 15705260236) (lf 811091) (lf 138548935098396)) (node (lf 1400875) (lf 136904298930377) (lf 69826438225983) (lf 1736788))) (node (node (lf 1433745) (lf 12953526453) (lf 15504023779) (lf 3522861)) (node (lf 10478164982626875817996) (lf 12953575601) (lf 7449976939) (lf 3506533)) (node (lf 99517145063587) (lf 13758931085) (lf 206716307161192) (lf 105564659515436)) (node (lf 59926403964965) (lf 1810525) (lf 141304358969537) (lf 136354877866086))) (node (node (lf 14027071633) (lf 12953542837) (lf 13134568224772871192612) (lf 3408193)) (node (lf 6509830175) (lf 117111478853765) (lf 68726792429645) (lf 3309943)) (node (lf 8412490009117514285188) (lf 14698586323) (lf 8389615723) (lf 126455917625396)) (node (lf 91277957943850287122169894) (lf 105180088500219139439820828) (lf 3293443) (lf 91277957943850287122169894)))) (node (node (node (lf 4630814725) (lf 1466419) (lf 1826911) (lf 3408153)) (node (lf 29139004465157) (lf 864793395117523100) (lf 1071984270166999206) (lf 3178833)) (node (lf 3422855203) (lf 128106595147973) (lf 140203773485287) (lf 3539327)) (node (lf 57727649128457) (lf 1827033) (lf 1711436586065690716) (lf 139650862661696))) (node (node (lf 92918464454789) (lf 1387137825643986964) (lf 141302345490653) (lf 3309861)) (node (lf 32437673631771) (lf 12819325103) (lf 128108608659657) (lf 3277151)) (node (lf 29140078370853) (lf 7315529805) (lf 2056419) (lf 102265856147496)) (node (lf 58827831877675) (lf 8255152219) (lf 141304358985919) (lf 125359358771296))) (node (node (lf 2214731789) (lf 16711688377) (lf 15504007331) (lf 3375413)) (node (lf 10537312397) (lf 55531042054213) (lf 7449960491) (lf 3244397)) (node (lf 125906229436579) (lf 53331750363153) (lf 25233924200) (lf 125355869110316)) (node (lf 11068532859376786292772) (lf 68725718605909) (lf 141304224555201) (lf 2064508))) (node (node (lf 3422724115) (lf 12550840493) (lf 130307766132933) (lf 3522881)) (node (lf 6509830173) (lf 125908377182341) (lf 13429720636300764741676) (lf 3449251)) (node (lf 1324083581899038754) (lf 46734814781461) (lf 8523833403) (lf 105565599039546)) (node (lf 16040452263) (lf 139103053766869) (lf 3449251) (lf 16040452263)))) (node (node (node (lf 13221601413) (lf 3959840803) (lf 1576312652513886238) (lf 3522841)) (node (lf 117108525670533) (lf 35738356244511) (lf 1908841) (lf 3375445)) (node (lf 12013838499) (lf 8560262138234951729288) (lf 139654017663150) (lf 105563585773596)) (node (lf 10920940892388331929608) (lf 14564368585) (lf 16980599005) (lf 126457259802696))) (node (node (lf 109960827576452) (lf 12148056213) (lf 9445746397716005126304) (lf 3457321)) (node (lf 10404224882845128286226) (lf 1581121) (lf 128108608430249) (lf 3408225)) (node (lf 55528894308389) (lf 5167947789) (lf 1859763) (lf 123156577386536)) (node (lf 96218878664867) (lf 14967087323) (lf 1153061709118554302) (lf 138553498501216))) (node (node (lf 3288473609) (lf 136901614280873) (lf 59930162520133) (lf 3506485)) (node (lf 6375612447) (lf 55531042021381) (lf 16040943843) (lf 3244399)) (node (lf 99517145063557) (lf 123709085556881) (lf 140754200363224) (lf 138550008840236)) (node (lf 8707655931444491223180) (lf 68725987057749) (lf 1157563659344150720) (lf 139654889193596))) (node (node (lf 1220629) (lf 16980074669) (lf 1062975421309026468) (lf 3227973)) (node (lf 6509830161) (lf 21878079559) (lf 139104127639725) (lf 3187075)) (node (lf 11745435815) (lf 12544200348022960848916) (lf 16980599003) (lf 125356808634426)) (node (lf 35737416622125) (lf 123709890928797) (lf 3227913) (lf 35737416622125))))) (node (node (node (node (lf 1327236) (lf 35737416572945) (lf 121510330736797) (lf 3211535)) (node (lf 46732801122323) (lf 12953428125) (lf 108203214782563847118798886) (lf 3162443)) (node (lf 123708011454621) (lf 44535120453701) (lf 1067481769849749676) (lf 3441021)) (node (lf 1384489) (lf 121510599237781) (lf 16846250171) (lf 116561118134336))) (node (node (lf 2751537157) (lf 1466531) (lf 17114587355) (lf 3375389)) (node (lf 2214764553) (lf 69823216705567) (lf 66527500754985) (lf 3539285)) (node (lf 1351717) (lf 1794253) (lf 1007715) (lf 126454307012636)) (node (lf 8560118005452542083208) (lf 123709622493385) (lf 69827243663423) (lf 123159530176596))) (node (node (lf 9887797112474236461060) (lf 1466535) (lf 6778806307) (lf 3326251)) (node (lf 51129505521691) (lf 1441187619047604256) (lf 1049465172316979368) (lf 3391845)) (node (lf 55528894275589) (lf 15906513101) (lf 8523800679) (lf 138549740404776)) (node (lf 1053944579064422562) (lf 14698569883) (lf 141304359002337) (lf 138553766936676))) (node (node (lf 82209907429036952849055752) (lf 11585104749883086422042) (lf 13134568226422340206660) (lf 3277119)) (node (lf 2214846493) (lf 125907840344261) (lf 68726792478821) (lf 3391859)) (node (lf 125905692565637) (lf 5704933395) (lf 1153058409375531192) (lf 116560312827956)) (node (lf 4228243495) (lf 68725718556749) (lf 3252619) (lf 4228243495)))) (node (node (node (lf 4630618117) (lf 97318390276241) (lf 8265136760400524181660) (lf 3326223)) (node (lf 3556941829) (lf 16980025517) (lf 131407277777095) (lf 3293515)) (node (lf 1335331) (lf 57729259970569) (lf 69826438291503) (lf 3359103)) (node (lf 26940786647049) (lf 972894631594852500) (lf 1711436586065690716) (lf 1572928))) (node (node (lf 40134926016521) (lf 169328347856932) (lf 1585320401457348640) (lf 3522845)) (node (lf 18790645768) (lf 12953575599) (lf 57731139051561) (lf 3162463)) (node (lf 29140078338083) (lf 1679437) (lf 811059) (lf 139648446742556)) (node (lf 32438747504683) (lf 1794139) (lf 14093884496544902529118) (lf 136353669906516))) (node (node (lf 1425552) (lf 12416622761) (lf 15772459235) (lf 3359023)) (node (lf 10478164982626875768844) (lf 9445602264933327044768) (lf 7315742763) (lf 3539301)) (node (lf 125905424130211) (lf 15906611405) (lf 206716307161192) (lf 109962706092076)) (node (lf 26941055082509) (lf 53332555817045) (lf 141304358772929) (lf 138553901154406))) (node (node (lf 14027202705) (lf 12953542829) (lf 13134568226422339960868) (lf 3440961)) (node (lf 53330676293663) (lf 125907571875973) (lf 68726792429613) (lf 3375481)) (node (lf 1368103) (lf 1794259) (lf 8389615707) (lf 1474612)) (node (lf 16040468655) (lf 105181121517887267174711324) (lf 3326211) (lf 16040468655)))) (node (node (node (lf 10000343173) (lf 3959857203) (lf 69825498701915) (lf 3424537)) (node (lf 46731190509573) (lf 1135012671697289372) (lf 1044962122311188646) (lf 3211601)) (node (lf 3422871587) (lf 128107132035271) (lf 140203773485231) (lf 92369446043676)) (node (lf 10920688686960707141640) (lf 1777863) (lf 208915598770268) (lf 116561655005256))) (node (node (lf 110512261111941) (lf 169328347742228) (lf 9445746397716005191888) (lf 3211559)) (node (lf 32437539397651) (lf 17114325179) (lf 128108608659625) (lf 3318163)) (node (lf 24741763391493) (lf 5436448781) (lf 2056403) (lf 105564391079976)) (node (lf 10994736874783114616866) (lf 6241869851) (lf 141304358887615) (lf 126458870415456))) (node (node (lf 3288473613) (lf 16711622825) (lf 15772442787) (lf 3391797)) (node (lf 8117288054694580748428) (lf 46734143692805) (lf 16040960235) (lf 3309933)) (node (lf 99517413531813) (lf 1513254010118275088) (lf 141303956185273) (lf 126455380754476)) (node (lf 11068532857727317475340) (lf 51133398294557) (lf 141303956119745) (lf 2080894))) (node (node (lf 5570207763) (lf 12550840477) (lf 1062977070778040516) (lf 3547567)) (node (lf 35736342732817) (lf 1026937276964864197) (lf 13429788191944845393964) (lf 3473785)) (node (lf 1324114368627269666) (lf 1531274456545771588) (lf 8255135803) (lf 109963645616186)) (node (lf 16040583343) (lf 121510733455517) (lf 3482023) (lf 16040583343)))) (node (node (node (lf 11074183301) (lf 3959840787) (lf 1576329145188302878) (lf 3195163)) (node (lf 117110136348821) (lf 69823350956091) (lf 66527500755045) (lf 3391829)) (node (lf 15235063971) (lf 745549) (lf 1007735) (lf 109961632350236)) (node (lf 10920940892388331913224) (lf 16711885013) (lf 17249050861) (lf 1638472))) (node (node (lf 1155085) (lf 828761849185206420) (lf 9445746397715736690848) (lf 3522857)) (node (lf 10404368998033204142098) (lf 35738356162593) (lf 136904835899593) (lf 3440993)) (node (lf 55528088969221) (lf 7315628109) (lf 1728691) (lf 125355600674856)) (node (lf 102815948431523) (lf 14832853203) (lf 1153061709118423230) (lf 139653010145376))) (node (node (lf 5435957257) (lf 136902151184553) (lf 59930162520101) (lf 3522869)) (node (lf 4228112411) (lf 11953868503918762827780) (lf 16846282987) (lf 3285391)) (node (lf 125906229469349) (lf 123709085524113) (lf 140754200363192) (lf 139649520484396)) (node (lf 3288719403) (lf 53332555767837) (lf 3162371) (lf 3288719403))) (node (node (lf 1946329107) (lf 16980074653) (lf 1062977070777794724) (lf 3342661)) (node (lf 6510092321) (lf 21878325319) (lf 139104127590605) (lf 3219847)) (node (lf 15503532199) (lf 1531274456545656852) (lf 16980598971) (lf 126456320278586)) (node (lf 35737416622121) (lf 139103322218701) (lf 3178765) (lf 35737416622121))))) (node (node (node (node (lf 872488965) (lf 11215841098488869093392) (lf 139103053717661) (lf 3244303)) (node (lf 1946329093) (lf 16980123821) (lf 108203214755541699262988326) (lf 3195211)) (node (lf 123708011454609) (lf 40136939708425) (lf 1957999) (lf 3473789)) (node (lf 26940786663461) (lf 121510330671253) (lf 16846119099) (lf 123158187999296))) (node (node (lf 4899020805) (lf 12550824099) (lf 139653010940122) (lf 3391773)) (node (lf 153933775536136) (lf 11732696719070832476190) (lf 57731273269289) (lf 3359067)) (node (lf 24741763391523) (lf 1925325) (lf 1007699) (lf 1277980)) (node (lf 8560118009301034123400) (lf 136904298930389) (lf 69826975227999) (lf 125358553464916))) (node (node (lf 9887797121270329483268) (lf 1564839) (lf 7181492323) (lf 3391789)) (node (lf 10477894764999764770828) (lf 1441187619047604256) (lf 1117020816129196200) (lf 3424613)) (node (lf 88255274378863047984037892) (lf 14832738501) (lf 1684415537923154022) (lf 98967589650476)) (node (lf 1417261) (lf 16846119067) (lf 141304359002305) (lf 139653278580836))) (node (node (lf 11879456905) (lf 94905178124557991190806554) (lf 13134568226422340206628) (lf 3350935)) (node (lf 35736342749213) (lf 112713432342661) (lf 59930565189677) (lf 3252619)) (node (lf 125906229436549) (lf 1522266157712302098) (lf 2056315) (lf 123157382692916)) (node (lf 7449468967) (lf 68725718556701) (lf 3260675) (lf 7449468967)))) (node (node (node (lf 2483200005) (lf 106114751733905) (lf 9298167940976811278492) (lf 3490065)) (node (lf 5704425477) (lf 16980025501) (lf 131407143297191) (lf 3342667)) (node (lf 2617548835) (lf 12101424440460528091144) (lf 1648378493627318318) (lf 3383707)) (node (lf 57727649128485) (lf 990909030104334484) (lf 208915598884972) (lf 136352327729216))) (node (node (lf 4899282953) (lf 169328347856916) (lf 1585320401457250336) (lf 3359011)) (node (lf 18790744072) (lf 17114341567) (lf 66527500509225) (lf 3211615)) (node (lf 55528357404707) (lf 5436448837) (lf 679987) (lf 94569274638376)) (node (lf 32438613270563) (lf 6376104027) (lf 14093884496544902529086) (lf 138552693194836))) (node (node (lf 1187857) (lf 16711622837) (lf 15369789603) (lf 3457327)) (node (lf 10805813397) (lf 1613893) (lf 7449960547) (lf 3359079)) (node (lf 99517413499043) (lf 1712209) (lf 25233924214) (lf 116559775957036)) (node (lf 59926672416805) (lf 68725987057755) (lf 141304224751841) (lf 139653412798566))) (node (node (lf 7674638256168252833928) (lf 12953542813) (lf 128108474425541) (lf 3473729)) (node (lf 2214830097) (lf 125908377247941) (lf 59930162339885) (lf 3408249)) (node (lf 56627600613411) (lf 1744981) (lf 8389615675) (lf 136351522422836)) (node (lf 12819226795) (lf 123709890978005) (lf 3350935) (lf 12819226795)))) (node (node (node (lf 11074084997) (lf 3557187619) (lf 53332690034719) (lf 3473689)) (node (lf 46732801187861) (lf 1564735) (lf 1071984270166769830) (lf 3342673)) (node (lf 87650737709102135901454371) (lf 8560262142083443769540) (lf 140203773452463) (lf 94568469331996)) (node (lf 10920940892388331929636) (lf 122060287918278) (lf 17249050875) (lf 123158724870216))) (node (node (lf 110512261177481) (lf 12416622757) (lf 8302034753247350751392) (lf 3227943)) (node (lf 50031738724379) (lf 17114325167) (lf 136904835915977) (lf 3342687)) (node (lf 55528357437477) (lf 6241755205) (lf 2056371) (lf 109962437656616)) (node (lf 10994736881380184383522) (lf 6376087579) (lf 141304358756543) (lf 1835104))) (node (node (lf 5435957261) (lf 106115288703145) (lf 1053968771944571042) (lf 3424565)) (node (lf 2214846491) (lf 55530236715013) (lf 15906726115) (lf 3342701)) (node (lf 95119098552453) (lf 1513262256791060496) (lf 141303956054201) (lf 1409068)) (node (lf 11068532859376786243596) (lf 68725718605853) (lf 1157564759124410560) (lf 138555109113976))) (node (node (lf 3422773267) (lf 16980074677) (lf 1062977070778040484) (lf 3178821)) (node (lf 53330676293661) (lf 954875284611965060) (lf 139104127639781) (lf 3506553)) (node (lf 11342766243) (lf 1531274456545771540) (lf 17114833147) (lf 116560715481146)) (node (lf 1450033) (lf 123709890928845) (lf 3514795) (lf 1450033)))) (node (node (node (lf 13221666949) (lf 1482931) (lf 15101321435) (lf 3244315)) (node (lf 117110136283269) (lf 69823350956079) (lf 57731273498697) (lf 3424597)) (node (lf 15235080355) (lf 876621) (lf 974947) (lf 116558702215196)) (node (lf 6789194545579406164104) (lf 15101272265) (lf 17249050845) (lf 136352864600136))) (node (node (lf 24740957921293) (lf 12819308723) (lf 9445746396616225063072) (lf 3195179)) (node (lf 14631010459) (lf 1441187619047604256) (lf 136904835899561) (lf 3490145)) (node (lf 29140078338053) (lf 7315496973) (lf 137454121795762) (lf 126455112319016)) (node (lf 129204227498147) (lf 16846135515) (lf 1153061708313116862) (lf 126459138850916))) (node (node (lf 3288604689) (lf 1531963) (lf 59930430971973) (lf 3359035)) (node (lf 6375596059) (lf 11953940561512800755716) (lf 16040943787) (lf 3309935)) (node (lf 125905424130181) (lf 123159329734856) (lf 140754200232120) (lf 102266661453876)) (node (lf 4228259887) (lf 68725987057741) (lf 3187075) (lf 4228259887))) (node (node (lf 3556941843) (lf 12953493677) (lf 1892455) (lf 3211591)) (node (lf 53330676293649) (lf 15503794375) (lf 139104127590573) (lf 3375485)) (node (lf 11745419427) (lf 119311307530437) (lf 17114816747) (lf 1523770)) (node (lf 35737416605737) (lf 123709890863261) (lf 3195149) (lf 35737416605737))))))
set_option maxRecDepth 524288 in
private def p2462515 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x233dc6e70cf517ee37385fa937708bc4dcc83506ed26de2a786ef0e061a7404b888b122126d620389b386d20e3a4d8c56f135f0f8c2c849ad81122692347c68f064526ae04889a4935317642af49a7815e246416449a5816220ec11749a386d20e6c1c547018e021fa63f4854e934324142a9499f901a153a2f9c5f30de1267604880b0933714a4296859313331b242334997888e11243fa499587b60dda4c9c52706ed25861698960932308c4445c52f06ed18ee445863a91b323641bb489d8742157a447c58d0d9322743644619911e186230ac6f30c29263e309895a8c3708c43f38552819f033c05045f98bf2186a4c6c39d071518163028048931720ec0584989842a24aa4b5c1ff12d5261e4848550930b20a411749838a6a10fc1a18388930312dc2ad45f58bea18ea4bfc35512fb012434986fb0c0525ee2618979874615824bbc24d12eb05f4124497381ee2296452855292e3152c44488ee92df17442ae496d8746157a31cc6f30c7125ae45288de92d3022c4a449678b9e1ef24b2c19d058e202640486388d131a24191496381e20b0a49ec6ef0aa51b1624d85528be31b142f886ef12c61a842fa86c9127a11a24b1c3790a42152a362c69d0d8a255a30bc63b0dc2185a41cc8390d392586220846492bf05b40cb495d8122256e07e80aa92b30f744a7495788d214ac1bc49558746156a4a9c0f3015525461d087bc929f0b4c1be494d897e09542ae494b81fa24fa4a4c0f3127d251e1d0855a928b0eac4a1c4bd0ab52506078893f805e02c249ec51f0aa124ee2a987e70ffd1f3e2a187ce9273085449bc091045d24d625a8476926702441bc493189461542488c9110a9d24be2bb87d4925b05dc124492b9222154a494c2ef08f51a2e35585e9864617a43454927805e154c490c921015924962a989238156248637b891f8d82186248ec2ed08f1246e1248297057f02ac15f89199012185248bc215105d23c622584b511e12456479815f034a11dc23c834900320bda441c15f1105244e22582ff09661252488c7e7045d243e25a81a0921b119c292858e921703f442b858e92131f9c11648fb87e623ea483c0910469199602482a70c121b7433249058fd6163a481c15f034924060b288ff82a2001247bc53511ed23f6177838891f70dac1c748f988960ba4259847891ef0e242bc857b11eb0bbc19548f382be0bcc23c441f8a82153a1b6c41f06da0e5a478c14d08ed1a162a0854c8bbf177c342832291df110423348ed8ad2163a475c6f30e0923a6048822f0a5e0de2473c57304c1239629185290b61238e2a9854f095215043e348e18a4a14a42348803900608b246fc4af0aa523763b7813b0f85236e0f981ed034d2366382869f8de61a7a46bc5290b2123561e5838e91a70ba423a48d189c6075a467c44f08ed18ae34383228bef17dc31548cd82ba08f2465c2c9119219ac29085f10d3a0de2464c8a50a9d231e2e288c5884616f2461c2ff0ed523062038369071522fe3f3854e83a307440eb84cd037122f62bc857b065522ee158804c917320d41bc48b78b86156a45ac227000922ce43c82c89163112c23a46278e06189a457c2c9115b21e411a48ab86920d1c2d048a98aee1682453c7d30faa15dc27f85a0914b202c16448a38ad213b42c746738ce60b22450c56f0b21227e2938590913b1b84383489b85d211e244cc8410461225e220849d08d1225615785ba912708c4448c80308d1223e3608708911b082c0bd81a6911717d432c462d8bf218b2324c6e10c9122263f486c4910f082c02648858e061b12441c14d000922061b5838a8be710c42f986bc904f0f8c0664673904e19ca43fc3e70b2521f617f84948c3b1bf430e46478e06191a43dc6ef0aa121e63f2866a8c7f1bf431f487786f21fdc377487585d211d429c83888d8f1bcc36348738ec21dc42e8876e90e31e943d885c90f5921be127855e90db12c42ad4565897e1592435c66d0be61854055486986da14fa35cc70d0d71219e22a853e90cb012419186050dfa1a1a431c329081d2186127885f873a157a1bfc53906fe11e242ec3fb0715216e1fc838a90b312c42ae4857902e0b2235fc6c10d7d215621688538e021c0c35d470d8e1e1c32428c57d0a7d213e37986f08d9f1b3c242484d889612d4249484b82a6059c002484986d214fa423c39d0ac121161b5853e90870ffc1f8832a908317e432e483f86d20e5a41ec0ad1077195441cc7030c2520de271858e906b208432d483387ce1642371c6e30a61183609284768bdf01242f7860c90630f8c216482f826608b2416c14104590406080804c9057041c02648298cba209e2a885f90df1209610a8593045e208e3f88704904317dc351481f842a08ba40dc0fd1035207640b82c290370b0c40cc591102f19ac40ac7030e01204e38786ce9023047422b480f8aa22036161880b8de22026379866c900f03340648041016a02cc402c0010092178437e86048bcb00042f1c5e50bc5200e32c88018dc21b223ffc21504591ff62fc86728ff70fcc3fcc40306550a4e15782b505251fde381869c8feb000419185e30dce1a223f9c3f90b41104619484108fe317cc32b47ef8ade163a3f6c58f0a9a1fae38087e98e061bba3f3c6ef0fcb1c0c32a47e3820601323f0c14b02b600123efc2e907111f763e0849d0f91) (q (ReplayFast.packedGroup 6 0x12dc3e088ef0f9129c64f089070cb217d43d188c514e129ce24d84bd0efe1d5c3ce881f03fe04cc0178a628e0702443818a7314ee16844978a790efd29ee483883b127d29e640f829d14d129de24d809109c61dfc3e0881f0276196c32c891f100224fc233879d0882255e25b87c88e07024425e877f0f3a08540178291134a03c4393460d94d60244306870303fe29dc3a489e10ea6207c32d86590ab62084400895707461d3253bca730efe024440f865b123e24fc2ad8a7587461e72539c0f111fd1c0e535860d012229b407e80f10e061dec3bc813b0ab60eac48387750cb200bc25685f503391c0e048881f0cb21f942fa866b05820a7447f855b07461c0c53849e182662782538c7510f661e5c099802f095a067247fc2910e4d183630681ff0eae13fc47f85a08c1b024430680fd14e2251c3bc4a718122207c3f2866b05820a5c14e892f14df1edc46287d494db22cc3bd813b115d298e31d819c8c1b22cc53184ff0b4222bc299860c916722cc40f4a6b812217442e785c30faa1dfc3c687b7053a207c07e8a6990f20b0a533c65b14cb247c05548ff8a6611d423b802111fd298e3a48a61826622ba52bc29f054217aa48dc91b14ae1db252fc4410942119a52ec3550bbe1a4a52bca5714b70a0c3c64a57849e157c2ae83a107460a34147896914ae29660ff875694af126c12782c90cda185431c8a4b14ab00bc3ce4a538c7a17e45254a5181fa0b22527c4fd09ee0caa526c13708cd292e10f819d024a08f403d80ac9467135428c470387421c0a4b4c0fd01e21c8248dc5d10b9e170c3bf878d0faa0a744b4879d0f6e03f43b6821f049e28cc4bc87c90f821284146828f05861d5c393866d03fe04dc0458639032e05b448d49698f6e03f43b6828f05861c9c336861512d129262138396948f022c1ee8376948b112c25884769487093c2b04a41859228fe336861512b525e625e8978947b090c24a4a3b9466090c4894a39892212540f9851a946f0b3c2344a3586a60d445154a33874628c625b8560945f11042434a2d8746250a4abc4ad05a6255a08ec11d0a7d28ae20a841910c928a601480fb016111260d78449022d08060128198807f080401f81d6944f0d941bb4a258a0613ec195492781320012287c4b712a9099e2b985af04ce078c26980490dbe143a387c0010c8606d2381c43908461f5237ec539072d1bee0ff82c08dd71acc20d46e98f1a09643b646e789c6119a372c91901611b8609b819c8dbb144c24846c187c603dc06446b58f6612ac39d46ad8a6a0e2a354c5690dda1be4377870d0ffa20544df82c30582164406d83af0836017c2f786b68d4f113429f4699842e08642f2406f806601ba348c5950b1e0f5c1f4856b0d111a3629a838c8d0714f41c746798e2a04ec3914675937a1794318868909d6051a333c4af124d17b633385ec8c8b199c32246238cce188a300c6670c010c8e35a832280931ad402440018d6a00022f3c6dd0bcd0d9e37383668c6f1b9c31b462b8dfa18aa2f0c6fd0bc1193e37e86a88c9b1bf433c45ff8dfa17fa301c6fb0c05192e37d86ac8c7b19d431e462f8cea192a298c7030a61019636080648c1f1b0434143418dc20d02303c6e10c0d0ee638783b883d71c3c0f541178e1e045a2a3c6eb0a8d182e37485468a631b9429843b98d4e0ee21b3c69906cd0d06348834086471a3419141eb8c9a07aa303c64f03d5045e317811680cb183c03240498c160122301c603009117ae3038048800317ac00045e78bce00022f6c5ed0001260e1fb8982911b127447746f384a22232378c35d00991a7637886ef0de61c0c382869d1447264c2c84a218b9a287e2118438943b15a42a08a1b93ca153250bc9ff142e1c9a50cc2ff09211826304804893cf0f9c4f34a17850a1e3250ac9390efd284e10c8217027217924f7c54f13de1be22f0c5e100012846019819e941f12ac3e04a0d8ade282e380858e8cbf1c3c32f4a0987b62702503c44f024528162968466940715a42a087010b192806211843a93ff02441f389c88bbb00040a385dd0df618c24fec52d046127ee25785508dc71c3c37149f9817a099230fc1bf0245178e05e80010bc6187a343c3230a1e1a1c37e86d88cbb1be437786750e06197434e888b911608ba4fbc823046927d629b824893e723642c849f191421c2c4f7c6750cba24e24f6c13b0f8127ae104820d009927a6254855093cf025c4e549e58fd616424f1c5690b21182636e860893c304ec3a9440b869a102a367c70f0d9d277e17f839686e714ac1b9846893bb0f2c4e049db82f60922475c56911d5276614b89d78a0e16ba1dec3bd07760e5a3e7c5410f9d0ab6156804c93ab0504099873c8e7f275425784a30e7d275639b84a50f35274e3828590910f083c44349d1856e0132208c3270821273e290854e938f1bc437786f30e061c1434e85910a4e0dd232bc4ed0f8119564e3882f0caa195c38186f30dde1c142a7851d0b21240e01a8902939b148c29089ba939723ac11749c18ad215043f4c7010b210c3618680ac8d470f2c04886a3045e148c29783770fd21a72351c3cb0122196c36086a306ee195c37987050a4227024e4c9c7122208bc28e88eb8cae23ac2c849c78a461c0446b41bd837a048a4e2c037034d270e10a82329383235c48849bf8ad216c24dec6fb0bba) (ReplayFast.packedGroup 6 0x2c7e25e83ab14852c76127821f0479133e26786e281cb02cc07280c89403173450048cb8b96157240dc3db103510de3bf88cb15ca10dc3d584a50956126c2b7876d0f821f2404882150896207c488865b0fe2148441087051266163c58dc2cf09c611d221bc7ab15ca10dc1408aad8e4e022c1f38b090e0a1a7c42789cf06ed10de57288cb093612ac25784a5086d25f61f389c0886f25f43c687c10f3a1f2421b87b708962c6c3ab8aad15c21f5258dc1c702c62bac23c808b07ce2c241678b198e0a1a7c1be497d8ade0f6c58a85910a421c1434f8a470e4e0a043c683db0ade164438486bf0e0a1a7c38587fd157e25f258bc7050d3e0dd258ac3db0fd12c4e17f879692fb2bbc561897d16251bc60ff890a886f15242c585db0bae1f043ce87c9160a060c211839f0de210da589c0fd07b610c41ba832f06a92c4622587c8961f0d941bc4afd95de2bf2586c4431499035e14d80d705852c2e0f381e1032d2c262b7883281af035c1314b0783c21a1a582c79d1607244c3e44b0187a621924fcc52f06ca27e2570c42315c12bfe0ff8a5095fb2be457dc86501d20a841614af983fa0a7c16048cb91961dfa576c4530302124a465caed11961eaa57ac2150ffa210455f8ac315de207c116860500fe023457a4af7845a181457ac1290bc12bb65728aed0f551836306826095db15bc2a986ef102a2bb42c883e715e70a043934af189e60c8c36a4aed8aa62bb43c6450b8a1616ba576c6ef102a1be43fe856f157e163c2c883e7067a0f4c5768ac310ca2bbe10280f905912bb62748aeb8e4e2ba614587568d17160419543eb8d160faa56ac44515a92b9e22584b308ed2b96133874095c70abc4624ae1873e10e256fc80d083d2b7601580b095b703a41614ad981f217aa560c44f00092ac617d8486955f113c23d4aad95a2202e405841e94b3022c492426784ce1f4a510c18d015d183610e85e484cf099c3d543d581fa0b0a133c2670c1a1dfc1ea85410a9e1be44208aaf0a82153c37c87fd05062ab4535878c81df00a407780b0916713f419543d587aa022c048864b0ed90f5655884af09560f543b682151272244432d8521104224cc56488b30f1a0a243938a470faa1e743db839f144122ce49785a1152624e43f2866b0cb6247c52c88b301d203e455f8ac095630f54465cab10aa50f56141828d051e2b64393878d125e16842558757095e138c0788a590592232446586690cd619b428e85210c8e1fdc30a83d5159202c4012819105be19dc0e981b30bbd2b6614185530df21ff43c6828d0c9603c452c82c884cf099c3bf4ad78d321a2256ac12b08cd2b4e10b82190272179452b4acd81fa2292562c0f7058527be37c87fd0581099e4f78acd04cd2ab65568ac515a30a7437d4acf805e06621e6c3cd08592b36045864b851e1c9a133c9ef0c1a099c3258acb01f628a448f867115760814164464b8c962b2e3ea8ac78b8a1eda55bc331065e0df2559c5f901552ab6146828f0e2d192e32586a510421ff42fc86f70aa62aec07e80b10c9b064c164464b8c96193455d4a9389fe1f02326c0eb0536256c48f86710585192e559852115920de45498abb01fa192c01282d50162247c30a86710d7a2ab2325c0fd0c96247c30a86710dee1af446f8aac8c9703f449f80b1156e154c255819315820b7c14c86770c9a0b1c32586950ce210741aa86bf085d2ade37c86f70ffa1afc556caad0c06182434986b306aa10742174ab38dd62aea556c1fd05320b1a375c54f0df217e44ad42678a8215cc2a786ed0df21bbc32f870d0ffa17e43fb8ab7158e0a742d885af1566258c556895b0dd61434285841b0d5e18743158ac90a5e0d941334ac986ee0cdc1bc46eb955a1baa0bac63502e92b1e563878d0ba7174c3db4ac78a82153c37c85f9015603cc562c283051e1c6a1eac363016e0f5455683b893df18344f78ac501221db2562cabb0eda207c562865b005203e448f80b0958b085440f892b1222273432d87e5095612bc290891f104219ac1bc8337157e2b04561c0e905360b0a560c6030cee0b7c01280ac957f07f414c82c0957b064c4594abb8f1a2ae62e387d484cf02f41334ab78ae6036c0554ab5821a0012559c20501f20b1a558c6f910822abe49c876c8dd718243754aad86c60ebc1bb4aab805203ec05749ef8c1a27bc3b64aa98c06181433b85e106ca0ddc1bc833705bd036e06c80db0b612a462b9841915212a9e095844506e61b8a4f7c54113dd18363068740954b024453c4aa3853a16c2306c60d0fa52a8607e8a9f85862a763368615015d2a6e1aa842e95330e8c2b14a4b805e292a54bc3a10f7528c61d58a30829f05840a780048c1b18343e84a9581e202aa549c363079a0dda548c2a50b612a3e04580aa951b0b942598474951700bc3cf4a8982a60012306c60d0f552a1643c822c94d70a744b1491b811203c4459460d923629ac3068a850f192a1e0998756950b2a143bf46cb88d21b343658841104208c42978932950b29b410a8a83926e196c48f809115031e7453fc02f015929f60eb81d3008a06cc53bc5df0bf929ce06080d494db094c4b648ef84a61572381c83d126d1836535860d0e0629640488a7313c2241c3f2866b14da0b0407e829711de29c614e877e91df278448386590bea126c0ce802f100224bc2d084e314e2))) (q (ReplayFast.packedGroup 6 0x104628c830106ba10f421a8103082131761b487ac841f110424f84668353083c0d44c3781220b4c1bc42a9855230da508c157142130de111824890fb221c0be84bb186e21f2481c4c1120530de29d817d097630da5abc3f306d62daa379c09b1369082e25a8b5682f72ccc422403b8ba2217a00bc6f302f6082c01d80170341316e0798c1c838b07140ed403b809600ec37941a580ce00ec0d242b3844605ec159824896c30e245b0838a98b317445364c57968a292419283bb131a2ce41c44c5581162562517c49f145d314e40a859498a30c9c17c4ba397461582627c35301fe10c2626cc111795312e2c182b50b752c8e2c987050d3e1b1c5914c498a3a163a623c3cb143d30e647982f318721134622c40507ea0caa621c38d07160d1c17c4c41852e30ea5cbc0f307c62e5c21842118342019c1084c3f82f60adc12441a78342005c0d34c3d89b614fa61dc225125930e6479809b09bf14e41c7426989be09a261bc249034e00dc156450d8a8a0a7c28685ae986b1f4c2e187d498671e34618c5d10fa530be30c878c985b17543c64c2b85fe0c6a614c4eb0d1d309e2e1855c9533130c54c46198b961f52054c619015106a601b81a883bb03fc15e8261022207744024c25811a009c058485b8732216a611c4210b0216f2610c3db0b21307e32d87f110421c145114a6994d208d2033c1a100ce06922dacb8302fa16d260ec3e310a9236e2b489ae806712e42b08ba3170600cc46d817d172616d629d8451049216d428d4ba382fa0e545d14033897215841ca817d09722e8c24a853b08a6092400281f50066013251cc3cb1375124622584b1092a28e4248818109aa291423a8c1b8042001260cc4b90ac1305e1b4839907f22cea5f7c4bb17dd21a62c08868982b264c2c64c138276086403f8230982315ac272858e91132224607c9090aa52226291852d111215424a9c6f90bf202244a94c0d87c602244e44bcd87ae2f325dac235045a020c0498529042e235c2f2858f07ae0fa45da4c0b828213b411685290b1d302625585530df2301e420823493fb0e241c582cf00f627f42344c05937a19dc16e47eb8fd623b2444c88908cd248e491854e936f0f744db4c038cd619b43f2884f045e148c2a74b2f85fe2cba600cb7d0cb6247c0448a9497ff016c3324bfd88d2119c19c82dc91230e2c1c4807b059e224411a4bfb83be10c4216806301c217aa5fcc423072d261e28f852d095604ec4c34bf7810608ba5fac22d0a5a11a25f9c1310bc92fc609d846c97df0bfc24b405980ba01642174bed8a8612942a64beb825a2ef24c6c36913192fa62b584e90b1d2f9e25c84c306012f963a484ed0ef52f8e36488ec913f20543fb83db113e26525f0c3cf07be18aa5efcb25015d2f0e1178bc30b212f1e12c8bc697bb049423c4bdb81fa0f6c21646b98b621ae42164bd9813a21725ebc081011e17825eac07b014d2f4e197886497a312fc2b04bcf879e2f362b68590979716442c7833d079e1a225e4c4b10ac12e3e1028b8e978f172c2af4bc5811203c44c5c98b04692f0e03d83cb07152f0611a822d177f023434c4bbd8c0a17ac2f0869900fe08ba502ca0504592eee129885e97730f6c4dc4bb784aa2e0a4dcc09113721c2c38288410d3e222a4dcc09111ae164449b852713712ed6272868897670abc1c985bc91c309044624707827611b44708706976301ec11a4baf853e0a844324bad89862eae1d4856090ab21542c84ba9908208b2429c8530b212e9e00a801d03492e960798830974712e424b4ba18b222e7e53287088b130c9419384530b1214fa5cec09113992e6e1178a1304692e6603d8a64972f214c2ca4b9588822a9a5c0c70d13ad17f65c083d4808b180c2fe804497270e5424a4b9185ae1a625c7c0ff05912e361b483889717114429f4b8987e60e2a5c3c52b08d529ee0488a7a970b02244a44a5f8276297a5c1c4b90ab92e0643c822e96ff0ea44c04b7d811208d25bdc5f9015d2de601780ae96ef15ec5274b75874e2cfa365c4ad0d952dce0a0823492bf17d44af46cb85a602443654b718b9e22725b7c5cf128d2ace0788ab306ed2db6371865296d70e6c3ef4b69874e157a5b3c41316892d9612c885e96c708e442f4b61803e00125afc5770a7d2d762e185ba96b712fc2ae4b59873a0e32404c80903352d5e225849496ab093411e4b538a7a0e2a5a8c39b07192d3e1798004969b03b41614b4b906a08ba5a4c0fd1355236604583e711b22c225a3c8170b1d2d161ce883e9687172444e4b41828a08c259fc2530abd2cf612a889c91731f943fb88e88d9704ec365852d0a5622e411845ff8192033406e80470bfe1812365c13b0d952ace55986a4821f043c2424b3b87120e2c59cc01f05f12cde012808701612cd6044822e961b139c58641c18382048a599c22500092cc61748b2d08f12cbe211883e965b14e41c6485790ae1652595c535072d145628a85ba9653093c44e4b258c2a1af2553cb2709da1c1e40087070b1d253e2c7882304590dce1ed85910e0a1b1c34f86ff05a612b44a78b2516420dd427584e50a5e14841b283730d1e2a9c09e85ec9633022c1f38b1916112c9e2768a4c907320e40564b2585a612b4591c4650a560dd2311c26104c6133405e86230d1d2506045894096430d8c1e98b170b21287e2e483a1143d) (q (ReplayFast.packedGroup 6 0x136c17a85a713da112c51d8b130fe219b438288ed13c6138c19e8a4508ea00841778369000a089457681510a7e13743ab832b17d20eb457e4b138a4631dc1174a3b8a3a148c1e583fb07ee0fbc2c8870b108208b4117882f024a022438b8c8d148927b626d83a70a4628ec3f889ed045928ee24b83031916136c17a870513c60f2c3e089d38a3e04ec1b488908e071fc41e589d28b4f0aec2d182f50b16136c1ce85d90ab5136e26d8cd5092d136e26d8497005e148c65087030f4d136e26d82f5089612c43d585210a46024449b865b0fe220843828379163623b226dc5450f91125e2a287c90312169c51d879d048712dc1d0856104860e8417f836d096e125c24a84db08a6001419582e706b20c5a51dc79714761eca2d3c2f50312168c291813b045a1fc4336870511da278c60884eb0b4e1e5c5898afd07460eb41e98a4906d21e922d3c3a113c61e7457e84b705fe0f4c5e687ab0e4e0da46448847000a090c229849485eb0bd43e9449185fe124217ac5a70a8a2f7c17a87c8952f01ec04885e685eb06243db82f5031220e45c685cf10da1f042a28cd519b120e61d087b685eb06242908523059e0bd41d0839d0f4a24cc3528841126d0bd60c488390f6e0dbc2e7850f10da0bd41a188ab087e15f4071890b954a1dfa41cc18904521edc2e7850f10da1eac337c85b182e007c45580cf1305169e0c485410a42148c1e58839121619bc3dc83f90b4e1eb2337c3cb0312148429183a1073a19ba485ca970fad20e641c890b0fa50cc6017833092170f2c1fc85450a82242c5cecb9d0f59242e2e7890b19b3173c2ad8cd78f9212dc3ce490b921621b43e08cd58d961eaa485cb9d0f5118ee291863b033920e60c487b68cdf1e942d3c09113750cc62908091107231ea163c53f07120e2c0dbc01f1665062607e85450a3a148c1988125027606240db82c717be19bc48582c909c619ac3f2822f00f6169c52285e697bf15043e8466f836e0624198813301fa151433787cd0eaa179c03d8a79148309ec3bf466f866206141148c93026604ec0928a450c0f2a4c3e942c78a821f441988189036e0634163807b131a1eaa2f3c98d0f51169e03d898d19410b1e07e8523134906de1988523036e06345a441b781fa024452041898796062419880fd0a4602240db418987960cc407e8523031206de4d2822f031a0b1a0c4c331027204a42f380fd00fe06241ea82c90b5206345ef842c831304a409c81330cd619b433786710fca185435f8431085a26f400085a90b4e10643498643155602bc5de802f031206341aa8607063e06da2f3c0fd0a3a148c53c829d196201fc33486710cbe1afc131842d076e179c20c862101790cc607e833115090b1e32d87f10d7e19b421685a9058d2a162918a85059120ee41d82308663335407e8523045a196c3f886bf0cda0f542d4842d066210ba66ac20503fa03f4291822d0cb61fc448f86bf0cda0f5415085a90c0610bc3498b7906a931163d78c450e552ff628f8bfc99a7114c29c82ff073620fc52483bb12292f7637787f70df221042908523012224cc11882cf17b92036406855299a309542b04ccf8b9e157a666c07f011a17b2665c5430a99332612a83a117a131fe63f823493df27bc2a94cc78796278a662c0f31359284e5098906998704cc11a4cc180c6219265fc55305721bba65ec4ed0fd932ee20d85ac997303fc2f74cb787c627024f2c9e50aa525c609b8970996b150c4b84cb389c63252658c29d058532be1018864995b138c4768705109e107a655c0fd133d31d663a8658995321043ff48039006119a4b8c49d12e11fae3f5854c994f04ec4018a5e920b24145f64ca58582205c4514ca38e82283c3e84ca181221e9a64fc7ab193b1db45dc87b697c72f8c52f4c9b85161db264cc7bf02761daa64bc6590fe22004382890c97031ce43d384ab0f5905e65c08652829305e40a44c958fd61a12649c74113da1db2494c1510a0224a2648c4f90a020caa647c7410f8212843e44c8d89f20caa645c7c1095a1e72644c2eb01360e32643c08901e222ba642c25b17051d763ac85c90eb9320e3c985c90f0d32063f2881511ae08ba431c32710c531fe049869898fb0ea43ef4c7b81220dda63cc081144d05d62f0817498ef01ec4c649f187b627c263ac8011119072e10a86ed0df21bbc32f8841102a099411681cb0b1d31ce09f86989133226437c4c718b6207a42d646df80921b7a591c4ed05a62c8a4c8c6f90dde21043fb899098df04ec33a4c6d90822f025dfc4eb07be16525bac569182223b42c884eb079e219215cc7e5102a08d41168bbf189907be124812303de0ae2113c5d516e906f609c81290bc905261138453029206f2370c4ad0dc131ae29c847498d324bc1f985a08823012c2084ab381162aca4fcc36313f12e8e25c8ba290b70da442d41c188aa07024fcc52713f121f6128887c922b14e45b04267830a099a481c90312292e8e12a8ba2802f094400b4b218ada2c8259ac2151669112610d8448942308345084961893e2582633c255183100ce12a80328383089c0e04a8d88962a32512ca250ead319661687b695272a4c3ab46dd88a21b7230bc0af0c2e0652559c3e7156518ee31d822c8d871b8c361406982b608f201cc0690071318e1f78c6187ee0caa62fc2d7028a11a2533ca671271) (ReplayFast.packedGroup 6 0x11ce01d8c2f05ce17242398229193e11cc17385c90a8e04245d6863b0f6e03f41ce83690b4e1c0e45386130dcf01ec055463b873a319a305c5d50b961ef22a3c54705ce15662e487b68a8f11cc2a3803b0ab230bc3a0858b08522e4c07e85230f3a00bc4d2807b0b4e12c4373860a8b4f14741808b45167226322acc10908e610a42c588471725151e084803b0452151c2d3836f0ab21f542e48c9e8ab315644b387da8b4f152401d88711756126c25e847305ce172439d87030f6515662e185c90f75151e2398547093612f42c5842913a62e4a2a3c58b085204245d58b9288e700ec61a410984aa1d040848bbb0a4631ec49b865b123e02442ac8547128e25543ce894b0f6d104609981ff0c7504265dd81090e81090629189370cb6247c4ae41098a8e156c23982e70452305c5ef858b15061eac5dc8109060223842d387b28213162c1298c9f0846238418a8435087a09042df841101a20422541c52312862a0c3d548e188460e5c29a88e097bf151c2ad8c1705ce316c63d8523126e196c41085210f921f4c3e08ca709c62f7c4544c7b88e61eaa62dc54708e60b9c290852312861eac3ce8091137600bc4d283cb1692038c50f87b6935b148c4d64c1788e612c425b84da97bf0f2c63d447388e62eee129878c97530fe42da46e78dce196a51dc13b13c219e414887c488e70e7412a84728e071474291813b0e05274e114851d0a461f046498703845a1c0c51d44739752151c2ad849b08e608a428e85230f821d04649822d0fe21c142c883cb13a52ea62a3855b08e60b9c25f894310da1d04180879d005e0da41cb84230f6e03f40578613114f147429187e5102a2f0a373c91f015d11ce12a87d3114e0e7417385770a8e08a4291855b08e62ea42bb855b08e6126c32c88010a3e1edc3e08c930dce1fca239c7b707f21fcc2398b8c914f0e744534ba9845e08b40448bba914f151c17385230ab6229c117822d00f602240928ba91775229e2a3803b0ab6126c173857701fa196c32c87f10bee1afc400866d05920b0c14b81df0b7a104c453874103fe2bbc2bb82290a3e1f04649875708ce11a414884e306721c9c2d08089079617fc00680cc914f03f43a081ff0eae10b41e588a697772784148867893c327544f0872e975315dc5d487fb09ee2eec22686a708f608945a74bbb8a720e0423d4ba987222d7e23985a088e30bcc2388b3316bd151e12a82e70b92170c2a38b938452155664f87d28a8f00ec617874105ce17243db85470aaa182a58dcc1110c9182e1148523192608b22aac2e70b861f4c2ab8549007614743f887050b220f2c1ef83cf0f8230442f4860b0942274a2a3c0fd05ce15542ab85c3007614742918b1b045e08b403d808d00fe04940948b310fa600042a3830106d226341cb8b398796104c42a45478a9211fc2a34b1b88b203f428e865b0fe2247c3368705059207fc61a858f0b22138c1e583df079e2bc426484d90f3a24fc03d838b07220dac47a44d985d231ac63e41598a6600ec291815908ee138c28084d918920cac38583bf108224dc11787b100f61ab2270c4e1024526be28e89ae96270da45b54afd8572184c05742e780761f5201ac03505ce30aa487c883121d068e60881310ce9055e441847c802b055c0d18019002a0e4254bc4b515f927b616789b49157148c4a4403b8a8200ec3e8401f8712007c1c545b587120e2c4558b38807715143e489ed07422a5c048803b02fa12e412a89ed17060e8c2da877f15fa2c4c6328c33103e0f6c60f4a9793da242e1ce87aa8077242c4f6803b0a42147439d8745073a1ce404883db13e5242e4f6858b152e095425c855d073a1eac3db8c330b6a03f44854b1381221484291829d103e17f432d87970f66208461b45b582fa09545d184b9056616d45c94afd8896220c48181a4952f00ec3a04a3d84a6158a4f6c5450f9200ec63387409293299432d822e907709545e8466f878614fa01dc03b17bd090e41d89488313147c291838913da0e2a01dc03b048606240c2866f0f1a08a412988470f82126c6498a3b0796148c475c8eb045928ee1ce83690a3e148c4c6838913db01ec1678892932b334c17f8a3c8cdf090c0c48c3317761e322f3c3f90cde0e22113c253108d05ee03f85ec807715043e8803b03121e3201dc24306de15142d1851d0076089c12989950f6a0da41ce884712f20c045a28a4908260f0c1dd8c5b0bce0e24392809b08de05ea01dc253007626562588846807700ec3e644978276148c5d442438312090c3c6433181220f6c4e642438a8a1f242a28bdf092e061411485210a46094c3e987ab01220cc45e487c119261b2c118879d0cb6090c41089950f6d0cc63e983a107461edc3ce83db06611b5e291883d0461169e09d85210a46024436582310f421e5c32d88211329125e3e484970ba2094c42c84db8f8233543ce44978ba2143a17ac91f14fd06262a087d105ea06242a28523092e0c0c01784db06de169c3da830107420da41b689ed08b228ec54b85e7171a08bc4d2801f05de00143f880f901d22ccc227832b0cda1c1429f84c90b0a2be447689e30efe17bc19e8ad10dae13ca51dc5450312169c3da84db092e00bc29183fb0e4a26b607889ac93db15141b482290a3e148c64c87bf045a12b43f888910e0a331a2d3c1890b4e12c44f687b68b4f)))) (q (q (ReplayFast.packedGroup 6 0x90e173889d0be2090c3e284ab0aa6125c37c4243913a1edc06b82890c361c9c04482290a461e7464982428c37035c14485430cf21efc39280890c3519e61cd82ff107e283c21280d705120da42e385530cf21be437780f31082221435a8a3b0e46100c4fe45f185ce035c20887d3113a150c06b87870be21de23c3c5c70dae1ed415788950b7a144c212832a8ef31e74393802f13551b5e20184fd11511ad6195860b8a2622522f8c5430f92112c25988d316ae293a208c2890fa50c661e589b283eb0bbc280847c81af1d0406b878c819f171406740d7913a150c06b82e70a42148c305809103ea186c49b892b0cb61fc424d88210e0a24cc62482cf09c60cfc3e087c918d6108c123c39f13bd07d606b889d0c160dbc17381f509b611640c78091067e1f4c3ce8577005e273420883cb152616820fac2e701ae22740c78543048e1f4c06b82e7084615dc46285b903ea035c1cf8229113a182c04885430f92283c3e08c9305fe17c4167804d0dae0d740118318848f063c3e98577118a0c0c1238b048c17227406b82e70c161ad43d5879d06d20e6443846b58a861ad2381cc9704591ad63d586b50f91182e06b82e7031e1f4c114860a8d6b0e94597460b8f56033e211836907320fe442d801f019e10e20c7c5c50fa5035e3db878d01ae182c0c780d70a461eac07e8091169224ac601864c832306442a9418f81ae04243c781898f7209043d640d78e82148c46e80d703121e2409d84ab181d062606b88dd0312148c0c787b30d6a04ec607418f8a3a03f40c787030c761de43cc47038a461f143d0813b0931063e07e87d3031e0f2c1b4839b0e060e2a3bcc13b095632fa06bc8dd0a860624173851d0a46253c3dd87870f6a112c1b4860106361e5c3bc84af11be24ac37686f9011a01fc32f87fd1082035c5778abf15ed253e173894f0f190c6e2c1895080730da417484b307360bfc18d8317191200e24a7c54301fa253c4b5863b0f3525ae07e894f06de112c1b489ad0796063c3d0896b005e14fc4d5857f1889063e28e85230b221c2c38287fd1082213c528822d031e154a4d6c36901fa18ec3d08c0d135a14fc43485830afe1dd44da807b11ea0e3a4dac52312562af44d249ad8e3a089400282f301360e3a4b5c4590f4208944b580050eb60bcc0b2860708f52546111853e929f150c174894f0f9a0da41cd8b6b071a0f2c03d89c8929f1164259844b11f2234c0928601150a07fc30348dd83120424114851d0f1e1ee43eb80fd129e1e7c01789510f86237457e495182121e3c173894f0f3e00bc29180fd134a01ec4d5872906de31744a880fd0a3a26b41e5859116f61c2a4d6c38f05e6259e5998955958214fa4a8c57f0b020cac20282ef071d253e07e8109045214742918303129e1f0c46e82b9045a2a1433586bb0fe208140fe82c30e0a164460883df079e219431580e10d2a2a6a4a7c36f0a3a148c1748c5d07362dac1c683cb00f6272a300c51d0a4612cc22588f911a60494271894e831306243a044999212237a0c4c49903121804379c5430f911806084878f0f721e7c3e5802f094e26ac208872905221d6224cc7b705ce062424c889d0f1a08a428f8a0f0aa61be437785f9110a1e744a5807b01121f04649872713da11a224cc577089612643c38797005e0da429f8225000a0bcc4d686f30e411266225889d0aee12643c183690a7e088c1128773000a0bcc46f86f910822cd4379871a8933112c44e857706d214fc19f85530df217e43ce894b044a01ec04480050e4e0bcc4da433f895e1e720c4c74104520da41cd889d0a860cfc3c587b509321efc64c84ab0312186c20380890e49126607e839b06d2148c174838d00f6252219fc89d05ce0e6c1b4830306de147c29182ff107e10944a88a0f093225543d9813b03120f2c20389690e42022411889a50cb6196401480250bee20045fe80cd08ce19f419f8601190e07fc02344998aee1e2409d818908060cac28984510932091429f495581fa19e61b4851f124a154c03d80890dde23041c688850e4619e451b495185fe0da45b584b308061b74195489d82121f42438c8df106b229c377461b8a4604ec255861a8c7712bc2a9802f16f61be22aac3a117f111ce3a288710f41042601d810908e6157c2aa88350c76254444e89670f0d21c63e286cb0f5d20d641a863b0aaa0424239855f10be21c44aa8967855e2ecc29b857f04920e4c2df81f30a3125563c883310f0921c601d87db06621ec241ac10908e6157c01d892f05ce2ecc4b3887108e604245ad85550a421e2442f8785106a25524b3c871021211cc2ae84c30aaa157c3c1839d12cd21c643882e708e600ec49781091766157a4d5c5231989259e3ca8091139a0f74470c2890e3921c6239858b0aaa04242af85230e6a217c1d187850f0602444e6802f07960f744d5871b01c609f41334835906a30da2aac10908e6157c2aa88388b4f1e94200871e8aab08a421485a70aaa21c408484730aba130c2d388e116b614844aa865b10421f0461b87aa92ab148c49b822f045a1e9c04481410e3e0a443a748e184821e52438c63b021211cc2ae8871098a0424239896c90e303f408484730aba148c25e885f0e821eac3ce802f135518ee08484730aba12e442c84b70b4e136c3a0460b84821ce22d3c10908e6217a2a3c60b1905) (q (ReplayFast.packedGroup 6 0xee2c08c63058d00e60678023021200ec29085230fb21f6c01c87b1012224dc495865b0fe2126c41087051266312416784e308be055c3e34039807604243ec802302fa06241cc81910f4600e41b4883511c506461cc84bb05fe12541b6845108a60cac1fb8914819f008c0be81890a42148c0c88243019e108c1ca87ab126e196c4108933059e0a4c3c18c37062e1e22149c5210a4624dc32d882112660b3c04889cd0796008c0c484230aee17142dc8513056e08a42d0840b05260c5c120440b8122148c49b865b123e0a4454a8726872b0e7c25d82ff0dfa1252067c1890452033a121c1890b8a15dc462424185221f8c28283450875064601d892f0076008c0be81890a42148c0c887b1012224dc4e682410cb60f2c4108933059e168412187a3186e1f1c18bc4b50896220c23c4243873e12ec17f8bef062e0db426a835906550646121853b032109062148aca83230fe41cc83690a7e114c48a4189832206242a18241072a1ea43da8091139a0f6c1ee87cd05121c921cac18904820644011852302fa09443d5809110fa2a5c123892a86b7196c0448a6484831edc1ad82410f190d6e0c887aa866303843324189832204243dc87ad01220624198878e831304240c88188866327341ed83dd0fae0a2439443198de622720c8c89d03221bca105c0891291064644e819105ce082c011851d0a4605f4157803504a2092454b8887048e154c37c86ef10822054495822d0b2201ec09283cb033e1a0c00c8b328417008c173819104161f4c128817d055e092429b803506d2171c19885bd084a0e4c3fc85b4834f05f40d38b32841712d422588f302fa0abc1288b33049106463c6889d0a8606443e441f18afe1a9a0c8c89d05ce06443db8023006a061428e852301fa07c4123892b0aa62294046807f0df21bbc4208815045a163c2c881cf079e068c3e041f1804605f41b4820b02b215fc2c088ab11ea01ec1ca868c806b05f41b4839b05fe12ec1cb84950dba10942298005006a0caa0c8c1910f19056625a844b11e605620c8c89d0a861f243db80fd05ce148c0c881f1048e24ac2a980890df2210411687d30f821c9c0a082f585221d5a123c7c109521e720f8c02302fa0e6c17f84bb092a1b742298915115602240804191804605f417384b5089623cc2498b330a2622ac434807b011223d408089b282b32ccc29f410186de1fec62240d7805602ba01cc03b02121f641b487cf0896008c0be820b096a23cc599853f125e1f6c24984dd072a05640028883024611e40f888f50b0e070a011c74101ae008c01c82e702020abc0c886a30b9a308c462857f06b5064615781090796173461188c50afe0cac1fb8b9c8203035c17382af01ae008c173889d0a8606440808091048e1ea2080c0d7004600e4173889d0a8606442e688c50b06091c3d4810105e9091e01180d705ce17341238191084616fc28b84db10562b820c8c5cd1846108c46285bf0afe0cac29a84230b9a0e6418c81910a2e20aa198c57f0c15091e06b82e7055e0b9c12385810afe227401c802306621a8c1adcc610f550cc606b802305ce091c2c0857f0b0622742a1803906620244080835b05eb1734392877d020a207c570865b05ea1e6a1adc2c70b9a108c2df8517105610da198c2c70b9a108c2df87a90656145c198882b08750b1e1cc88f51719091e06b8023058e0b9a0c8c397086a0d6418041838b9a2312080c5210a46060a01cc02301ae064417385cd0072150c08087cd055e108c4628c230b7e14d42bf8517065620ac18c824708e50c661cc89828073173408480390fad064629085230322150c17385cd0632024416385770afe16043e6832b055e108c2df851710560cc451c8a0086630d6c0264319858e14d42bb857f0b021ebc19588f507320fdc1c442c78b9a2b8a121c3f906d20e641634191821200ec3ec87d70203173401cc57715c5008e2908523113a008c04880390202125c390818387ce26ea080c101113a283c44e80230122148c49541018202227401180910a86035c0c187b50f760abc2e38577112a16f42898425065613f445483cb1399060e44e802303060244291833f1255060e44e86f30072227401180910a42148c22584b317ba1c9c0798a470d4a21042fc899d032208c2080c0390046024401d85210a461ef439683dd137500e63db80230662104406b4023913a150c06b810905ce090c2bb85830afe160401187a50f521ebc1958c0d0e3e04042a988df170200e43ca41018eee1be44208917050a1d3a01cc913151a060c2058101086d008e44e80390be222742a182e7048615dc01c83190046160c3c087c50e5612ac300c08913110c6630d87cc80470b9c121857f0b0223d401c8577113a008c30086b480471eec39589ab004600bc3d084b3073630aa01cc0390632227233cc4af09561e6201cc89d0a861f2417382430afe16042c185770a6a14cc44e867900721ad62bf858111ea160c19f85530efe1bbc40a86f9108214d440f88a100f6235233cc8f501861e041958c4500720e3c3d0807b013600bc00289290eb620f448b424384861eaa30dc7b5181a1c92121c89d04860c661148523141e324c60742438486227418c85f18f6e125e60687268633090c44e85430f92227428e844b00720da429f833f044a154c00286ef05e6026c40a83190b21) (ReplayFast.packedGroup 6 0xc402e87450d1600f43bf8573053a0f54334866d0e1a18544d487a103620f642d785070b6203f45d187cd01ae1f1a0d8c29d0ae60f54334870d0b5e141c07e86710d7e16c42188c4f06a21f1c5d187cc807b0aec1b786bb006227f43b682750e560f341ee803105760dbc35d805d0e8a27f43b680fd052e0acc61d827502161cac045895b0c261854313866d0d7a03341648431007a07dc1a7804d00de001202ec5a305760dbc35d80310d1627f43b685fb0efe017439581b113521e84017861705161d6a30bc0fd153a1bea2fdc2bb06de27f435d868b0eda00c40d883cd15c506c614e878104420a5c124816d01fa168c15d89a90f4200bc30b81ff04e61d6a047c21f109608f2018c2bb06de2b7c1ed856913fa1db407e8853086200c4031881680632f6c1ed80fd08620a8414f8569157a164438587fd0bf218bc52881ff14ae18142fd895b015e022c0478bd700620d4451a830f09d206c40ea4abd853a1dfc552c2730ead26a61d189a8902f164440b8a50804b023c012485387b615a4429468b93fa1aec55e8aa5053a2bf434587d095fb1f5c3c0841f0df217e44ad8af781162b8e13a872a954b2b7c552498f805e12bc0ce489f913e263a4c1c2d31306163256fc56910352a9655287d695af107c3e84abd8ee21a2c3b74ab7853a2aa613b877e8d771aec3db4993883e1be407885f9151d1aee55182770efe192c02ec3dd01160a7402e46b9843e142e3f0823c879b0f74045805d81fa2b1402e86710d7e03f428583cc80bb19b433886150d7e0174058450b88321a3435c86bb0fee264a1e6c431079a19a4335866d0e1a1fdc30a80b106fa2adc285430f800e011217ec30f0622128c17e450b8616142a2b8caa50fa1142e1aa86950d2618ac30185710a152a9607e8ade8bff022c30986150c4e1fdc33680cd06fa0b241618af915de003419d81ff0bfd2a8e4fe876c8d0f132c3434a9b83ca12124fec9fd0f192a5637c8841120d197632e854e93fb27f43d540a98152236a542cbe9195d2a0e09d813315e127f64fe87b694cb20545f48a3694c315a4334866b0e1a205464085af11da0f4c1f2850915e2051451b48d587ce235251dc5690ca61fc4386866d0e0a16bc1618af915de23b44f180e90c0a0cf426583d30c5527f64fe8a3997721f4a012c025016128de3f28c81045e0f4c56b49fd93fa1eaa513c67b05b927f64fe87b6940324dc639890693fb024407e8aa50efe09f44efc9df07ba1c9a4fac44d08ed27b62618cd093cf0024048813b005200bc0948aa893bf1eb44c74085843202124e9c3af0b61016e02d80091779273602d80ae9397295c26585ae936b212c47c49ad8a7608f24d5c82d1046228a4ccc36b1711124e11e815d092525ae4b5836912f62d145e88427064a0fcc59d40bd80e202f24c1c7050d8e1a7c5c3837492d72f9c2b0491392f61d8a346c4190d190216042891292a30214587494f8d3204b41164949810a289a489c3651375238e0248651040d22b609e88ac80bb017421848dd81da32e246ac81d13c5006e00d82f8915b0b6c234489785a6225a455cc4300420e32453cbe10c09200e2b787b08f8b0f9c37e870b13c51ec610a87b08e4b14a429288028e471f143928722913b1a64626489590822ec41c6488b8dfa1c2a438c133115a1bea392c6fd0e49062637c88410311217610280ff1191062640f81890ffd1c9638588da8dfb21043fe86fd0d8b1b1410c8bf68dfb2be437e82c30e4a0b2241ac3e3190120ae22084a1164d1fe619c8c04879b10541e645f18be232c23edc6d90a211f662f0863502e5122635f86f68313003c10a829d0ae61bb437c865f0ffa098c658818905810bee17d84888f9f300c16047c78b5e14342848a2a8f7b15cc55145a987ce16a23d8cb6d0ffd1eb63f287f711151e8e10182c88f3713fc55747878956152a3c1c0f718391df60ff82c88ef315bc58a4725840a295a37ec0e701ea17aa362c1bd0d891bce10c808312211b761508b4c8d8b31fc11646b583fe25ca346c0ed08591a2e2b48b148d071b24236461b8e261c44420860b910a2fd22f8c8790ffd171e09984ad154e13b429687028b8b07fc53045a9812e15a44f3852f13e5125e099849689bb09e43bf44978ffe21e45684493847a056c6214473849e26a222fc0fd0a3a0f6c40d85a910a9063e229818e88a30274460440b80461db21cac09f0009055e29d817d02ae2cca0c4c07103110c662bf868a862f145c15b85c0862b0f2c448430d89f211ea173c9990b1d0596179816508f50a4e18a83008487147461041dd8aee2d720c8c58111e9063e0c08494831303b40ee4157896a240a084c4b9019f0e84668403589962c1a011c023031200d417385cd021200d40c480cf05cd042621182af04a216f42df85370afe30fc28c40cf8b9a008c211817d055e09444fa85bc806b00d418c403b8aee17142dc403981d22ef201ac039113a00d4011817d0312108c1ca85210a461eac3ce8091126e24ac32d891f10420c344994035913a00e4067878d004606241cc803506d2055c45386ef0212144c01d82470aa500ee1b4803b02b104260c4839906d2229c377802302fa1b1408441578312108c1cc852302ae08bc32d891f0156038c078872b07f6063c21c415786d20e6403d808910ba1caa084c39909262bb42288c631229))) (q (ReplayFast.packedGroup 6 0x1b960a8879a8483100412041ef844a07ba0f0c02303c11b5601187b08d530e744b5430f80a20c3a343c0230de510de0c284368c73008c48844d9897a1362303c44f125116b601189b686971164303401b8696006a1bdc52b06f509a610c822e817f02fc13440f581ea0b22018c0310fa50786078899e817703c454740318176061401c87d100621db40f088ed13c60f9404889110a9e14bc10b82190df21bbc42087f7046a24cc231801314ca17720f0c0390e021f42018c0390fa216b42a785690dda1c342d786f90ffa00c421482c103c21aa22d6c0390fa20a743bf897d0d790826104804c819f03e446440bb8fa6033c01c87410fa202ec0488a3b180616b205dc039019e1f443a080bb0df2153a067c7d3019e00e42b487410fa21db42a786ed0df21bbc38687fd102a2bbc4e08af911da0f941e986390d0e16ba31cc29d175e1dfc2748aa4819f033c3e98459007215a43a087d10eda2fb4376870d120a18e427484cb0eae16bc1398a708c732fb437788150df21ff42b4890515de278c19e83d3175e068e37d8af0819f1f4c23f8c8f007215a43a087d10f82153437686f90dde1c343fe88150a1a15a448289c115de304427583d315f500e601c81a3097e033c01841a5897e096c0ae81a50d0626b448145fb924e2c7227ac5cf1679068e0d180310b9e2cf401c41a3807200c436a87d30f821db42fd844100720614018825505b213d43ce849f05a62c8431c88e912a219643f888010e0a258462f81a308d1035e07480d68dab00e4018825b0fa61f04372877f053a1da436a8aea8dcb1f0401c825b006209cc3ab86d589ea17ee08487c889eb00e42fd897b0f390b661d589ec80731d0401880390b9e1b944a280310dca00e42e783ab1302162c6478833107a1dfc2b9829d042a24e43e086530cb204ec32f880111ce1f246538441099a1ec4456846906c60d9416c868f064617b436a81af09e920f601c8833012209f439380f104f617143ab483380721b9401883ab0f8e1db240bc3ab0f8f093c66746e58f3a00e437287c5805e02443e2877f107a24e23e2c27d04f61c9c0178a8717891b9601c86b100611b3e4a0891914d51ac63b6868b8b9e2ca231cc6a50d3e21043828937120e23b44518c11042e08640a286748b5b0b0c57c85ad00ed185e2b488eb0b2214b438286c708d1124627188ec8773184c05641b181e206c201cc0390fa501de0748ad8807301dc3a086170eda0ee451d8937120e085c0928c930272291427188ed0e161ff401c43b98eda02443a085a3053e0a841dc83e507a618e405d870b11da138c5228125120e196c48f8491150102ee3fe80ba8c731db43a087c11926241c3f8866d0e0a2bbc58d46178062141e127861714621f043ce8c8b05a6141c3ab828b0e4e17fe07883e70bfe250203bc0770fa51846017819a8b5b284c49b402981f22bbc01486e480ef01dc3a040098012029a20dc0130d3101de30887c9049e1db40488077147621c449b8907042e04e4530803985862be4577803880ef15a40188429053e0a841dc83e507a601dc1028a57175e17bc28484470d6e1a2c04885690b5901de1dc83d307ca0a8414f856900ee106c07c8a57175e17bc22386b70c721a2e09c8129037a1a645de836516d918e60488569006210a42d6c2350ca61c3465d441b87720f4c15080910ad200c421482c9115e19a433581390e1a1f942d689370d321ac420d407787720f9428485ab00ed0ee604885690b223204385866b01772104577893715a6241a03bc2a1053e0a7404887c50ad218e407c8baf0c0a0f4c1b1861d0b221bfc38583b9108202ec03b89368c730b24457866b027228da308c7410f9200c43e986390eda1b3c22c85610f3a129c308877f12720a7451d461193720f4c1f2802f012215a4111868b015a184430986150e1a1f9440a88b90cda08bc47682d515de2bc434c89ca8d9f1db40488569191e1f0464982350fe2325c51d866d0e0a1394275829f05422bbc58085908c7315a4367877f053a1da4393828b0eae07fc37d86bb0cda2c7c30a86390f3a129c525476981e22352367c2730eae07fc35d8b1f0f3a129c0178a530e1620cc35ec2750e4d1aee6478b950f8115861d584bd0ac11a2e0ff887102660a5c11a824912be1962341cba70349185e1d08bc88bf7228c27687050d8e25822b8c4c50ac1141e45184ed026e1a0a1ecc7c10e4e0b4c1f38b1710650f361e98590869f1f843a142b383f62a120d8c3e701162e8206bc0f90c0900c601887b6807b054c467403180620aec1b78aa2806300f42b88031024a00f458e807b147e0f5201ec29d007a1dfa02ec24d0e8900f6018803d00ba09dc3eb8af70dd5017614e877f049e0884092823d00f609dc13982750eb625a439583dd12b6184c30a86270cda03340e682c8807b0aec1b789fd007a0f6c0d8803d05760dbc4fe80d70062095402e873081af0aec1b789fd007a0f6c06b81b193821dba06bcadf05760dbc4fe803d053a1d7c1118297049200c402e873102fa1dac0b680fd01ae1da422083db0ad2278c42a89130dfe16ac24f86ce81af162c2d182bb0bb22d6a01ec03d0062093c1ed89c1049a1d0c02ec0fd07b6278c38587fd0bf22884528403d806204942b4881b053a1dfc110823d00f6227a018c2bb06de27f4345876d049e168c15d836f0d76) (q (ReplayFast.packedGroup 6 0x10ca0f7c02b0b460a743bf861b03de2adc0df867483df00ac14e877f0c36168c55b8707037f0da41ce857d044621442258301037e0fe40f74707881600e439c876504fa09ec38f874f01e2188e04485c48c3715f42d1861b156e19d41ce83690c461aa612a86a88ceb0aec3b684f513f9186e3ce8ab704fa1db430d8675005e1ae2245c57d073a0da4311855b0446244c428848b06011ae66498bc50e4d19d613d872e8c47173c5d4461b84fa275430d8c010e29186e0ff8c870e4d185e3b680230072136c39c403591da278c19e83af006917fe07e8b7a8b0f2fac5e04585879e116a16ac09111720b54532445f805e2a7a22dc4f109d21a3a1ddc0fd134d0db61e9836313e5076e126809d0d7105e64518141194a1c2c0fd86750ffa2b6a069c9030865023e14f82a11146050438586750ffa21041648bc100ed00ae3e887d301a6023c01581790b460aec00f81db06010b1e0d1845e803f0da45a28a4907760f0c00f896683b7176443641bf86d2088c1808b4514920eec2c3801f12a905e61ce808e8243161c29f41098cd219ac38687e5102a16bc0de85091795034e047802b074e20ec084808f0056116c3bf81a3053a008c1d3856901a612c43a0872710a60da44c6812100f62bb40bc881e834703c40448a7881a70e9c14e845906021d0424b875710a6068c393845f058207dc1b4836d131a04841638151192206fc06981da88bf085414e80230ad219a4335865f0e1a1f9440a8263137e207c47688a101be0edc03f862288b70424047802b074e088c22d844b06d214fc2c28c6310e1116e1d3822306021d04429887103df0da41b686a7058d042604783a7005620ec084808f074e1db43a0802b049e2f24180877f011e116c3ab828b0e4e1f2414e896303de19a222dc301053a2b4433487c903df1c342a288028213023c3b683a70446093c521827309361d0422d816d04920a5c3ce81090eae00bc07886fb03fe07bc4b2445b94aa09cc084875701e207fc40482c8811f0aec22d89fd08b600ac2d182bb011e17644a6408f88b600ac22f877f053a17fc3ca87650f4a1ce407e82c30cda18544a5807b049e023a2ffc5690b13206c3db445f88be1e543b287a50e7200bc07e82730e9e07fc4d3445f8072117c3cb87670e7617fc13a87208a0f0f6c42a445b8056235466487ab00721db43a085450a0e1f221ecc7fd10822bbc52b81bd978206f403f8b9a82131af43b6402b8fa61f041ec839d06d215a408485a308b600ac2c489130602319c39b873b07aa2a8433580270fca205444e8bc28b130f64084845b06d20e742c486170f3916261ec81090056116c1b4839d0ad2008c2d1861b0b62104c5a2830118ce27842c489030e29186e0a085690e261c443fe8841102a0b0c5e180f1042a1bf43bf402b88b60e742d18297053a0a8414f877f044600ac489830108fe319c48c80fd0c361c54383827913c11c1e07e861b0e2a15a415c866b14a219d413c872e8ceb228c101870b18da17aa30dc089173e236a015c79d073a0da430b81410dfa0224078839d06d2185c0a0829f0542186c33586130592029c01588e28c3704c40a281410ce9185e4678441093e22441e5861713c60b3c44a870a88b715a409d894108b6186c49487968c37250422d85c7805e2a843db445b8f3a04ec2568707085210cc2b4802306de171c3d4877f042a1b5447587030886116c1f5861b13a5250614e877f0f3a00bc09d8bc50b8d24ce044898a8b8f15a42e386fc92530ae433583d492331cec3da825512e9240e0988145028203c404482c30cd619d63f28815045e23b46088bcd043219d2467c3a70ed71d0463387c88dfb1d5c2b8c2790e4d11ce64386fd040a1c2c5e68bae886703c40448a68821304243e941ef824a19b458e861517a9042608487c082430fec5b0410992060f642d182bb073a048408484730ed6319c39841098f9204243a0412186d20e742d1847f0a8a0c04489876d024203c448c412186022d14209839d0b46244c1b482bb043e093c42f857108661f842498b8d003e0e5461d8177052e26fc38987110ffa205416288a303ee1d5c13988cf024207ba481c9030f39246648c876c9207240c494876c8b130da41fd8b8d003e001417c8b3304f21622494c3d906d20e742d182bb08e624665ec8726920700bc4814473873a11ca481c0f10ad22a7c4d380af040a184c40a89030b1d244e1ce836918ad244600f80a0920730445e688e989d62eba1ecc3d911ab008c46a47a98a5e1c0c47584e507620faa383c4ad05a213ac38343d984b60f643cdc7650ee21d9c22f803887b30f6412d85a3057623542a288e90f361ea2474c7d308be1eda378c4ed0de10f663d580390f821d043e9879d0a3a147c2908c8b154e0f6464d875684b723a446a854507421db412d8c190f9123a646a85450f561db43a087c90a0e1f4a46ac0390f55233e00d82f90692076a44fc1c111e903d610280f4834715a401186fd0e161c4c4768591179a16bc19e84cb0d121b143f8866d03451b562b986d49117173c4a248538ad2214a237c38908de14fa438c5350b0a161c47a838890a70f2c1fd859111161c9a41ec4b71329188e19e8622906712845ca480396ce26fa3d8c0e304cd1e6e08485d919091da613e827b0e2d09062ce82408e03008c40146f38a8625c20e5c56f0395) (ReplayFast.packedGroup 6 0xe844a385550b7e10d4246829281b3036405541c5852e0db43e841b18eda064e01887d5038a106c0c9877f0f6e0a6414d835f0485064e0e2820d0a6e14cc20d82970efe0a6c18c877f155a064c3a0832d06de030c1ff843701c61f8c0d880af0566229424d84a5067e0c5e50c87c883630dbc21b80e30a2e1f242a180af056623220c9c24d187606c400287e10e4e026411e40af8e161c143fe85f9109e0b2405781930aa507161ba831708361dfc0e2874086eb1f44197c24f16850c5e14b824d18761f4423987e10bf5083601887d5041a152420d858b052e0aec22f856f05320a6c18b85db0b7a104c3db80fd0a0d090e2a785530f6e148412180fd07b612dc38287090d3e1afc1ba8431065e0c24031897e862f136407c80f10ade108c1b787270bde0c5c2a1854f0dde205416c858f08b62baa18bc5c10f920c5c289884289b315bc1b784d90592232433585210a86205446c84230b221c9c1e58317843e1f244bb83170e821f8c21b44d98ade13643778815161216441f286ef102a0ace16c82b315d513662a785210a86236410f87c912ee1d040ff8aea896f03f452888c90cd62054121448b886e1cca22fc41b0efd0d7e07e83db0dee1afc21886ef102a1be43fe8a5105b216444e380630ad62f4a106c20d068b00c43ea420d88361dfc14b87d106da08340e2c1c50ade1edc3ab83db10322bfa106c45f038b0a2c239406f800625ec61f804d041a01bc1af8345064e0712239c1b10e4d117e3e8858b0576093c3a08c3b0fc2001414a8099163911462de839310dd0d562ed85bc836715bc0d981af17ae0d52219c4af0c21102e1f2840a883706c435e440b89e216521e6c5830fa90e8e3a8875d118906c60d8852715650db62e488c486ab0db45648864863b107418e835485b315b41e6405f8836241a018c0550a8200c402a85410a9e1be4420805f058e0b64325405f80aa15042a786f90ffa09dc13d83a305820b0c02f80e900aa15042a786f910821db43ab8a0107b307ec2f543a384f609dc14f80550a82153c37c88410ffa1db43ab8a0106f3295c03b87a285b3264c02a42c7942a1db215cc21516da207a12dc13f046907be4a785e482f31184476412b92c2073c44b410986f214bc31c40d38276261c23440b38a5a11aa047c08b10d60b0a02ac01f0fa100e61c482e30655007e00f83a313da007c02a803905760424205870701a601540848039011e02cc33a877e816703f43b680b30e81034e0698a2c8213023c02a82770efe15cc14e82bb00720a3c085801f0746162c521886f096e167c5728b8d06262d1420983d50cd21f2438685450b61034e2ce859f09b102ce13d827d0eae188c393408f80721eda02ac01f00aa130c05983a919a1015600f80550072168c15d85d9145901563e985a3003e00e405982bb00aa20f44d44055807202cc0f7836f0256042439e805507aa034c0bc82c70e2a1374397405581fa0a74150829f011e1dfc39782790e2a236c04482390e16051409887fd108218b45de8a5100aa209a084c0fd0ad2008c12d87230f7e0ae408483d485730a741ec877f0e1609e44f18753079631dc2e2425b8ad204ec494829f054215a409d82b907b219ac3858aef16e908e646d808913ed04ae2b4873b0f661ed4095813b08822f8c2508833086613ac3a887210f5209e4380877e846f21e43be412b82760a7404783d90efe1d44385827911da3044095872083df07bc3b680b3003e0ea443740b380720aec4fe80390f3607bc059886e83df00e42d182bb0bb102ce1d1801e8073007c0f7888b003e0b6400f83ab03de173c4c080b3004600e41148c8f19261d043d587c10f920fe4220889106c214d436a87f30efe138c13e8a5f0e4e1b340448c0683df007c16c81ef0166007c11b87d30e82214c5894237816608a43e987410f82324c2b482370efe0a7410a82c70be223ac5778af91586194c3f885ef0cbe1c1413188ed18220ed46144237846e10cc0bc86fc846f0f64047870b0dfa23b4608812a83df2354059412b89d611ca059c76d003e205c059876d003e04ac0f782370ac107be25e83ab166208e42b0412b803e0dbc12d877f0ae607bc3e98aeb0f8229ac33588151822163c5e684eb0d1e177c34486450cee114416c812a88a30eac228412b8e8229ac33686150cd62214334870d0cbe03c43e08573053a007c18187c9191e14342208b3705ba11a409581b50c19114625b8a4284b709cc3ab81ef803e1f4c2b4824f05b228c43a086bb0f9102ce00f83ab0eda1f1c12d402b8ae602cc20c88e504c5007e3e8802b0b46007c0f784f50d5107be00f87ab007215140dfc0330f91007e3a0845103de00ac2d1845f073a007c24581bf0efe171c3b18797042a068c2fe871d00f62302245c39d0b9e2dbc1fc8b8d11ee2d7a00fc4510056117c2d1848b073a093c00f8bc90601122e5b8823910b5117e22f87ab0817102c01c445f80561e7413b85e70efd11463a081ef0056122c2d3877f0cea185c3ce839d08a225a422f46178f3a179e3d586cf0c95169e13b827d0c3600bc35c876c891700ac2e783a109161dfc34585a706d2179a2d3c4290b4e1e743e286b089172dc42e785a3049e122c30b470793fa1d922f8c13b0ffd169e2c587650f4e068c09d85a70f6217c233ac76d0f6e324c07e85f08c371d8c3cc871d0276))))) (q (q (q (ReplayFast.packedGroup 6 0x1d02060c581018107766088be90ea504063a8875b0e922b0c57783df079e2afc432405d86d20172034c6f90dde1ff440a81eb0f76082c3ad405d851609d420283f5080e027402e81010efe087c195857f036614fc22a800500d208243a187590fae1f2c0ee87c284132c740108b58820310141fa821f0201017620283f5043e0174080c1f10655017610f83f5080a0174080820d04120014433832a841b0274034873f07363222034c21f049a01a2104c57f065504060d9832a80bb087c1e582750516030c02e81b3041204020f5c5910b2a15bc5f2405d880e0fec04e821f05020f2c1fa840504ea0a2c0f582090f761f343ad85430a961be43fe805d047a1f84105caff0e89017657f805c8413279428e856f0a961d243bd86ef09da314a0f5c7910ee60cac2b7857f03661a9c3c587890a86127450d411d863204720eec56f106507163c7834f0f721f0c3bf87590fae15bc37841b38afe2e2a08dc21f049a142a08cc119023609220cec21f04960922068c13b033902661b4839917b101be36f851080db026409f8bc0806701b4019805f051a1cc413d877f042a0a4438a80f1041501b602f87d10b86040c12a885e80bf1d0400cc05f0366040c3e987d104aa217c4238be7168a16dc61d8413073a0da43bf806d006615bc00c89690f6e21541e58b608033095442f884717ce2d142db8c3b073a0da45e88bad00da2d841e5810900f622ac1c68c4300360064068806f048a2844104819e83671f44081803304aa0ad461d822312ea01b41ce836917a20c6c48a845704f2218a0d3c36b0655051e27c89f480bf1f440818255175a0e741b4885f108e2f9c5a285b71876069c3b640338e821f440a38103006609545d68301073a0da45a28bd10b6e30ec0d385c30fa61d5c3b6865700bd069e10f83950925051e3e8810310be09543a041099142208c40f405f84aa1f4c3e08141073a0da4423876b0936017c22083151335040e00087aa81af1a242b68bca81331a64117807f03dd023e2768141041d01b62e48b6880bf126c25f87d30f82195c0a08702807705145f940318cce1e82012c02309520b4c2a888b90ddd00061a2802501e2000404740258002009406b80910062170c56387d101fa017a018c727004a09f401880d70efe24e432d891f12ba1eda018c727004a00c413e80d7125e28543f286ef007610044638099143d00ee0118401115224bc4638423056e00ec26a8241080222a4211803b09aa24bc46382b7149e1f4428c89d10fc615442258ae10876126c19f886900da1d0411f81a681d306b40f540d781ae1db206cc5c30fa1035e3258025804a1f4a02fcc0305850096012836f00be327a042c56f0571017e012805f0eda021402f876d00020b0c0718c471371021633587e512721dfc2c182b506d9017e000876d004602443e881930f9e153c6018529042e086437c86ef058621043fb881501d203e448381090b1e0214009805f08c626f4318814703fa01da04cc10313a100963e980250e4e000419782750efe15bc2c44081865e1eda012c7d30e4e1f4404c827515d600041b781ff0df619a4335866d0cbe205430a884f05b22fa4205854f0a4614742c883cb086e038c012877f04c206bc15f80810fe9026614582750fa22bac3bf856f043e0dbc3a0824d187e013402780d70b1e138c32b815d047a02644938177007a113c260847b02460bdc19381c281af15bc00086ff0e161c1432f87fd0d3e213c16182c11586153c0fd85230a42035c0d98260817720742c7408585b2102c5f481fb10c900061a280d9052e090c00080bb0efe0a6414d81c5057a03f407c80f112721964324865b1042247c329865f03ba00c449785c30b7a1524463842512d2035c148861d0746083410a809104be0cac26a85a1015a0f2c04289bb06fa27e400581af1009097e12f80ac838b000405d81c50efd097e061832d08120c3c46888a88177000412180bb04fa02444ef40bb8062036414b8243125e231c13d85490746090c06c85c300020834483865b123e09f405d8720841b050409987b3129a1cea0d8c13314f503660188243125e0a5c46380d901fa1eda06cc20d000203640008243012206c430987e50f5a24e41ee877f04fa1ca20d8c1b10001083614b8031048624bc46380010122008c49187b881b30244011803101b107160488a6683630244055415b842a18e206cc54f0c72232437c821503be17e406c8bff1339042e1e582668003090c0e280010ed900a61b1837680030a5c018892f000203f41064001852e0a6414d829302b600c449788c704be00041b782bb051e042c57283cb0526056c018892f041a1c9c3a0808b005206c430480c90d6602dc20e80bb164a10b2106c8c70f6d056e10f8031125e231c1268c3b000a0a3c0ad823d00f602ac309891f0fee1bdc393820d0f6d0a4e018892f05261f42153c12702de1122149c5c308a1090e00087d2841b273c52341c580021f4c554876c836318a43138615109e19ac058864d0aa5000600083448327024431c4001832632740d88091004600c40e286391392153c2948215042e08641f286f90dde21042fc863d0fee205448380d90212163c00984630bc200044de86630c6619dc15382df03ca077c16a8433028d07160d88297038a159c2c1877f12721fc43828591079614d43e885c90846) (q (ReplayFast.packedGroup 6 0x1104361820e832b07940ca45b183d214422d7c86911e90dfe1748b3106fe0e3a2d3c56f0b3f09ac3bf459d830a00ca2c9c8770aa116263fd803889eb24441c5411f823e0922229c17d09e90d7e229835e81cf0a6c07382c28b0b13dc45442e585ca12f423a44b984ba12e22b0c25d16b515564ec8248803314c442f81850a9215542d185c3003230ba2aac531108e2f9c1ce8bd110be15243ea891300aa30b2298c1850a9209743c6805500661f52293c00118662ee4632451f88a6001220cc8b51091060e0c187b6876b008c10f876c85332c442368478819f008c14c8203019d0af6099849883971bbc40a856f0b1e22840e583b508b50a6610a80230a9e1be4420822d025a1ff431c8ac3057a0a640fd82c081b7106406d842c8a330e6c1cb441b982209a460588d70b221654116841b0ada04c463745178ad203d228ac54100a90b6616c87c8836706cc3e4447f88fe28ca289c9810f91143e4bb87c88a1b25d43e4450b936a1f22283c84d0f91055e0ab87c882b305643e4418f831e1f2227ac90f0f91137e5db87c889b32a5c3e444d390fa1f220a4c1490f91131e64287c8898b22c43e444bb96fe1f2225ccb830f9112de54687c8896b2b9c3e444b38a1e1f22258c47f0e7d125647887c8892723e43e4448f891e1f220c0c1810f910bfe17f87c8891b144c3e4445388a61f220bec17d0f9111ce23f84c488db12c43e4446b896a1f22231c4b90f91117e25d87c888af12cc3e4445188fe1462225c4950f91112623f87dc887711fc408430188fe0c02219c47f098d0f4e42c87c8861b197c130402987a600a20b1c163089a0c3220dc08d1681102e1f38a1a81670504059440987ce1eb2200c13316f90f9604484e509d6008c134822f046a085c0a284610fea15341eb83a399021bba173c29d0ae60b9a170c2e10022004c11943a185360a6445388a086eb00ec344436d889e0d7e112853e86ab1fc438289b082f3008c37681790a990d3e10a826481eb01b407a425b811a096a1a2c02f12650aae4e682a591c606f42f541f18ada0f3c2c641838556160c0c1411d826e047204cc29d03e1018e0318099158900862558021127900ae152802a8663172c2de432f89c6282a196cc91155d0c962c885850b1d008640a8885026e008214fc4ab026e1df43358885102a00820f0c3b10a61016e07880890046107c0f0863911921be4150829f042e21042fc823500b602c218ec2e916a109a603f82688637008c54a854c86331be44208215126e1bbc40a86ed0ade085401188a11822163c19e83eb08ba0ec437142d9889624d209acbe908160b643444127824e04d43fa4315804608542b986e285f30bcc0b389ad08f50bde41584ed111d0b9e0ed800f11ce098c2d784d3022201c438742e38afe30f42dd42df8afe145216ac53908aa00e215fc4ef03ae0cec23642bd801e2ef215cc7030e4a14b417342938b9e170c14942b381360bcc1c8429393fa1e4a145c6c91055099e04583e704be03cc3098a8e84bf1fdc40a8a22806b0a742b480550a821bb437c86ef0e1a1ff440a89bf0b5e00d416041798ca61bfc0bc822c848b21c442440df854a098c06f85b0848713b44c1424197d216541ef8688847f0854416420b89be11ea104c21f049a23320f8c05510162b12059c4ed11461c2c38288410d8e02cc11641e38752250a0edc2a304c2078c2d741c98046153a0e2c01d01410646011854c83130c94194850482d70e745c6411d81e60f8c276856f0b261c2c316862f007e201c08cc1ad03f2074a080cc6b071d03d65f48bca81ab12b459340cb87c6286a057c0231212153a031c0fd07c602644e08a5103be02bc37786f7102a1afc4d88ba5086203840318664815f02bc0e3809914a2077c1f189c101fa153c28e89af0f061c2407086bf0862018c47186090c06237c3598693063902be04c8a5103be0f8c4e080fd015e080c06a854f0a4614744d787830dfe1c2c070865f0c5a182433286b3083a0edc13281c90195035604c8a51015e080c0ef83e313821bbc37b88150d7e26c41988ba4815f026452881df07c60a5c07e80af0dde1bdc40a86bf179a16542c88ba508620ccc2b580e1198102be606874701fa153c2a189af0eaa087c4bb80af0e5d0266335866d102a213c4d7854e80d3107c0c4827d0e91017625585410a9a1bbc40a86f90ffa15a407a8bcd11d21fb2010c4ed1219006e04e805d1366087c04c809d047a212c04e805d131a027410f8099047a006c60d82e3043e026404e823d06d2047200dc09d043e026411e802105160a3c13a805d0502006c17c832514e6076c0b58119056e1f8c03481c4818304dc27686f115fe1494335888508d502661478099049e1f4204cc05d043e027404c80c1089e0da41c781f1032214fa060c09900ba02741b48b4f071d026604c80c080d3082c03480d5041601a433c81ff114a038c53940c186d209d402e809d071e0e2c1cd801b049e0934140828b04160304034c75b0ea61cbc25585530df21bbc03487fd102a077408040c18182035639e87330e8a1cdc2b784ed09522682060c20b04120a5c33c81ff114a038c06a839301820d52105c7910e961dcc3c4873509da15bc25587ed0a3e2a9a104c209041619e4106c1ff13dd082e39e87370e7603f4254880c84131d443a9872f01fa12ac40641eb83fe) (ReplayFast.packedGroup 6 0xc8c2b14263816a02dc3fa426185362d320d6c423072d017602a805d12c5041e083804c833f067c2a940d189da32d205cc56f104901c621185bc801f003c0948a83099a0d3c13080dd00e2178a005c13b0e4a17c410a86530cb2197c2fa8649100203440e981d717e20afc00581ad061e014414d8a7d0172098a01dc0230076117410c86e300ea08ba12ac33d09962bc202ecc1100b908ce20f87d482d30dac1f787de80fb02d403e80c88147087c29f406986d210e2023c2dd0cf61a22003c007066a011a00fc58b125e028c1788549003e05a40ae84bf0b26095403441698146212c29a81691202028a0b4c76d0e82028c1788549125e007c2be877f042a15e42bd832b05ca04940b4874b05121c5c04b82330cb6247c38b809714fe1d320b4c5790af60cac172860d02d21e72077c0ef10c905a60b482f10a9224bc00f8293051215f43bf89170cb6247c3938b85091320e459f443f803e1e32172c2f116ee14cc17242f1814605a4497857d087e0bc40028153029a05443c680010eca1ddc39c84970e9d0bc62bc857b125e10fc1958b77014604940b4857d0a660bc40b384750936122402a85150a9a000437c876519521dda244c7730f1e24ec3b0443f8fa215e42bd8489087e0cac3b682890afa05a40518125097a1f943778727125e15042838499012e27ec31c82150ee912663bb8795042a1262283c92f0836129434244bd845a08d410a861088ef05f4283443f8146220c24487310e8624bc051812502d21ce42be8733042a024444c841e8527174414940a382d21eac30d85330b3211dc25e879d0c2e1d04051861b0a66166423d859b0b2e15f4297877f125e01542bd8579087e187630a878c887f0b3c10a8097087e2d2c04b837d07ba20e221fc097042a08bc32d891f012e0cac1a18b85127e038c21f461b8a5e1f4230bc52f0c1a081c3e8459390e61d842b0876e814724bc29780550eda0a0c3c781690af615e42998b1d0b320a3c23d832b05e2028a297c4890eda15ec2bc832b0a6613f423b849b08f60b3c0b4892f0a8215f430b89850a5e08542c987768c2f183414480890e4d18463bb80970e3118363c68169020514d60b487aa891305a41e3c7ab038b0a0c1e341698af615e429988f5038a122424d860d0af215ec47a857d024a185c3088a890c3605a4399893b0e6105a62bc857b11ea185c544860d0a6a05a43b64535917a100c244849b0af215ec47a8535071e1e342a986f910821ff403d8125046a15e42bd88f50c2e24bc2be875f15a21d1c37280048c371834497876f00aa05a43c744898af215ec47a84888c2f15ec2bc8535003a0cac201838e8c1b15e42bd88f50a66220c0e2c8b308f5028606180a082d318542bc857b11ea18340e2861102d11856144872682d3030c497822902d21854150874282d315e42bd88f50a6a14cc1fc838f0656000c27e847b003a0a1c0b446158af215ec47a853301e62ddc23d8125068907162bc857b11ea14d40e287fb071d071629985790af623d4114861501862ddc0e2847a8c2b15e42bd88f50a6a1fec1c7807b0c2a15f430b877502b61e7a30bc5790ff62c4a30ac4bd11c118462bc857b11ea1fec0b5460d8af615e4244c533116611d21e3c0010f190f061e0866e878b0f141e3853e887b0f6c34e854a86bb022c579419f891210b20a5c35d020e10f201bc24d029605dc61d82ad110e00dc0cf450f884610d2165c21f08d60574287817d059606822d7c39d1485034e3c386ef110a034a0d9c36903662c442d7460386d22cea28cc4571622234a21cc2ff0a3101ae21c806b0869176e12c85d59072157a2e7c5d107a516e621185b88b9b15a465e41db8ae6076a06fc57301bd10a615d8a16810b008c04243ab874a0eaa207c429081d1036214840c8b1310a42ed44278852109a21ec43d0f6d10e621c87b6886b10d43db443f887e1eda083c1070f6d0fc61f887b687df0fbc3db439987321eda1cfc39f0f6d0d761ae87b6884310843db442388461eda1fbc3f70f6d0ffe1ff87b687fb0ff43db435986b21eda1fdc3fb0f6d0fe61fc87b68b0f17543db44b78b9a1eda1d3c3a70f6d041608287b68897173c3db43a5874a1eda20dc4fd096d0eae29a85790af616221bcc2ff08950cce27187ee86470eac3db4069984e25bc2ae85cf00d1081e2e8856080db03f4011854f0dee1afc37c86ef102a21044648cab040e16542c8843117f6106c2b6833300da2bc2103c0fd0046153c37c85f910821bbc40a88c91956077c1ef83cf01ae0c8c0368651139a081a034c0690f1a01543ea406980d21e32150c953083d01a601187b70a9e1be42fc806905421cb4044895a85431edc011854f0df21ff415080fd00d2161c658805b0e320de43b4458780b61caa034c2a10fa61f543db8379052201a43db437981fa008c2a786f90ffa1b741ea88c903be0de4155c02301fa2324101854f0df217e4420895b011a161a150c7b70f1a03f4011854f0df217e442086ef102a232465581df0faa0a8428b82aa86eb0dd457845fd8dde205437c88410bf913ce25285430a5214b446b8699120a1214369833d099613ca001c003014117f609d8bb48bf705bc33f8ab086331be418c8ca88bcf087c5aa45df902a1fdc1f38c148bb3087c125823c8b9300bc49089fa8b8f130448e45c189da050424e82b8841f))) (q (ReplayFast.packedGroup 6 0x8c2a4849b19461124123817d074a0054080877f01f2153a080c7570292001207cc6f910821bb4386865f00021eac00487d301a60fe401182150ffe207c03d89990d5a28941fe82e7159503d63ab80010f5600243e980d3003e0d2c148827b07fa1c9c3bf81a31595034e0e486f90bf21ff400487d3004603f4161895b1192077c044872701a60a443ab82ab07b1034e13080cb84fa1dfa052c08916e501b652086f900da01de4208b3480db1d5c00488ff0fa5002603b80090f82072437c86ef108220540368c0b0a5215bc3ab822d0efe09e439383e308a61652036c07700121f040368001189a16442c7867b07be029406584611781032e011854d0dda1bbc01d860a814b004416e406d804612f425483df0a9a1fb437686f90dde1394420881505b600ec5e5400981961e7400087ab00121d0401180770a9e1be442080a50a521fa41e586ef102a163c271806d046a01ec0af8113094617e43fe86ed10260f3c10c82170a5a116465580fd184a294407a81df04aa1f6424240cb814a14a400087ab00121d0403b802309820ba42a787e90df21bbc1e585f9102a256c2c7807b09c60402052c0af00db01b409280090e8200043d58023014a1e7426082e9065e11f2052c12508b200243a080230a9e1bbc40a858f09c60b6425180230a9e1bbc40a858f0df217e442086ed102601dc3f483df079e002407a895b04d2023412a85dd132e043a036c56b001201b403b4009857615242c580770b1200243ce88df0df21bdc35f80d30eae02942b385690ade1f543bf82b50b7a104c13c872701ee20c2052c009067e03e449580a500ee1e7446f86f901a61d5c37788150dda197c011858f0b22032c19e83cf0e4e003c26e40f9814a01dc004879d11be1be42fc822b12b5029603b80090f3a237c37c884101a61d5c19f8023181e1ffc294877f019615c2004c185014a01dc00480f90fe219b457f40f9830a0294004813300021eac1748023045a14a406986f90e1615345f6858f0936138c26240d380ee1ff457f40a580ee008c11485490f82328c64980d30a9a0ae419c86f90dde13944208815045a004434c80d680131d5c00087ab05d20294004872707ea1014195844d09f2240423d40a580022c4c3d5407780021eac004872707f606f403b8b130f3901de0c3807717da1be44208185037a00043d580090e4e1524181843301f21d5c48080a481f306140ca40a587f6051c0fa832b014a01ec40f84dc814b0e644404077837a061c00087ab00121c9c1fd80230e8201dc052854d0fda1fac37c85290faa2104495822d00f6049407c81c1860206b61cc8369035903e6260837e814b0fec24d84a318721e741d287df000a14e40a6821080ef06f40c380010f56002439383fb09c601dc24d84a30f3a0e9443a407789c61d0400087ab037a1164004872707f6008c2a686f90dde210440a8269038224ac116807b011a057c55a85dd09e200040048187037a1d04011854d0dda1be442086ef102a09a40e0892b011a08b437b860f0ffa204c22c8ccd0bba1794340867d0d2e073c17082c9058203e403b80a506ae07a40f2831105f5070627187ab0e4e0fec10a821711ae1dfc19e81c104f21d5c27483eb075a057c002814d02ee227c557415f82be0bcc10541c189c601ec04d8235000a04940bb8279155e07043ab82ef065604fc27483ad0fe906f60c380090e4e008c3e084490b8215343ab831909b906ce1cc8390830f08a40c38741037a06cc3e08a0f19260ae20d9c0010f56002439383fb162206cc3bf81eb056621c420c41eb837a061c3a080010f5600243938023074a153c19f86f90fda2104294882f045d06ce0de81870e8200043d580090e4e0fec011856f09e61fb40d9833f000a0e9415941bd830e1d0400087ab00121c9c1fd84e303d61dfc24a8b1109e606cc0028165037a1d5a0d9c225073206cc5c644f38faa00d411944958012008c3e08a0f063215320f5c18700121c9c11781bd8e8206560f581330046153c46486f90ffa210431e86fb198606f4052819500ed061e00080090e4e008c2a786f90dde210440a81870f820c6460583e58efe08be13c8756830f1c9c3d5846b162230e408984e30b1e1fbc2b384190efd044e24a80048013008c04480f1030e153c37c86ef0ffa21042fc8815059209a411a822f022614a42c783e5039e00242ee418781e2022401181850b8a145422c853317da129437686f90dde24ac3398813108208d409c8187102a13ca299c023117e02240c2851500021eac11a81250926199c3ce452f827e1fd2069c7c1004615243a08ca301a514563a080230a921f0465185fd0a99141e37c86ef108204d640a8a010269132e03589d10b79130e211806a87b3080c1ec437b88821f02147c15f0b8d0186030842c80af1f4c147876c80a7014c02b842e80c3018421542db857213943f28885102a08b45fa8b9101ad0aa627684c2840309440be82a8812b025416d837b115904f609e82008987050415c44bd8952286a24cc02312a6153a24bc6f90dde210440a8bb488a713ac272802308c215343778815179a0dd410c808312550846260889a83db05f423b846b08a607b44f58883042110e615689db0099004e31587da8023004c008823487fb0fe42d0430f856a01c2178c3e30fd10b962a085cc857f0ff42d042938986) (q (ReplayFast.packedGroup 6 0x1f440008c330f1a161c30c81fb0eda05b434f870511b505b6045853100021e342c38c3307b6291c1be85210a560b3c4bd879d12b21f0425f815d034a11f414c816d09c6177c5cb86d106120c1424341fb8fa200043c68c330b521862098c13108ba21fa0f8c0010f1a1f440f885270ac107c600087410fa21e340f8816f0fa507c604b8527145a1e740178409077105160a08757026209b43bf41318d3e1c1434d8131028a008c2b7821510fe1b8c27284eb04bd06c6000878d02de1f043528841011209c43bf89c30282014a0b7c7d10ba20a1c3ab816f01e628b4103879d03621d020b7c16f0fa1079e62a8a6d0f390776079834483a3008c24e84970a9907361968756837b1e8458987ae836b0a343ab41978aee16ec228847f064e0ca417185a106d2103208ac0f5022905ce41c886e82df20e42258b3e82cf0f7c0074101842a04020b1c16708ae24720a8c3a50fbd044658880a28163058c3ab405186d20562024c04910ca190c1e880b70aea032431286290cbe1fc41a78235022206d2003c0f3123e17dc35f80b1019a0324216843100a2001c19a83b714ed04f617f8678825f10fc3ea40b582a21d5a02fc7570a9204ac02a814f079609cc3bf805f003603f461a87270ade04bc3e085910e161ff4316863d043e093c58e8b8f15860f5455f807b070a0e5414b86050192290c0868249016a126c0b6813d0bc104be58e8387070604bc1ca405f8256152402f412f86da1604196412b84fe1e3208ac1570a19044e23b817d02ae155207fc3cb0455018663880610c0903b612e856481c305f426c40c78726044a03cc42107de132a03ac26d0ead01ce03c836680df0f8c07b885680cb15a41ed8137048501662c385da80a70a1c3ab4045874e157a009c5430952004c2a586ef110a04ac33940138a8612a466586f90bf2203c00983030602011421187ab073220fa022c7d50026150c25485cd053a1eac022878107f21b9c115404580121f4c016c2770ed9004e2a184a90a961be43fe8013158a01940fd801301ee150c254854b0df21ff43be824105ae0b4437b86bf0dde221431686ed10261104022802d0dba038406e842f060a28bc2418053111a139c31586d90b61014e09781cd02e61f64063863500e601d4108862a808b150c254854b0dee1afc37688130882011402c8052805b12a42a1854b048201940fd82030bd618dc00980f70df21ff43be806f05a21bbc442802d10c901be22084a90a86152c376881300ca080c0fd85ef0d6e004c07b86f90ffa1df412086f70d7e28bc242830501fe10bc2d5841c80cb12a44b9801280a70c1424140138a8612a42a586f90ffa004c0fd84410dda204c13c402d89ce223409781728027150c254854b04821bb440984410026120c183802c808b0194218402d8a86152c2ff86f88027090416b82d10952150c2a586ed10261bdc35f86ef110a1be431e862f0ffa004c09b8b0d03fe065c370848102de00b418581e7085e03b4029806f008a18fc56881d08027004c07e80ff8482150c254854b0df21ff416180598a8612a42a586f70d7e03fc19084410dda204c0ee863700b201bc2d585a5085a10bc1d883050dc628bc08a81bc80b3150c254854b0dee1afc37688130882105c02c842d085e0ecc1d883050dc6045451741dd8db6295c28840ff989e0d4c032c3af085d01660708059085d014e07680ff0c09004e2a184a90a961bbc40a824105a2004c16986f70d7e1be43fe81dd09ce150c254854b0df21ff437b86bf08821bb412082d305a21bbc40a801303ba1424442888d025e014c32783ed00ca03b40f8842c80cb313c40985090bde17ac35b8637083a10ac02cc3050379014e2a1854b0dee1afc31a86af052210743028053040603fc1a9805900c90a462a1854b0dee1afc376881301da06f4182842f03e3038440741dd8c5617a414886d90d56080c28883ed0d1a2192009c1c708b213b445181f103ba004a148c62b0bd21a3c36c86ab11ba14441f682c5189e2eba120c0fd048109e60f482c084bf0d941b187f483d307a454d4241888212a42a1854b0dde22142328469039e22920f3c441145e120c0f38a2b0a2201bc36c84170c5508b6120858f03de14a409f822c84ab008c283854e829b05340c34039875200e2038c39f084601c40a588ba83c30bac04f838c82f315b41e787e8807705e42b486850fd61be437784e509d6210440a822d13c600ec22e81e10d1108ae1b48399071505a61d2816884231344267420b958e1b5a0fac56b0ada1a220f5c4af159d03d60be845f01e9068e37c86ef108222140d14107987e221c08341e595de2ef20efc505069207261cc8b8c837b120c24381e702e5068e1168bf5140a085c10c80110ff106560788b78830f113c108415f87ee0caa03bc54b00ee1be20a4c46d0989051e1d38b3e82270abc19885bf0a6e15fc22881f30491043e1918512820f12dc08382cc8203050444940f988aa138429f40a981e602a207ac251055a221c4e240cf878a0f22036c3e704bd002600480cf0029002606980090fa61dfc00087ab01ea01b41fc822906d213d207ac0d300020e643d5406d801209f43e94015802a03d43bf4015802a07dc3ab80090fa6246c47f40158eae00243e98023002a01b42a640f58eae002413d87d2802b03d43ab80010f5600243e980d307f2) (ReplayFast.packedGroup 6 0x1f4422480250fa6150c001801b0e4e00b43c6800101e215343778885102a09cc3ab80d10026195c0a184650d22165419b8a26805b09ac00140278006006c3938037004e03c40164037806e1d5c00180190fa21db4004826d0f1900de01287d300361c9c3b6808900321f4400182550f5600dc29d8213116a24ac24d88f2806f1db400c87d100121e3401287d300361c9c6068037015e1f5201bc0250fa6006c39380190fa209543d580890a8600dc2a6892b0fd61be43778219042e13c42748841102a08d45e6852e806f00643e880090f1a00943e9801b0e4e0224606849b09461e7412880370e16210411a8125009f06a421c403785d2278c47683cb09c631ac0a840278006009c016c26b0f19009e00087ab004e0e54104402780021eac0ae80190fa2150c0c3879d0946203c14b800304420934496402580060094138878c804b000c00c87d1001200b2001c01b0e4e00643e880570576000c01380250eda094460682a10fa61f5455d82af187e065c28640258efe006c393800300321f4402b825705061f4c4d88705109e009c012854b0a82150c3ea82af0a190096012805704ae009c00c87d1013208240ae82cb072a061c0b7402780061dfc00d8727043e1db4079835b1669000e001811b00361c9c04480f48007015c00c87d104a200943bf801b0e4e01ec001879d006e02bc3ea85410ae603d43b6828304fe0e5411d87d30eae05dc341849b0a96286c37686f90dde0f5c1f4865f0e1a17e440a88ed17d2195c50381ab004e037c0ed826510ca031456e4027804a01ec00180570f3a00dc05780f50eda0e54128823b00321f4414187d30faa1dfc2a081770d06126c2a586ef102a23b4271827f0eae195c55782cf00361c9c2b98a1b07d20f5c5f4862b0d2a19fc22d86f70c1e043410e85ed004e0bf421c804f06ad03d600c813f0fa100de00c87d1004a1dfc00d87270a6e14f410f83b50eda2cd43f286ef13d224c40ac87c0800701ec012877f074a000c29e821f036e1db41c483cb07f204243e9400380f6015c01280190fa203d400183950eda00dc24d809902a214e44798004806f00643e889890efd000e02b801b006e000a07ac057015e1f543bf802500361c9c1e583f90fa6278c3858841166a1db401b839480ef15bc178402580321f4403b854300321f4400d87270efe1eac02b8157004a0264300876d011603d414187d3087a02ba07ac0190fa2006c393877f00ae18043b687d50ae60a0c00c87d10036041c393407780321f4400d87270efe1eac02b8157004a0264300876d0f82094428680f50f3a0b4c141801b0e4e2c643e940258f8200643e880570efe006c393821f076a1db401280770f3a1124269415780ae09443bf801b0e4e00643e8816d0a76087c11283b502ae1db40028077051e05ba0b6c7ab0efe015c128801b0e4e022c00c87d102da1f4c2b783e711b2307c2908b3514361db424d843902ba0b2c0d4816f89461e720b6c0570efe00643e8828302b61db2083c40b0fa502be12882af020d02661288247089203d428640578f1a015c3bf815500321f4400d872701ee018c3e980af01321f52057c0190fa200243b6821f049a15dc1b4853f02da027c057839482db00643e880090237046c3b6415582061e3202bc0190fa21e34004876d049a1e3408180190fa21e34004876d00361c9c3bf80f100ae0a340aa87d30ade087c2f3809f072a05dc0578123035607640d0849b188203c44b1880f0cd2148c18640af80121db410f811f089e147c14b8543015d051622a861e80af006c14a80190fa21e34004876d00ae087c1fc87d5159615dc45483690a7e135c0ef836904120db41ca40578f1a006c393877f053a258c336884f00ad02be224880e80af006456b401b80321f44061801b0faa1504057878d001200043b687ab04ea027402b8aeb0efe082432b8a0c827f056c3bf412d80020a043c6401b80321f44057878d0012006c3b640af815e09bc3bf40af80321f4414487d302020a043b68023042a02ba080c2850ead006e000801b0f5502be2a780af02b6072c096813f02f503b63b680090f19034e2148756811f034c3b6401980321e342a4859d025d006600c8549011e1db4140872702da03b44a687c081db023c3b6854900320a04393816d0bb603b43e98459011e1db42a4801905021c9c0b684c702021e7462a86a11002258432b813184fe1d5a080c5490032023c3b682810e4e05b4298896c81db023c141876c811f00642a481a502da03b43e0808f02021f4c0d881e6820303b43e0808f0a9200640d2816d012214c4080895915321e72080c1a501da1f0400c86a5108206fc2208145120d03b62a48019034a05b44a6408f8a9203b43bf8019034a05b429882930f3a024416982710fa60f9c1be86a1100209b43ab808f040103b600c8549034a05b429882930f3a024407687570ac21f041698101050e1f4a080c56f07ce0df4352869f10821c1409889c281db069410a80190a9205b429882930f3a04043e9883901d904062a48019034a05b4048816f097204043e041a5803202442988727034a161c149826f0efe1e7400c894d09be0a143e0875702031104169849f02010696208826f0efe27c400cc7ab0a6225ec00c40ed8ade008c29880ed0ac61f0432b849b08c605041698441041e04041b88b2282db)))) (q (q (ReplayFast.packedGroup 6 0x43d5865b0fe2247c3368705127e29445778bcf0f3a07f407487c118222efc1178865008e1c9a053c065007601cc07e807b001201543ea8033103e062c3f887c10e0a0ccc0a44073801201ec02a87d5006600040538073103d029e03d809981fa002402a87d5006617143bf86fd010b002402a87d5006603d43358a5107aa2bbc0fe8665008f03d433583d514a2184c07e800900aa1f5405380328077002402a80650faa156401d80cb0efd00ee00480550faa01942ac80010f560e9c2ad849b00f600cc0c28229103e196c32c85f7100202643ce81e3021e00ec3e08c9314be021423484eb09ca0d841c483cb07f61c9c07880c9019a02dc00680468133002402a87d500021eac04c81bb02d60fbc0af4099860600040e087aa80cb00243e8405b83921c9a00ac4210fa9001e00087ab0aee005400380550faa016c06c8c6880b7016c032877e80b7001c1f9836b00b62a4a03cc3a700f1016e10a807109c601543ea8033194e17c432d891f0fa2170c25d80e50f3a16d45c283a6800f0bd4003832b0132100c2d08727018a053c3ea805b00a903160ee8055009303643ea400780ca0bd40ef877f0e4e031402a87d5029e01543ea8033011203dc264891b103e08140fe865b0fe219b40738089000e0f8402441df85ea1c9c0ef805b0fa9077e06282f50e4e053c0eec02301121baa0ddc5590375020e04980830fe9010606480cd0082098a0edc5410f7907662a184a503fe19ca0e9c1ff1599074621287d48197160c187400b8e4e002c06541cf857603b20e4c3fb039106be044861c831717c43f887050cda30445c783a10585045e09b8445035e086c56a81170316074a0e6c28903e21c9a074c0e90925072e253879c838f141c20f40dd8eee085420f86390dda1be4377865f1082205406e4121844604820e2c3f50e4d070e04483a30d0906fe1fb88fc837715fc24685b8836301ec04481ad82ca08aa0d5c2b705bd017e02f8790835309a411a808d03dd069621187d483430fbc21085810995066e1378726832f022c0448764831b1504464418987560ff20c3c49d094a1cf20c1c44309ce119a09ac7e5026905ee0b982c90a522d1a0bbc0190eda1f4c35187aa82e708dc417409d813a1c9a0b7c1ad0fa905b61b4831c82cf0ba40b4814282030404393411584a204520b2c3fb0e4d031e0bf80c7140d058607b85c4820b0414393415d8be21dfa0acc5d307f9055e1fb81c881ff01ec07f402d84d2096c01641518ffe04e40948abf158607920a7cac707f9045608a80e0828b04a410b8c0e828702d40e6402d845a2fa40f7802d1795037610a87ef0ade22840b387fe814f037405386c1031a18a43f88234827f210440a8516825f04cc0ee40738ade085401186530fe2197c336870504c22afc5c788a10fde17ac2f783df079e1a3c22384cd0dc601cc132411f8fe20a92007c089042a19ac3f2800f0ffd035e2f280d681eb022441a405f80021eba01dc51303c60dea01cc0030e81009e0988039004e040a01cc027027e1e140da8ae90f22099c38d4027804e00e42a482bb025d00e610f85490b3a04fc0da814300be00ec08f80f506d20e7429f857f0072290c1c488f508e5050e1b48b63027e06d401d811f15d226341ce840f068e0e3208fc581108900ee127885f01ea04fc2e1805f00760e541ce816b049e047c52185b7168a0c4c180403b8a720e2c1c783a90aae08f4425803b18a210ea07ac0f5049e087c58e809f0a3e00140c08249109216cc42f4045849e011209fc24f027e15642ea413f82e615242c3812e825b0d241a68388825707143e94127838e062208dc1650ead04366488756820f05143ab40f5829e1d5a077c6070ead03a6480875681cb23fc3ab40df942e1d5a063c1bb0ead031627d8756817713e43ab40af838e070a054c5010ead026628187568103071c14a407189fe1d5a032c27b0ead00ee0b08756806f00643e887ab0fa600a401b87d5025e00ec3e8806500db212c2ec406584b225e43ce80030e8201ec1408727005e02a201dc7d10f82019401d813080cb290c53a856900060dcc3a0403b8f8215a41ed80030e82019432b879d0b1a0a2c4ab40378f561f4c01480190fa2055412c88cb178e172c2d383db04fe1d5c01b87c1018e0f4a01bc49b00061d0417b8b2319ad00a600c87d1010200643e88059025d009614187d2803300641e387d280331eac0128018804f04c43c6401980021e341ae80010f1a000c3a080290466009c30980ad015600bc3ce82810e4e03cc00c40298dde009e096806d0e4d00963d580010f1a000c3a084a50a86152c37686f90dde17e4316863d0fee00941ae8029050209ac393877f07ce177c0728c7906ee13a427881270a5603bc4098b0b03f205c40f480e8804b1d5c3d580010255006e01781eb0336073c2c74019896e108c1cf82ff165601c2001c003004e00ec00c87d1004a1f4c013800300361c9c15d800901e21db4110824d0a1a00dc13982970faa1d5c0f685690cae02ea01dc2010f1900de15a850c805b13c40f781f4804f00643e8854300361c9c01287d3004e1f04224802d0eda022401b809900761fac34281d1043213ac27286ef06ea0f5c6404099800600643e8802d0eda00243c6801b0e4e00943e98c0d00af060c3ea403782822dcc32b8c74805b009c3e084410032) (q (ReplayFast.packedGroup 6 0x10600081270082039c01c81850452035401b41278c321f42073c0410506000206ac00105761f44374855d0abe0ea423940418f821db401c80410942031615487d2808300e4000803b0f822ae449780c10eda1284220840101e60224329865b0cb217dc4008b0d149a138c27782710b421dfc1e582a70081030630a8000801b15342d681a2800300e401d87c1000212ac00680b783a61e32047c4e3111101260488138801b0004006803b0f1a06d40474001801a1e3400087ab0fa2001c3b6804910c101be04b83dd13220642006c0390fa600ec3e0878d001a02dc0ff84ed00dd02de003803b00c6009c3b6400d8f1a00ec07e80010f8202dc37881ff026e13b457f80c10a4a215c33583df0c8e22140fa81d701aa19ec00682dc816f001c575876c807702dc497803b017a063205bc7d300721f0406280b70076069405e809f017e04dc25584ed0de622243b68019033a123c0b740c5807202dc0d2803b017a04f409887c10eda0f340b040ab810a02ac06240b78fa2030c01d40458f8205044838659100220ac039832312ae28f201dc0390f1a05540b5803b016e01143e9892f07f20ff409383690732039c0bd80a2816f00ec3c6816b036a1f4a022cacb0fa500ee094878d0f82011401d80f1053d00ee094878d02aa01140b580f10f8212ac552877f0ade02dc0fe8205007615bc2a6813f101e1fb4377829b09ca20545e68864816f03c43e084ab007619ca022c78d02aa05ac05b80450fa102de05b87d0827f0fa42758148827304ec60441298f1a001c3b68001021e1eaa013c0270fa1030e12982bb0185042e20f86f9027e1bba071c09106de28a409c812913ce17ac4ce85e501c6042c4a441a189ae135418b419f967e0e4c09e419586462cfa0c6c1a5027903fe00a813c807715040b7803b124a03fc4f2418b810a031a0c3c0f3033d05ee1b4839b03c20b54002404386a2010a0b9c21f02d7001c3b64161804605743f3878680cb027c05e82cc8027004c0e7805480271f4c325806500aa004c01c86790aa61be43fe8a6b0efd004e01c801300ca015433c820d1549004e03287d3002609dc0b0407983fe01e20b0c64b053a01542a087750e661dec3c386f90bf20652009c7d30c9601943e9829d052e01540da824d043e143413b87750ef603c4009406580060192034c0f10efa00e2032c7d300aa150413b81b50c9600e4078877d0cd219b4386884f0f0e1dec0328413020601542a9818700d1027604e816082c70274115416182ca268a005c5490015057e180816e814f029c0264151894628720a7c099010a0caa0a4cc5310f504f604f80c6825b02440ad41218be6153a021c4ef07c2010c1688340823f0dac090410f813a06b207bc829080103a604d800481cf0da409686028187151c2ea406b80d60132040c0c30101036e061840e81b30ffc39340d787e21c9a04dc09b0e4d03362d185d68197168c21340c98b46146a063c5bd0fa903162dd87d4817f16fc3ea40bd896e1f5205bc5590fa902ae24687d4814f0ac43ea409f855e1f5204cc5810fa902162bf87d480c3036c030407f8a92073203cc18d00a901ce26d803880cb076c02a4047816a031a01dc4a5027900ce5888162801f027c17c400b8006328a004c0190ed9001e00087ab001201543ea800f0aee011c0a78ac7000e082c27b832b00761f42003c00900aa1f5400780010f5615dc023814f09c600cc00381ff02661f043e883a7116e126c643800a808f019407e800900aa1f54007800700661df433587e5008e09f40ae87c080cb002402a87d5001e0364007800900aa1f5400087ab008e101c019800703fe04cc07e88af00f622a436b858506560dac23888fa808f002402a87d50066003c003872701120582007c7d3008e0194007872701120f8c084808480cb011c07e87d3001201543ea803303fe2bfc2e2817302f619ac046807f042e13c4274881501ad003e1f287d3001e002402a87d500021eac03987c105e60194264807880e7011c07e87d3001201543ea818b0065019602387d300e622841ef87ef179e116457840478fa6003c00480550faa00043d58065074e156401d809906560d1c0234099801201543ea80650ab200043d5800f01320f2c1c083fb0e4e0224084877f056a088c1714099801201543ea80650ab200043d581ab009a0e9c261407991ea0dac2c08966808f0d0c287403b8b0201e2007c099001e011c10a803b001201543ea803300021eac04480f102120f2c1c883a7074a2a2c4d24099801e00ec00087ab0e4e0fec0d9400f808e01cc00789b10131003e03988a107be1fbc5e7856f001201543ea80330cd219ac32f87e5001e207a04cc04700e622841ef87ef179e085400480550faa00cc07e81730ade29445778ac3157e047c330800900aa1f540198abf15862bbc10a815110ca182432d84cd0c42247c13280bd015501ce00480550faa00cc57a870a808f01cc046804701321dfc04486fc813303f400480550faa00cc0ff8aff02e605ec335852909d2205434c8bca808f00243bf803b00aa000402387aa80e700243bf803b00aa00043d58099008f1f443ea8583074e15641c8838d03420fec1fb853d056a312c05f832a8077002402a87d500660614114807b00ca00ec03980a70efe011c11a81250532324a023c00900aa1f5407e80330b8a) (ReplayFast.packedGroup 6 0x5144c7823503f202340ba405580aa1f4a040c0890ccd0156004800701021e34011854f0dde20542488055008e008c2a786ef102a1be4420813f0072024c0e180890d8a2cd45e6823507d21a243bf81250992047c08a808681270594115807b103e049a040c009000e1e34004808102161f4a040c7d30012303408040798126026c4d9406b8f3a00e4097876c80d305ac3c6402d8046153c37788150df221040bc802c808f0cfc01c40418172021c24d8cb2801300243b68015823a16ba004c76d008200243e94013865604540ab400b849a0382004c7d10012004c00a810f0016020200ac15300720cfc05b4013843e04fc0378aeb0026005401a808506d2032a01ac1150656029404340098086087c034804700f2107c4e0803507960022023c18101660334021821f027e2bac0738047020e004c19583ef07820e640354069808602bc20f86f90ffa00d435e80690f1900d63c680350efd02be0218569027e107c3778815000a20dc08d407980721e3407e8078801b04e4006406d80660012025c33f07c604c4079855313ca1be428e856d0ad617e40a4812115562de42788a5c80831db410f8131027e0da403680b30302048c07c804104d6012c057400195820002088c111000105ee0df800080ff01fc000405180a200020b6c16d0001059e0b38000808f011c000407180e2000208dc11b000102d605a8000816302c40004169837a0002070c0e1000100ce01980008227044c000410d821a00020a6c14d0001058628c8000803f007c000415d82d200020a9c50b0001051e20d80008287173c000414188d6000209fcb11000104ee25a80008273115c000413789260002095cb03000104a60a18000823b11b4000400f801e000208ccaaf0001045e2378000807b00f4000411591ea0002077cb130001039e077800081cb220c00040d592f20002067ca4f0001032e3538000817702ec00040c989ee000205cc479000102ce0a9800081530bb400040a58152000204ac4fd0001024e1798000811f11d4000408788f60002041c2e9000101f6260800080db00041ca806c80df212c0004061817a026407f405d822a000202ac0011622146422b800c802b026400a83ef06d6033a009c0630f19002e0008b1104420f34424400980022c441cc82448003004c00580010086014c3e080130016000402181310eda00e409d8055001208e43e9401380ba0024000805500c6004a02ec05d00aa0004150800880bb1e3400580530002002402a8541001604c43b8856905e1015600080550086002c072806100aa017401c80010a821f04255854d0df2002437788150ffa2be442e86dd16e9018602a878c80bb0004009879080830ab4026817f03390026037800b0082040c3c681010082040c3c6800b00ea1f040008041020600243c6877f007201f41f380830eda008c04b815d01720184329865b0cb2139427586cb10262084400879d010e0c8c12985630936255c04a8441062a0d8c1b2805c810f00243e8408380160024013407d80160104081878d00e7014c3e94009801201be02087aa801300e43e084ab00820354004405d8fea18ac2fd404992fa1eaa020c0010092010c020800b15d6012407640418072012402080010a821f043c386f90ffa1bbc40a80010f8201743c6404180820126024803b0fa101862c387d08093012400581310ed901263e08039000212ac34286f91082012402ac00b0201012609d8b7c808701543c6403f96a606dc5c6402b877a008606583968023161c0ca400d862e06841bc81f30191002e005800d0022000402a878d00b21f42008c0110017002c010800105ca1f02010c00d0002004c52d87d28023003400080550f1a00e4010802b0022167a015c00100aa1e3400687d104b204ac619806e80430034000805515e61e32008c7c10002228c385862f09da04dc01f87050d8e18b437f870d0cbe0f8c0798117005601f408e80870bc20464302400d8eda004401080730f820504006800100221504009878d014a1f9437789e90fa6002c01c879d0ba601240478188801b1db403987c1028200440008541001600e42a6800d0dda1be437786f70dea010c15e870d1082221435f8687028a14a411a81830126020c2f0841507a20182039c01100420104022c6150fa5010600080130f1900ee2c38146802301043b6803b00721f0427681410002228c38588410c5e304c0d489ab01660aa411f8641042e00442568c05063e0cec0eb81d503f206e2020c00100aa1e343e8876d007200ec5dc858706de011201dc00100aa1e3401d87d11866094c037403b8fa20dbc00080550f1a1db4619825312da01ca000c001008204c401d40d181320744063403b8eda03440448001008200e4093803b01ce1f0409d83550469049e03a877e81cf1f4c02080530001035609d831a81a3010408080008083034402080218f82008401c40418082009400040d180820004068858b0fa200dc30c8b6481a3010400087d3018b2ae43e880c182560964037c90b0abd01063b6806f0f82010401c84ab018901be3e081410046010401d800b018200e40378787025e068a024c0490f5501063e880010c321db40688039008200ec09784b30f390346000803b00821db401c80c10fa218643e080c50fa62ee464584bb0f5501063e080e7008200e409b80d10fa5))) (q (q (ReplayFast.packedGroup 6 0x1401c84a50d0a1bbc37c8841000e1db400a8133046a04d40d887aa802b1db401c801301020402003c7d1000e00543e84011802233341924015802a01543b6401582021db460687d2802700043ce4011800a04cc11a898b0cb21fc407d80eb0bea1c140cc832502e217ba006c039170a1e72000c00118b2000414187d10002001e02980070c29002e5cc816c800f00142a180390eda129407b4001801600443e987d1000e000400580bd073e06940a580a701a229bc042832b06b205dc21a40078fa2000402480068003002c1d28369001a004c0f0800101061f440378040802715a40b6807b01de0f2c01c876d0b22042438588411986049a006c3a506d205ec0ae80bd034a052c19580a70315002e0058005000e00343eb80f3002600643a284a5002a29643d74013800e12643b8400d800e003400a87d1000a150c13582670025006610f824b00fa1f84027401581060da4077816d0736078400080a3077e036c1ca834d00de0462006c0070eda30343e8400780162bcc3e887d3000a001c01c84a5001a1db4099831b002a1eaa00bc7e50dde0642006c76d01a600343d540158106016a006c083074a05940b380e90721001e57987d10336001c006808d0ee100360038bb9000a001c2a1819b0ef21d7a003c7ab15e6001400680150fae1dc43a28543094a154437c8841000e245c0cd8780800f020c1818007025207140b440158fa2001c3b6801500320f2c0774015810604a40e280ee801b0534003c0e902d900160038155000a00341298142801b001c01b800500d2047447785870eda28e400d400b84a60352002c7d1002a0012004c039122e1dfa002c00702aa002c003801f00ba00240028017001a027c55c80ab027a104c0118061003a0caa011c047030e0f743d5400d808e001c0cb85410aa21be442085f904e200342008a7f0ec5005e029800a800b002c0a38005013e2ae4055801700c20caa00bc00b003e001455c813d013e02ac0048147000e065c00b83dd0eda008c32e4017800e04fc3b2832b0c72084c1e0400d81361cc2004c6150015001600281810255001609c813f000a02a4004400b801a005c003800b006600f43d7805f0e8a022c018821f013e092c124818100d900f600b80070052003400382670f5500ce2a0800b000e00f43d78745011600cc2e487a0806700cc0958181000900f60038048801b005c579800c805b00f4002400b82fa04ac00540098012023a00cc6550071005e00381550fa6005c3b689ff0035005e00c800700ae005c3b6802d00a21eaa02bc01909a6006c016876d00a31a8c08280070326085402b848a809b0f34537402d8eda00b40804019800e040c00c804d0f561e442d48760809b00642a0804d002e01443b887a10e8a02242e44051802e014400385a90ec61cc40cb866680a3005c00387650f2a020439c404d8032001c02687af0ee2025c03c84d30e8a15042a786f91082100403a404d809a16a400d404d800e1d941f38a0309c601da00cc00d009a1504003810500320144033806b0f5e1e8404880170b921d12035c06b038e034a035c5690a82001c4e0841f07961bb421b870d010e1ce2033c051020a150400387710ad2107c376870d010e019a028c541000e08043d5876d00a21e843a280910b910146003810300a10066026810509a6066c00c806b000e01c4046c09100f3056c3c040718d4610dc096873280d70414269819b000e1dc4033c73113ba10da00cc139000e1ebc3b287770e72085421b83cb003223ac09281a1027501460e380de809b01c4028401782fa050400b825100ce0132028c5410a9e1be4420806b00f201ac2a08007001a153c376870d0f5e01442b4808784a2044a035c00d00d6080400d8a090ee21e843a280910ccd01e6504877112721e02033c0e500cd01ae0388007001a134c03c8051141201aa028c5410f5e05e402840798336003203bc139027e230c0c780050152023a038ccb705421dc2035c1390a8204fc3b887450f02107c04882150ae61bb437c86ef0e1a21042fc87f7152208c407183170546275a028c7af0eca037439c401d803e025415f401b800e1eaa00cc0d701b20caa00ac0070031004e03b8776801b001c0aa4009827e0032003c007002a01a408e8226800f006c0048013000e1e34028801d0fa10146003878d1572007c1fe80ff019d007600d80090026007c114809f1572014c063841300a2025400e806b0c29007600d80091572027c05580130452020c09b832b11f6185400e80a080a3007c0b086150b42011c1e581868027021c004c7d10012001c3c6801b013e014403080bd0156004a028c0510012015601687d280a30024003878d0012006c04f805100c202f4055810d027e0454094805480a3006c02880a501761f4c00d8c0d00e2069c1af832b000a071403c407181320caa028c13f02362ccc028853f010a026408a8129000901461b5800501ce060405a81070655006e3e8801b00e20234003801f00a21e3404980c9012a04fc20f86f9108202bc2008614815f001c19581af023e026e0ad87328127007c0ac82a10c29023600d80878eda007c1b4811080e3007c03880e7044a060405a8107034e0d7a038c13f00e2015608d800480371f4400480550fa632b42b4802302c2153c37c86ef108218f440a8269008e1e7401c801b0266) (ReplayFast.packedGroup 4 0x12c42a986ef102a331c0b14007894a1ad2000c0110012001c10f824b0002027c05e8249000a069453780bf010a07cc22840018012001c02c87d1000a004c2518007049600240008029000610cc64a84e3001e00b2004c0070012003430c824b0506217c01b400d8012001c0068015018a1f5a00ac00d002a001c00082830f4203cc31d8038801b1f440038001002a012c01c4009800e003400480c1001230c40064009800a0034003801700020c041258008802f162c01b8006801b1f440088001002a0f8c006879c802b2bcc0034011804a001a006c1510009001e003801501860034008801f0fa5004600380150c32067a006c76d0022000400680f50c2500460028015000e1db400080390f3a072c0088105020204cc129803b033601943d581f7005e298c1634011800a000401c81cb008a1e743b6810103361dfc002856f026600bc3ff86530fe20a9c3828010802b001c00a85870911005600a80070eda1eac03f8a38802b001400380010602094c004cb4506d20e74423802100560f0c01f8116800f1f440028001000e0054180803900121e740028543094a154437c85f9005e005a004c0050eda005404f80070a8600e425285510df2210405e8101009a002200bc16f032e02b200ac039002a00142528073008a1db400b8400802b)) (q (ReplayFast.packedGroup 3 0x19c407e800a801300bc008800303fe0eea001c003004e0022001c00302060042003c00106d205ec195814f0195000e0028011001e000c078800c8007001400380030011003e003810f0011001e0078011002600e40038004802700240da800f0022018c3e9400f800a004407e800d15d600260b58010800700040af806f010605741d2816701620e545968034800300040218003001200440788005001b076401c400980060044078800d000a000402185450072129455e880e80070004002800d001e000c02180110206192c3e9803903b203f404e8008802300043c6400f95d6003600080ed0085002600080050086) (ReplayFast.packedGroup 1 0x440818005000600040af801102e6000c0ae83a5000d000e00881030072000c004879c8007000c008803915fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462515 : (runProg 6 (evenMask 217) (s2462515,get4 s2462515 0) p2462515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h64 h75 h91 h94 h107 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u12 := (R (R (R Z3956 u56 56) u76 76) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s2462515 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1194,Z2371,Z3380⟩,⟨(R u12 Z444 12),(R u94 Z1538 94),Z2613,Z3651⟩,⟨Z798,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2798,Z3874⟩,⟨(R u91 Z958 91),Z2148,(R u121 Z3143 121),Z4063⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),Z2411,Z3446⟩,⟨(R (R Z487 u73 73) u76 76),Z1563,Z2651,Z3712⟩,⟨(R u65 Z856 65),(R u37 Z1885 37),(R u57 Z2921 57),Z3973⟩,⟨Z1018,(R u107 Z2255 107),(R Z3205 u122 122),Z4112⟩⟩,⟨⟨Z264,(R u91 (R u75 Z1373 75) 91),(R u57 Z2490 57),Z3521⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2689,Z3763⟩,⟨Z882,Z1931,(R u57 Z3000 57),(R (R Z3995 u56 56) u120 120)⟩,⟨Z1067,(R u101 Z2313 101),(R Z3263 u123 123),(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z1469 u30 30),Z2554,Z3593⟩,⟨(R u7 Z725 7),(R Z1737 u33 33),(R u101 Z2746 101),Z3830⟩,⟨Z907,Z2064,(R (R Z3102 u122 122) u123 123),Z4019⟩,⟨(R u7 Z1139 7),Z2344,Z3319,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1209,Z2375,Z3386⟩,⟨(R u12 Z452 12),(R u94 Z1542 94),Z2619,Z3665⟩,⟨(R (R Z805 u76 76) u79 79),Z1830,Z2817,Z3878⟩,⟨Z973,(R Z2164 u122 122),Z3155,Z4073⟩⟩,⟨⟨(R u12 Z158 12),Z1288,Z2435,Z3454⟩,⟨(R (R u12 (R Z568 u11 11) 12) u44 44),(R u91 Z1580 91),Z2661,Z3743⟩,⟨Z866,(R u101 Z1901 101),(R u57 Z2925 57),Z3977⟩,⟨Z1022,Z2263,Z3230,Z4135⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u91 Z1389 91) u123 123),(R u57 Z2503 57),Z3531⟩,⟨(R Z675 u30 30),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2700,Z3780⟩,⟨Z891,(R u101 Z1937 101),Z3052,Z4001⟩,⟨Z1079,Z2325,Z3296,(R (R Z4158 u56 56) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),Z1499,(R Z2565 u58 58),Z3614⟩,⟨(R u12 Z764 12),Z1752,Z2762,Z3855⟩,⟨Z911,(R u121 (R u107 Z2093 107) 121),(R u57 Z3106 57),Z4028⟩,⟨(R u7 Z1149 7),Z2349,Z3324,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1232 u120 120),Z2380,Z3432⟩,⟨(R u12 Z456 12),(R u94 Z1546 94),(R Z2641 u123 123),Z3675⟩,⟨(R u1 Z817 1),(R Z1844 u44 44),(R (R Z2830 u39 39) u56 56),Z3882⟩,⟨Z986,(R Z2169 u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4077⟩⟩,⟨⟨(R Z164 u3 3),(R (R Z1312 u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3488⟩,⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z1588,Z2675,Z3753⟩,⟨Z873,(R u37 Z1907 37),(R (R u57 Z2929 57) u58 58),Z3981⟩,⟨Z1030,(R u37 Z2281 37),(R Z3234 u64 64),Z4139⟩⟩,⟨⟨(R u7 Z335 7),(R u91 Z1425 91),(R u121 Z2525 121),Z3550⟩,⟨(R u94 Z694 94),Z1724,(R u37 Z2714 37),Z3786⟩,⟨Z897,Z2022,(R (R (R Z3076 u28 28) u44 44) u58 58),Z4010⟩,⟨(R Z1097 u30 30),Z2333,Z3303,(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R u94 Z1530 94),Z2573,Z3618⟩,⟨(R u12 Z770 12),Z1757,Z2773,Z3860⟩,⟨Z924,Z2124,(R u57 Z3116 57),Z4032⟩,⟨(R u71 Z1171 71),Z2359,Z3331,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1245 57),Z2392,Z3437⟩,⟨Z483,Z1555,(R Z2646 u123 123),Z3701⟩,⟨(R u65 Z840 65),Z1866,(R (R Z2855 u103 103) u120 120),Z3964⟩,⟨(R Z994 u28 28),(R u107 Z2250 107),(R u94 Z3193 94),Z4108⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u94 Z1326 94),Z2484,Z3510⟩,⟨Z615,(R Z1603 u79 79),Z2682,Z3758⟩,⟨Z878,(R u37 Z1911 37),(R u121 Z2942 121),Z3990⟩,⟨(R Z1049 u5 5),Z2299,(R Z3258 u123 123),Z4150⟩⟩,⟨⟨(R u7 Z339 7),Z1433,Z2541,Z3568⟩,⟨(R u7 Z713 7),Z1729,(R u101 Z2734 101),Z3820⟩,⟨Z903,Z2048,Z3098,Z4014⟩,⟨(R u94 Z1104 94),Z2340,(R Z3314 u120 120),Z4166⟩⟩,⟨⟨(R u1 Z405 1),(R u94 Z1534 94),(R Z2591 u122 122),Z3633⟩,⟨(R u12 Z775 12),(R Z1761 u97 97),Z2786,Z3864⟩,⟨Z947,(R (R Z2141 u44 44) u58 58),(R u121 Z3136 121),Z4058⟩,⟨Z1183,Z2367,Z3339,Z1183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1196,Z2372,Z3382⟩,⟨Z446,(R u94 Z1539 94),Z2615,Z3658⟩,⟨Z799,Z1818,Z2799,Z3875⟩,⟨(R u91 Z961 91),Z2150,(R u121 Z3144 121),Z4067⟩⟩,⟨⟨Z141,(R u121 (R u91 Z1274 91) 121),(R u107 Z2414 107),Z3449⟩,⟨(R (R Z488 u73 73) u76 76),Z1568,Z2655,Z3713⟩,⟨Z859,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2922 57),Z3974⟩,⟨Z1019,(R u107 Z2257 107),Z3211,Z4113⟩⟩,⟨⟨Z267,(R u91 (R u75 Z1375 75) 91),(R u57 Z2493 57),Z3524⟩,⟨Z652,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2693,Z3775⟩,⟨Z883,(R u101 Z1932 101),(R u57 Z3001 57),Z3996⟩,⟨(R Z1073 u69 69),(R u101 Z2316 101),Z3291,Z4155⟩⟩,⟨⟨(R u7 Z344 7),(R Z1470 u30 30),Z2560,Z3608⟩,⟨Z758,Z1749,Z2753,Z3833⟩,⟨Z908,(R u57 Z2070 57),(R Z3103 u123 123),Z4022⟩,⟨(R u7 Z1145 7),Z2345,Z3321,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1213,Z2376,Z3388⟩,⟨(R u12 Z453 12),(R u94 Z1543 94),Z2623,Z3666⟩,⟨(R (R Z807 u76 76) u79 79),Z1831,Z2821,Z3879⟩,⟨Z977,(R Z2166 u122 122),Z3158,Z4074⟩⟩,⟨⟨(R u12 Z159 12),Z1296,(R (R Z2456 u44 44) u64 64),Z3456⟩,⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),Z1583,Z2662,Z3746⟩,⟨Z868,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2926 57),Z3978⟩,⟨Z1023,Z2266,Z3231,(R (R Z4136 u56 56) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R u91 Z1421 91),(R u121 Z2516 121),Z3534⟩,⟨(R Z676 u30 30),(R u94 Z1634 94),(R u37 Z2703 37),Z3782⟩,⟨Z892,(R u101 Z1938 101),(R (R (R Z3073 u44 44) u58 58) u64 64),Z4002⟩,⟨Z1083,Z2329,Z3297,Z4159⟩⟩,⟨⟨(R u71 Z369 71),(R u94 Z1527 94),(R Z2566 u58 58),Z3615⟩,⟨(R u12 Z765 12),Z1753,Z2770,Z3856⟩,⟨Z913,(R u121 Z2096 121),(R u57 Z3110 57),Z4029⟩,⟨Z1151,Z2351,Z3325,Z1151⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1235,Z2382,Z3433⟩,⟨Z457,(R u94 Z1547 94),(R Z2642 u123 123),Z3689⟩,⟨(R u1 Z819 1),Z1847,Z2843,Z3886⟩,⟨Z989,(R u107 (R u75 Z2203 75) 107),(R (R Z3183 u30 30) u58 58),Z4078⟩⟩,⟨⟨Z179,(R (R Z1313 u30 30) u58 58),Z2464,Z3495⟩,⟨Z602,(R u91 Z1590 91),Z2676,Z3754⟩,⟨Z875,(R u37 Z1908 37),(R u121 Z2939 121),Z3983⟩,⟨Z1032,(R u37 Z2284 37),Z3241,Z4147⟩⟩,⟨⟨(R u7 Z336 7),(R u91 Z1427 91),(R u121 Z2529 121),Z3563⟩,⟨(R u94 Z695 94),Z1726,(R u37 Z2716 37),Z3813⟩,⟨Z899,Z2029,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4011⟩,⟨(R Z1098 u30 30),Z2335,Z3306,(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z395 1),(R u94 Z1531 94),Z2579,Z3619⟩,⟨(R u12 Z771 12),Z1758,(R Z2776 u56 56),Z3861⟩,⟨(R (R Z938 u3 3) u27 27),Z2126,(R u57 Z3118 57),Z4050⟩,⟨(R u71 Z1174 71),Z2361,Z3333,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z1253 57),(R (R Z2404 u39 39) u43 43),Z3439⟩,⟨Z484,Z1556,Z2647,Z3707⟩,⟨(R u65 Z845 65),Z1868,(R (R Z2856 u103 103) u120 120),Z3965⟩,⟨(R Z995 u28 28),(R u107 Z2251 107),(R u94 Z3194 94),Z4109⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u94 Z1331 94),Z2485,Z3512⟩,⟨(R Z620 u5 5),Z1606,Z2683,Z3759⟩,⟨Z879,(R u37 Z1912 37),(R u121 Z2943 121),Z3992⟩,⟨Z1050,(R u101 Z2304 101),(R Z3259 u123 123),Z4151⟩⟩,⟨⟨(R u7 Z340 7),Z1435,Z2547,Z3569⟩,⟨(R u7 Z714 7),Z1732,(R u101 Z2738 101),Z3821⟩,⟨Z904,Z2052,(R (R Z3099 u122 122) u123 123),Z4015⟩,⟨Z1125,Z2341,(R Z3316 u120 120),Z4167⟩⟩,⟨⟨Z440,(R u94 Z1535 94),(R Z2592 u122 122),Z3635⟩,⟨(R u12 Z776 12),(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z2788,Z3866⟩,⟨(R u91 Z948 91),(R Z2142 u58 58),(R u121 Z3137 121),Z4059⟩,⟨Z1184,Z2368,Z3353,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1199,Z2373,Z3384⟩,⟨Z450,(R u94 Z1540 94),Z2616,Z3661⟩,⟨Z800,Z1819,(R Z2802 u120 120),Z3876⟩,⟨Z970,Z2156,(R u121 Z3149 121),Z4070⟩⟩,⟨⟨(R u12 Z155 12),(R u121 (R u91 Z1276 91) 121),(R u107 Z2420 107),Z3451⟩,⟨(R u12 Z557 12),Z1569,Z2656,Z3715⟩,⟨Z864,(R u101 Z1891 101),(R u57 Z2923 57),Z3975⟩,⟨Z1020,Z2260,Z3226,Z4133⟩⟩,⟨⟨(R Z269 u5 5),(R u91 (R u75 Z1381 75) 91),(R u57 Z2497 57),Z3525⟩,⟨Z656,(R (R Z1630 u30 30) u64 64),(R Z2696 u120 120),Z3776⟩,⟨Z884,(R u101 Z1934 101),(R u57 Z3010 57),Z3997⟩,⟨(R Z1075 u69 69),(R u101 Z2320 101),Z3293,Z4156⟩⟩,⟨⟨Z360,(R Z1472 u30 30),(R Z2562 u58 58),Z3610⟩,⟨(R u12 Z759 12),Z1750,Z2758,Z3835⟩,⟨Z909,(R u57 Z2074 57),(R Z3104 u122 122),Z4025⟩,⟨(R u7 Z1146 7),Z2346,Z3322,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1220,Z2377,Z3390⟩,⟨(R u12 Z454 12),(R u94 Z1544 94),Z2626,Z3668⟩,⟨Z811,Z1834,Z2824,Z3880⟩,⟨Z982,(R Z2167 u122 122),(R (R Z3179 u58 58) u64 64),(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨Z160,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2458 u44 44) u64 64),Z3458⟩,⟨(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44),(R u91 Z1584 91),Z2663,Z3750⟩,⟨Z869,Z1905,(R u57 Z2927 57),Z3979⟩,⟨Z1025,Z2276,(R Z3232 u64 64),Z4137⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R u91 Z1422 91),(R u121 Z2519 121),Z3536⟩,⟨(R Z678 u30 30),Z1657,(R u37 Z2710 37),Z3783⟩,⟨Z894,(R u101 Z1939 101),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4005⟩,⟨Z1088,Z2330,Z3300,Z4160⟩⟩,⟨⟨(R u71 Z370 71),(R u94 Z1528 94),(R Z2567 u58 58),Z3616⟩,⟨Z768,Z1754,Z2771,Z3858⟩,⟨Z917,(R u121 (R u107 Z2102 107) 121),(R u57 Z3111 57),(R (R Z4030 u56 56) u120 120)⟩,⟨(R u71 Z1165 71),Z2354,Z3327,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1242 57),Z2385,Z3434⟩,⟨Z458,(R u94 Z1550 94),(R Z2644 u123 123),Z3690⟩,⟨(R u1 Z825 1),Z1850,Z2847,Z3960⟩,⟨(R Z991 u28 28),(R u107 (R u75 Z2205 75) 107),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4105⟩⟩,⟨⟨Z183,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2482,Z3500⟩,⟨Z605,(R u91 Z1592 91),Z2677,Z3756⟩,⟨Z876,(R u37 Z1909 37),(R u121 Z2940 121),Z3984⟩,⟨(R Z1046 u5 5),(R u37 Z2285 37),Z3246,Z4148⟩⟩,⟨⟨(R u7 Z337 7),(R u91 Z1429 91),(R u121 Z2532 121),Z3564⟩,⟨Z700,Z1727,(R u101 Z2729 101),Z3816⟩,⟨Z901,(R (R Z2034 u39 39) u56 56),Z3096,Z4012⟩,⟨(R Z1101 u30 30),Z2336,Z3309,(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z396 1),(R u94 Z1532 94),(R Z2588 u122 122),Z3620⟩,⟨Z772,(R Z1759 u97 97),(R Z2777 u56 56),Z3862⟩,⟨(R (R Z943 u3 3) u27 27),(R (R Z2138 u44 44) u58 58),(R u57 Z3124 57),Z4053⟩,⟨(R u71 Z1175 71),Z2362,Z3335,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z1254 57),(R (R Z2408 u39 39) u43 43),Z3443⟩,⟨Z485,Z1557,Z2649,Z3708⟩,⟨(R u65 Z847 65),(R u37 Z1875 37),(R u57 Z2919 57),Z3968⟩,⟨(R Z996 u28 28),(R u107 Z2252 107),(R u94 Z3199 94),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨Z247,(R Z1338 u122 122),Z2486,Z3515⟩,⟨(R Z621 u5 5),Z1614,Z2687,Z3760⟩,⟨Z880,(R u37 Z1913 37),(R u121 Z2944 121),Z3993⟩,⟨Z1054,(R u101 Z2307 101),(R Z3260 u123 123),Z4152⟩⟩,⟨⟨(R u7 Z341 7),Z1438,Z2548,Z3570⟩,⟨(R u7 Z719 7),(R Z1734 u33 33),(R u101 Z2740 101),Z3823⟩,⟨Z905,Z2055,(R (R Z3100 u122 122) u123 123),Z4016⟩,⟨(R u7 Z1132 7),Z2342,Z3317,(R u7 Z1132 7)⟩⟩,⟨⟨(R u12 Z441 12),(R u94 Z1536 94),(R Z2593 u122 122),Z3641⟩,⟨(R u12 Z777 12),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z2796,Z3868⟩,⟨(R u91 Z952 91),(R (R Z2143 u44 44) u58 58),(R u121 Z3138 121),Z4060⟩,⟨Z1187,Z2369,Z3372,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z1205 u56 56),Z2374,Z3385⟩,⟨(R u12 Z451 12),(R u94 Z1541 94),Z2618,Z3663⟩,⟨Z804,Z1822,Z2806,Z3877⟩,⟨Z971,Z2161,(R u121 Z3150 121),Z4072⟩⟩,⟨⟨(R u12 Z156 12),(R u121 Z1279 121),(R (R Z2432 u79 79) u103 103),Z3452⟩,⟨(R (R u12 (R Z567 u11 11) 12) u28 28),(R Z1579 u27 27),Z2657,Z3733⟩,⟨Z865,(R u101 Z1892 101),(R u57 Z2924 57),(R (R Z3976 u56 56) u120 120)⟩,⟨Z1021,Z2261,Z3228,Z4134⟩⟩,⟨⟨(R Z270 u5 5),(R u91 (R u75 Z1384 75) 91),(R u57 Z2499 57),Z3528⟩,⟨(R Z673 u30 30),(R (R Z1631 u28 28) u64 64),(R Z2698 u120 120),Z3778⟩,⟨Z887,(R u101 Z1936 101),(R (R Z3024 u27 27) u43 43),Z3999⟩,⟨Z1076,(R u101 Z2322 101),Z3294,Z4157⟩⟩,⟨⟨(R u71 Z366 71),Z1473,(R Z2563 u58 58),Z3613⟩,⟨Z761,Z1751,Z2760,Z3854⟩,⟨Z910,(R (R Z2086 u33 33) u43 43),Z3105,Z4027⟩,⟨(R u7 Z1148 7),Z2348,Z3323,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1225,Z2379,Z3397⟩,⟨(R u12 Z455 12),(R u94 Z1545 94),Z2639,Z3670⟩,⟨(R u1 Z814 1),(R Z1840 u44 44),(R (R Z2829 u39 39) u56 56),Z3881⟩,⟨Z983,(R Z2168 u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4076⟩⟩,⟨⟨(R u12 Z161 12),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2460 u44 44) u64 64),Z3477⟩,⟨(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44),(R u91 Z1586 91),Z2667,Z3752⟩,⟨Z871,(R u37 Z1906 37),(R u57 Z2928 57),Z3980⟩,⟨Z1028,(R u37 Z2278 37),(R Z3233 u64 64),Z4138⟩⟩,⟨⟨Z334,(R u91 Z1424 91),(R u121 Z2523 121),Z3540⟩,⟨(R u94 Z690 94),Z1712,(R u37 Z2712 37),Z3784⟩,⟨Z895,Z2011,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4008⟩,⟨Z1089,Z2332,Z3302,Z4161⟩⟩,⟨⟨Z386,(R u94 Z1529 94),Z2570,Z3617⟩,⟨(R u12 Z769 12),Z1755,Z2772,Z3859⟩,⟨Z921,Z2117,(R u57 Z3112 57),Z4031⟩,⟨(R u71 Z1169 71),Z2356,Z3328,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1244 57),Z2386,Z3436⟩,⟨Z459,Z1553,(R Z2645 u123 123),Z3696⟩,⟨Z833,Z1865,Z2850,Z3961⟩,⟨(R Z992 u28 28),(R (R u107 Z2217 107) u123 123),(R u94 Z3188 94),Z4107⟩⟩,⟨⟨Z186,(R u94 Z1325 94),Z2483,Z3501⟩,⟨Z609,(R u91 Z1597 91),Z2681,Z3757⟩,⟨Z877,(R u37 Z1910 37),(R u121 Z2941 121),Z3987⟩,⟨(R Z1048 u5 5),(R u37 Z2291 37),Z3247,(R (R Z4149 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),Z1431,(R Z2537 u97 97),Z3566⟩,⟨(R u7 Z707 7),Z1728,(R u101 Z2732 101),Z3817⟩,⟨Z902,(R (R Z2035 u39 39) u56 56),Z3097,(R (R Z4013 u56 56) u120 120)⟩,⟨(R Z1102 u30 30),Z2339,(R Z3312 u120 120),Z4165⟩⟩,⟨⟨(R u1 Z404 1),(R u94 Z1533 94),(R Z2589 u122 122),Z3632⟩,⟨Z774,(R Z1760 u97 97),Z2784,Z3863⟩,⟨(R u91 Z945 91),(R (R Z2140 u44 44) u58 58),(R u121 Z3132 121),Z4056⟩,⟨Z1182,Z2366,Z3337,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 (R u91 Z1265 91) 121),(R u107 Z2409 107),Z3445⟩,⟨Z486,Z1562,Z2650,Z3710⟩,⟨(R u65 Z853 65),(R u37 Z1876 37),(R u57 Z2920 57),Z3971⟩,⟨Z1017,(R u107 Z2254 107),(R u94 Z3200 94),Z4111⟩⟩,⟨⟨Z261,(R u91 Z1368 91),Z2487,Z3519⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R (R Z1627 u28 28) u30 30),Z2688,Z3762⟩,⟨Z881,(R u37 Z1915 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3994⟩,⟨Z1056,(R u101 Z2310 101),(R Z3262 u123 123),Z4153⟩⟩,⟨⟨(R u7 Z342 7),Z1447,Z2553,Z3589⟩,⟨(R u7 Z720 7),(R Z1735 u33 33),(R u101 Z2742 101),Z3824⟩,⟨Z906,(R (R Z2058 u103 103) u120 120),(R (R Z3101 u122 122) u123 123),Z4018⟩,⟨(R u7 Z1137 7),Z2343,Z3318,(R u7 Z1137 7)⟩⟩,⟨⟨(R u12 Z443 12),(R u94 Z1537 94),Z2594,Z3644⟩,⟨Z778,(R u107 Z1799 107),Z2797,Z3873⟩,⟨(R u91 Z954 91),Z2145,(R u121 Z3142 121),(R (R Z4061 u56 56) u120 120)⟩,⟨Z1193,Z2370,Z3373,Z1193⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462515 ok2462515)
