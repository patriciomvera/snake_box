import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2475915 : Store4 := (node (node (node (node (node (lf 286739) (lf 3691405335) (lf 1876069) (lf 15033491552)) (node (lf 936845489248239752) (lf 141300197744829) (lf 110620845065368920025317422) (lf 15435874356)) (node (lf 103914386137229) (lf 15906611405) (lf 1720444884026638398) (lf 15302516836)) (node (lf 11812520072) (lf 14967087323) (lf 3490133) (lf 11812520072))) (node (node (lf 11074084997) (lf 532505) (lf 16040911047) (lf 13892780056)) (node (lf 117108525670547) (lf 97926681079912863791333380) (lf 141303419363505) (lf 131953610063926)) (node (lf 6375596055) (lf 101553901283135817486237712) (lf 3227907) (lf 125358687682646)) (node (lf 11068532859376786292748) (lf 121510733455517) (lf 3457387) (lf 11068532859376786292748))) (node (node (lf 9731907717) (lf 106115557073053) (lf 109412288176133265261609002) (lf 10469629980)) (node (lf 118209782161559) (lf 44535120453701) (lf 2089191) (lf 116561118134336)) (node (lf 11208532131) (lf 1531274456545771588) (lf 3178789) (lf 138554572243056)) (node (lf 12819243183) (lf 1826911) (lf 3416479) (lf 12819243183))) (node (node (lf 918828892453707908) (lf 106115691405471) (lf 132507057823949) (lf 13892943916)) (node (lf 10404368998033204142098) (lf 1794255) (lf 208915598884956) (lf 15435874371)) (node (lf 1026915284114751620) (lf 1540282755446259734) (lf 3195205) (lf 1026915284114751620)) (node (lf 11879686289) (lf 1585320401457250336) (lf 11543830572) (lf 11879686289)))) (node (node (node (lf 1335429) (lf 12819292327) (lf 130307497435301) (lf 16107233392)) (node (lf 10134659219) (lf 140750441922748) (lf 140203907735783) (lf 102266795671606)) (node (lf 846763051944411276) (lf 647239) (lf 141304359002337) (lf 16107823216)) (node (lf 32438613270563) (lf 1810525) (lf 3424599) (lf 32438613270563))) (node (node (lf 13221601413) (lf 105016045559979) (lf 843877) (lf 125354526933016)) (node (lf 117108525670533) (lf 125907571875973) (lf 1153054011731837136) (lf 109963645616186)) (node (lf 14966579355) (lf 123709085524113) (lf 3547567) (lf 139652339056726)) (node (lf 103915460010125) (lf 123709890928797) (lf 3342703) (lf 103915460010125))) (node (node (lf 10268844169) (lf 864795044787617948) (lf 1941613) (lf 123155772080156)) (node (lf 18143619768341) (lf 114912455598217) (lf 1892535) (lf 126456722931776)) (node (lf 1351717) (lf 121510599237829) (lf 3375413) (lf 1351717)) (node (lf 12819226791) (lf 123710025195735) (lf 3539325) (lf 12819226791))) (node (node (lf 1433745) (lf 140200686117047) (lf 132507057627309) (lf 12214255668)) (node (lf 102814874558611) (lf 1925339) (lf 141304224522429) (lf 17047249022)) (node (lf 15503515811) (lf 123709622509721) (lf 3342663) (lf 15503515811)) (node (lf 12953460881) (lf 141302345474265) (lf 12214919222) (lf 12953460881)))) (node (node (node (lf 1335443) (lf 3691421721) (lf 15369535652) (lf 94568200896536)) (node (lf 1220629) (lf 565315) (lf 8855513644349823500462) (lf 109963377180726)) (node (lf 990895282651824268) (lf 1695943) (lf 141304358772929) (lf 117661971955796)) (node (lf 102815948431523) (lf 68725987057749) (lf 3375457) (lf 102815948431523))) (node (node (lf 7231862348606289805445) (lf 855787295844155546) (lf 925797) (lf 139648178307096)) (node (lf 954848893111279748) (lf 8412634141899923931268) (lf 1153054011731607728) (lf 126456320278586)) (node (lf 999903581552459926) (lf 8855378520966094717072) (lf 3244303) (lf 138553498501216)) (node (lf 8707655931444491223180) (lf 139103053717709) (lf 3391859) (lf 8707655931444491223180))) (node (node (lf 7379382255801213173892) (lf 69823216705591) (lf 68726792233005) (lf 138548935098396)) (node (lf 84122707067016) (lf 972888033719779464) (lf 8389615675) (lf 13423370312)) (node (lf 10773348923200854310916) (lf 120960776315028) (lf 3522871) (lf 10773348923200854310916)) (node (lf 62125695688749) (lf 123710025162911) (lf 3441023) (lf 62125695688749))) (node (node (lf 927837191354318982) (lf 105015911309471) (lf 139104127393965) (lf 1597492)) (node (lf 120407194820755) (lf 7315628109) (lf 140754468700348) (lf 123158724870216)) (node (lf 8486322024707295297670) (lf 119311307448473) (lf 3293515) (lf 8486322024707295297670)) (node (lf 3691421747) (lf 1013431976714764496) (lf 1597575) (lf 3691421747)))) (node (node (node (lf 4630683653) (lf 450585) (lf 6913024071) (lf 105563317338136)) (node (lf 46732801187861) (lf 1614019) (lf 7584211025) (lf 117659958689846)) (node (lf 6375612447) (lf 62128917192781) (lf 141303419248833) (lf 131955623329876)) (node (lf 1053937981860438178) (lf 123709890978005) (lf 3514795) (lf 1053937981860438178))) (node (node (lf 1122439) (lf 106115557187741) (lf 7449976939) (lf 105563585773596)) (node (lf 100615582834835) (lf 127008023060679) (lf 1007667) (lf 13087801408)) (node (lf 53330676293661) (lf 5704933395) (lf 3326231) (lf 139653278580836)) (node (lf 7449468971) (lf 9298167940976811344028) (lf 3187075) (lf 7449468971))) (node (node (lf 95118293082253) (lf 69823216672799) (lf 132507057873069) (lf 102266124582956)) (node (lf 118757524668552) (lf 1695949) (lf 8255135803) (lf 14228676692)) (node (lf 11611185285) (lf 1761367) (lf 3277119) (lf 11611185285)) (node (lf 12953460911) (lf 9371950412022486253726) (lf 10200743943) (lf 12953460911))) (node (node (lf 14026940557) (lf 9371806279240076607646) (lf 1957999) (lf 14227767348)) (node (lf 1286173) (lf 14027432077) (lf 69827243663423) (lf 138551887888456)) (node (lf 11879620745) (lf 977398781112287384) (lf 3227987) (lf 11879620745)) (node (lf 3557187605) (lf 1153045214430691536) (lf 1695879) (lf 3557187605))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228309015) (lf 6778806341) (lf 15301927012)) (node (lf 1204243) (lf 141300197744817) (lf 132507192090855) (lf 16107044916)) (node (lf 121506572181645) (lf 14832738445) (lf 140203773386943) (lf 15435874383)) (node (lf 11812503688) (lf 14832853147) (lf 3539285) (lf 11812503688))) (node (node (lf 13221568645) (lf 1531963) (lf 131407143297191) (lf 116558433779736)) (node (lf 86321931657349) (lf 125907840344261) (lf 141303419347153) (lf 138550679928886)) (node (lf 6375858207) (lf 132505178579145) (lf 3350935) (lf 126458199326806)) (node (lf 103915728511147) (lf 139103053766813) (lf 3309933) (lf 103915728511147))) (node (node (lf 10268778629) (lf 139101174472877) (lf 16040960235) (lf 13892812828)) (node (lf 100615985488019) (lf 5436416071) (lf 2089175) (lf 117660629778496)) (node (lf 11476967587) (lf 1531274456545771540) (lf 3326247) (lf 139654083887216)) (node (lf 16040468655) (lf 69825498701915) (lf 3441021) (lf 16040468655))) (node (node (lf 9961593105864873607174) (lf 140200686117051) (lf 132507057823917) (lf 126455380754476)) (node (lf 87421711769747) (lf 1925327) (lf 1711436586065690716) (lf 15436636262)) (node (lf 1368103) (lf 122609976533143) (lf 3162439) (lf 1368103)) (node (lf 16174686381) (lf 123710025212121) (lf 425991) (lf 16174686381)))) (node (node (node (lf 1597573) (lf 12282290327) (lf 15839568068) (lf 16912539772)) (node (lf 10403094675) (lf 1153027620231151792) (lf 132507192058031) (lf 105565330604086)) (node (lf 990878240020267148) (lf 778319) (lf 141304359002305) (lf 16912449615)) (node (lf 58827831877675) (lf 53332555817045) (lf 3490135) (lf 58827831877675))) (node (node (lf 11074183301) (lf 105015911211163) (lf 6913040457) (lf 126454038577176)) (node (lf 954848893111279762) (lf 125908377247941) (lf 1153054011731837104) (lf 13893058618)) (node (lf 12819095703) (lf 132505178546321) (lf 3383707) (lf 125359358771296)) (node (lf 130304812884109) (lf 139103322218701) (lf 3408241) (lf 130304812884109))) (node (node (lf 110511187435657) (lf 1135011022429847708) (lf 68726792478765) (lf 125354795368476)) (node (lf 84122774184073) (lf 972891882211819716) (lf 1761463) (lf 131954281152576)) (node (lf 29140078338083) (lf 121510599237781) (lf 3424565) (lf 29140078338083)) (node (lf 16040452263) (lf 140202833862875) (lf 3359103) (lf 16040452263))) (node (node (lf 1302663) (lf 140200686117039) (lf 139104127590605) (lf 12482723892)) (node (lf 120407060603027) (lf 1053962173398220994) (lf 139104127525053) (lf 13422420040)) (node (lf 12282355879) (lf 119311441666201) (lf 3162443) (lf 12282355879)) (node (lf 16174817457) (lf 141302345474257) (lf 12483354682) (lf 16174817457)))) (node (node (node (lf 1597587) (lf 450613) (lf 129757741613220) (lf 10200973336)) (node (lf 46732801122323) (lf 581699) (lf 9372026984762365821102) (lf 12214460470)) (node (lf 2214846491) (lf 1827023) (lf 141304224686305) (lf 123159530176596)) (node (lf 129204227498147) (lf 53332555767837) (lf 3408225) (lf 129204227498147))) (node (node (lf 188423) (lf 103366643761306) (lf 827465) (lf 10469408796)) (node (lf 1237015) (lf 8412670172895966150788) (lf 1153054011597390000) (lf 131953878499386)) (node (lf 53328528793629) (lf 8855446076609906966672) (lf 3260687) (lf 139653010145376)) (node (lf 8707709976289488486540) (lf 121510330736797) (lf 3506547) (lf 8707709976289488486540))) (node (node (lf 1155085) (lf 69823216705583) (lf 110016382146554406048989228) (lf 139648446742556)) (node (lf 118757524684948) (lf 972891882211819656) (lf 8523833451) (lf 1695811)) (node (lf 11611185315) (lf 118761551593620) (lf 3359035) (lf 11611185315)) (node (lf 62125695672337) (lf 140202833862815) (lf 3473791) (lf 62125695672337))) (node (node (lf 1187857) (lf 140200551833775) (lf 9298240007368016167116) (lf 13422362676)) (node (lf 120409073901723) (lf 14027432133) (lf 139104060407996) (lf 125357748158536)) (node (lf 11879637157) (lf 123709622395033) (lf 3342667) (lf 11879637157)) (node (lf 3959857203) (lf 1153045214564942040) (lf 13422878792) (lf 3959857203)))) (node (node (node (lf 4630814725) (lf 4362510361) (lf 7449927751) (lf 13087473688)) (node (lf 46732801122309) (lf 1630403) (lf 13577312605488510795824) (lf 123157516910646)) (node (lf 2080595991) (lf 53331750395921) (lf 1157564759124345056) (lf 138552693194836)) (node (lf 1053944579064430763) (lf 139103322218715) (lf 3195235) (lf 1053944579064430763))) (node (node (lf 1237127) (lf 139101174472891) (lf 7315742763) (lf 10469531676)) (node (lf 118207768879251) (lf 7896134315035445444742) (lf 811091) (lf 109964048269376)) (node (lf 87045020344130017658339344) (lf 102157552558725185994768402) (lf 3195163) (lf 131956831289446)) (node (lf 7449600047) (lf 9298167940976811278492) (lf 3219847) (lf 7449600047))) (node (node (lf 95118293049477) (lf 96111964126363120197550110) (lf 139104127639781) (lf 105564659515436)) (node (lf 1269787) (lf 1679555) (lf 2072701) (lf 14362894422)) (node (lf 15369347237) (lf 1540282755446358086) (lf 3350935) (lf 15369347237)) (node (lf 16174686383) (lf 1843297) (lf 10201653272) (lf 16174686383))) (node (node (lf 11879456905) (lf 1581121) (lf 69826572574827) (lf 14362001460)) (node (lf 121506572230805) (lf 14832738501) (lf 1720444884832075870) (lf 139651399532616)) (node (lf 96768164659336) (lf 1794139) (lf 3375445) (lf 96768164659336)) (node (lf 1387137825643986964) (lf 6913040483) (lf 14227767303) (lf 1387137825643986964))))) (node (node (node (node (lf 1106053) (lf 11437260579116744491030) (lf 6778560549) (lf 15435874311)) (node (lf 1543675923) (lf 141300197728433) (lf 140203907735787) (lf 16912449588)) (node (lf 121508719730837) (lf 15906480269) (lf 1153061708313116862) (lf 15436734566)) (node (lf 1400875) (lf 14967070875) (lf 3359063) (lf 1400875))) (node (node (lf 10000375941) (lf 11585104751532957909034) (lf 130857387475110) (lf 117657945423896)) (node (lf 117108525703317) (lf 125908377215173) (lf 141303419347121) (lf 139650191573046)) (node (lf 10671579287) (lf 132506252353741) (lf 3449251) (lf 131955757547606)) (node (lf 97318390292621) (lf 123709890928845) (lf 3211631) (lf 97318390292621))) (node (node (lf 110511187370117) (lf 139101174472861) (lf 16040943787) (lf 116558702215196)) (node (lf 7896026205551422750854) (lf 114912455614601) (lf 2089143) (lf 123158187999296)) (node (lf 11476983971) (lf 1531270608053633044) (lf 3195179) (lf 139654889193596)) (node (lf 11745452199) (lf 69825498701911) (lf 3473789) (lf 11745452199))) (node (node (lf 1187975) (lf 106115691372719) (lf 139104396091597) (lf 131952938975276)) (node (lf 102815008792731) (lf 1794243) (lf 208915598770268) (lf 16107724912)) (node (lf 10847144907794593103878) (lf 119311441764505) (lf 3211591) (lf 10847144907794593103878)) (node (lf 106114751766673) (lf 123710025212113) (lf 1105972) (lf 106114751766673)))) (node (node (node (lf 1204359) (lf 104465886920854) (lf 15839568036) (lf 17046757502)) (node (lf 10403111059) (lf 140750441922736) (lf 140203907735727) (lf 12214362166)) (node (lf 990895282651873428) (lf 909391) (lf 141304358904033) (lf 16913129596)) (node (lf 10994736874783114616866) (lf 68725987057755) (lf 3359067) (lf 10994736874783114616866))) (node (node (lf 13221666949) (lf 104466222637226) (lf 925799) (lf 131951596797976)) (node (lf 954846693886673028) (lf 125908377182341) (lf 1085498367919390896) (lf 116560715481146)) (node (lf 14966579351) (lf 132506252353681) (lf 3162383) (lf 126458870415456)) (node (lf 6936768500368374268044) (lf 123709890863261) (lf 3482023) (lf 6936768500368374268044))) (node (node (lf 13490069641) (lf 1564735) (lf 68727060930605) (lf 126454307012636)) (node (lf 119307280507017) (lf 7969930299079227113608) (lf 139653413519542) (lf 138551351017536)) (node (lf 29140078338053) (lf 121510330671253) (lf 3506485) (lf 29140078338053)) (node (lf 16040583343) (lf 123710025195679) (lf 3383707) (lf 16040583343))) (node (node (lf 1433735) (lf 140200686117023) (lf 139104127590573) (lf 12885426228)) (node (lf 120409073885339) (lf 1679437) (lf 140754468831452) (lf 13893173320)) (node (lf 15503581351) (lf 123709622493385) (lf 3195211) (lf 15503581351)) (node (lf 16174686353) (lf 141302345441489) (lf 12885426183) (lf 16174686353)))) (node (node (node (lf 1597603) (lf 4362526745) (lf 1892455) (lf 100065759117336)) (node (lf 29139004497941) (lf 680003) (lf 9372022478413690945710) (lf 13893025846)) (node (lf 2214846487) (lf 1958095) (lf 141304224686273) (lf 125358553464916)) (node (lf 129205167038635) (lf 68725987057693) (lf 3440993) (lf 129205167038635))) (node (node (lf 319495) (lf 104466155389082) (lf 925769) (lf 100066027552796)) (node (lf 84022336846697872777953286) (lf 1630279) (lf 1007715) (lf 139650460008506)) (node (lf 53328528777241) (lf 5839167571) (lf 3326223) (lf 126459138850916)) (node (lf 8707709976289488437388) (lf 139103053652125) (lf 3252619) (lf 8707709976289488437388))) (node (node (lf 86321394720901) (lf 69823216705567) (lf 132507057873125) (lf 11543150636)) (node (lf 972861642219094152) (lf 972891882211803272) (lf 8523833435) (lf 1597519)) (node (lf 15369281699) (lf 120960574849172) (lf 3391803) (lf 15369281699)) (node (lf 11879702701) (lf 9371954918371161194702) (lf 3506559) (lf 11879702701))) (node (node (lf 5436088337) (lf 140200551833759) (lf 9298240007368015970476) (lf 647220)) (node (lf 120409073868947) (lf 14832771277) (lf 1153060608667254972) (lf 126457259802696)) (node (lf 11208532105) (lf 1008925627905638600) (lf 3178833) (lf 11208532105)) (node (lf 3959873587) (lf 1153045214564942032) (lf 1695751) (lf 3959873587)))) (node (node (node (lf 9463472261) (lf 532533) (lf 61029808365639) (lf 109961363914776)) (node (lf 86321931657363) (lf 1613893) (lf 132507192107217) (lf 125356540198966)) (node (lf 6375596059) (lf 53331750363153) (lf 1157564759124345024) (lf 139652204838996)) (node (lf 1053944579064422562) (lf 123709890977949) (lf 3424613) (lf 1053944579064422562))) (node (node (lf 1368199) (lf 103916399599773) (lf 7449960547) (lf 13087506460)) (node (lf 100615985504407) (lf 8486466157489704943750) (lf 679987) (lf 12885549120)) (node (lf 2885984291) (lf 1744981) (lf 3326235) (lf 138553901154406)) (node (lf 11879702699) (lf 9298154428528259072156) (lf 3375485) (lf 11879702699))) (node (node (lf 918820095555379332) (lf 106115691405495) (lf 130307900350637) (lf 13087637548)) (node (lf 32437673631771) (lf 1794253) (lf 1711436586065690716) (lf 15033983072)) (node (lf 15369281669) (lf 1540282755446358038) (lf 3547567) (lf 15369281669)) (node (lf 132504104607919) (lf 1585320401457348688) (lf 10470088732) (lf 132504104607919))) (node (node (lf 14026940553) (lf 4362592289) (lf 69826572574823) (lf 15033172020)) (node (lf 121506572230797) (lf 15906480325) (lf 1720444884832075838) (lf 15034081376)) (node (lf 11812520100) (lf 6376087579) (lf 3391829) (lf 11812520100)) (node (lf 1499191) (lf 7181475939) (lf 14228185172) (lf 1499191))))) (node (node (node (node (lf 1204357) (lf 105015642742935) (lf 13134568224772871192612) (lf 15436144742)) (node (lf 1812127763) (lf 106115624304816) (lf 132507192090799) (lf 17046683700)) (node (lf 121508719730829) (lf 663631) (lf 141304359002353) (lf 16107044943)) (node (lf 32438747504683) (lf 122060556427418) (lf 3408215) (lf 32438747504683))) (node (node (lf 11074117765) (lf 11585104751532957909018) (lf 7584145509) (lf 123155503644696)) (node (lf 117108257235077) (lf 117111478853765) (lf 132507057660081) (lf 105565599039546)) (node (lf 12819095707) (lf 132506252353737) (lf 3514795) (lf 138552827412566)) (node (lf 103915728511117) (lf 139103322218709) (lf 3285391) (lf 103915728511117))) (node (node (lf 13490004101) (lf 139100905906333) (lf 130857723322538) (lf 117658213859356)) (node (lf 1253401) (lf 119311039013061) (lf 1892567) (lf 125357211287616)) (node (lf 93469629776035) (lf 1531274456545656852) (lf 3522861) (lf 93469629776035)) (node (lf 12819226795) (lf 69825498701855) (lf 3506557) (lf 12819226795))) (node (node (lf 1302673) (lf 106115691372703) (lf 139104396091565) (lf 139649520484396)) (node (lf 120407194837147) (lf 1925315) (lf 141304224653501) (lf 16913031292)) (node (lf 12282290339) (lf 123709622509769) (lf 3227975) (lf 12282290339)) (node (lf 132504104607917) (lf 123709890961617) (lf 12214255623) (lf 132504104607917)))) (node (node (node (lf 1335431) (lf 4362526773) (lf 129757741613220) (lf 85772107743256)) (node (lf 84672462880915) (lf 140750441906352) (lf 140203773485287) (lf 13087719478)) (node (lf 990895282651873420) (lf 1712335) (lf 141304358904001) (lf 17046683727)) (node (lf 102816082665643) (lf 53332555767885) (lf 3318163) (lf 102816082665643))) (node (node (lf 13221798021) (lf 104466222637210) (lf 843849) (lf 138548666662936)) (node (lf 954848892909928580) (lf 7822338331541218279556) (lf 9445818464107209818288) (lf 117660227125306)) (node (lf 14966841503) (lf 8265082710607389065360) (lf 3211535) (lf 131956428636256)) (node (lf 8707709976289488486564) (lf 139103322218653) (lf 3359091) (lf 8707709976289488486564))) (node (node (lf 13490135177) (lf 69823350956087) (lf 68726792429613) (lf 131951865233436)) (node (lf 119307280490633) (lf 936859236700815496) (lf 8523849851) (lf 139650862661696)) (node (lf 55528894341157) (lf 120960776315076) (lf 3522869) (lf 55528894341157)) (node (lf 1450033) (lf 140202833862871) (lf 3408255) (lf 1450033))) (node (node (lf 1433759) (lf 105015911309487) (lf 130307497500845) (lf 548916)) (node (lf 102815008776339) (lf 5436448837) (lf 140754468831420) (lf 117661166649416)) (node (lf 15503646887) (lf 123709622493337) (lf 3244363) (lf 15503646887)) (node (lf 132504104607889) (lf 9445746397716005191888) (lf 12886007872) (lf 132504104607889)))) (node (node (node (lf 873787397950718084) (lf 532535) (lf 7449927779) (lf 102264782405656)) (node (lf 46731190542357) (lf 811075) (lf 1974385) (lf 116560447045686)) (node (lf 4228128799) (lf 1712209) (lf 141304224555201) (lf 126458065109076)) (node (lf 837765199746654370) (lf 68725718556701) (lf 3490145) (lf 837765199746654370))) (node (node (lf 581639) (lf 106115557187757) (lf 1925227) (lf 102265050841116)) (node (lf 87421443301523) (lf 98531217785703672605851654) (lf 1007699) (lf 12885450816)) (node (lf 53328528777233) (lf 6107603027) (lf 3227927) (lf 131956697071716)) (node (lf 1433647) (lf 9298167940976811344076) (lf 3449251) (lf 1433647))) (node (node (lf 95117487743109) (lf 69823216672815) (lf 139104396091627) (lf 100067101294636)) (node (lf 118757524684936) (lf 12175328519692063703106) (lf 8523833403) (lf 1695939)) (node (lf 125905692565667) (lf 990910679573102740) (lf 3522875) (lf 125905692565667)) (node (lf 106114751783085) (lf 8265145767599913156766) (lf 3539327) (lf 106114751783085))) (node (node (lf 9731940489) (lf 9371810785588751483038) (lf 9298226494919463764140) (lf 1695796)) (node (lf 981886983952621714) (lf 15906513101) (lf 2089087) (lf 131954818023496)) (node (lf 11879637129) (lf 1008925627905638552) (lf 3211601) (lf 11879637129)) (node (lf 3959840803) (lf 1153045214564909264) (lf 1105999) (lf 3959840803)))) (node (node (node (lf 10000343173) (lf 434201) (lf 13208364209366475784230) (lf 10201194520)) (node (lf 117108257235091) (lf 55531042054213) (lf 132507192107185) (lf 126456051843126)) (node (lf 4228112407) (lf 62128917192721) (lf 3162371) (lf 123159664394326)) (node (lf 1417261) (lf 139103053766869) (lf 3457383) (lf 1417261))) (node (node (lf 1630343) (lf 139100906021021) (lf 7449960491) (lf 109961632350236)) (node (lf 118208171548823) (lf 1646665) (lf 1666398938913718322) (lf 13893107776)) (node (lf 2886000675) (lf 46734814781461) (lf 3326241) (lf 139653412798566)) (node (lf 11879702695) (lf 9298167940976408625308) (lf 3391869) (lf 11879702695))) (node (node (lf 918828891648401540) (lf 106115691405487) (lf 139104396091621) (lf 11543371820)) (node (lf 50031738724379) (lf 1925325) (lf 208915598884972) (lf 15302418532)) (node (lf 125905692565637) (lf 1540278906820018198) (lf 3178821) (lf 125905692565637)) (node (lf 12953460909) (lf 1585320401457348640) (lf 11543085063) (lf 12953460909))) (node (node (lf 14027202705) (lf 106115691421873) (lf 69826572574767) (lf 15301640244)) (node (lf 121508719730843) (lf 13758931085) (lf 1720444884831944766) (lf 15301640271)) (node (lf 11141415048) (lf 104576584825608357357961242) (lf 3424597) (lf 11141415048)) (node (lf 4228309043) (lf 106993846205060452603936802) (lf 14362402902) (lf 4228309043))))))
set_option maxRecDepth 524288 in
private def p2475915 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15f610f8559024613243d94559842610b4299c61508eb132431541238712113427285c30b6e15fc19e8373024611d419a83430122126e02780d888eb0e2422684e506e6074c2e4855d0a9e067c26d804f01b2035c044849b0ebe02bc016802b05aa0bd423a843108261c8224dc04f06e6035c06c808901221b6c08280fb0146005c109869902ce205435787e9029205fa0e9c03b00721e320e8c04f0f1a0304109868e82470e2422684e50b7e17042d585bd0b9a172c05f8213009e1e34060837301b2113426d86a50bce1a4c267884b09f613f409181d109361d3c18b857c83a309340cf81cf03a607441438063020a14cc12585a70446156412d484b88fa131c34f47b584ce0994038479f847218d2248c29905360b2a05fc4c5017d09d60f4879e84e709cc13a8070891f030406b40bf8f6a02fc28887b2817f21ac3da821f067a123c3db87b307ca0f9c0cf84db017e067c26d87b310e2124403380491095124617a830f10ce0cc43e981d9009e0a2406c8105092102fe1f380bf03d20124409828f01b2098c082824a817f0bd4187886706620764027878d007602fc038448f843e1edc43587b5033e1ecc43781e903b221cc1b983e310ea21b419e84db0fa612441d6839d091e084c3a7448f8a0a123c17586e5086a1b42248c5050ebe13042484875842617a2439c3f706260f4c0388871807600e406b486f89b60a3414782630496041c434886710db084c34a486b8f6a087c0cf84db0a1a1ecc0f587b7051a0a3c131854b049521a6024808090cf0a34147826304d609b41258071020a219a3afc2df0ebd218e21786c890bf115420647b5843e217c43187b4903f05540ae881e90c7136c19e83b910c6152e28781eb051e04142a58867807600e4068454b8a1e07ac432828d04d209ac260854a90cb0c5418784b090c7143c0f582130c2a09a41464861866a189421684c70c55217e10984c509821d3a16dc2db05ca0eda1dfc30108ea0ba41db43b9877e0b741dc485d8426131434d485b8bd601c242cc4cb0d85215e0ae840c90ab054c0c881ac90a707b4428c04d030115de10f8183009e18622b5c5610abe16ec2dc85770ad60c8416b8075071a0f7a427c4cf09fd213602c81109097035c06c8089018921260b78847809e0602422c46509d90176181805c90871344420c39509c115ce2b982d6905f20bc41b483f809e036441ec7d11077028c04e80169073013c168483787220d0a41ac4b7068520ce19a8831868620be2c085990b8e1382271c4e30fee0d0a416c1e503ae01c2415c52f00c520a610f8630904f0934146456f8ade0b5a412c09910490a7e14f8344904b0e4c14f83469047056c206482183d612ca40fc0b9002d207610e86ce903707140a2819c90330aa420848178b9a161240ac25d045d204e0f4828c902314cc2d3855882af057c0ab8016901f05741568410901b115c254480b8a320fe2404c1550819076e0ed8070900f11542054805808a0a9c168480383de07740384801865a0fda3ffc4cf09bd149e0f981fb0a4e137a3fec33506b91fee26b82248ff3072c0e181808fef170c3f1c5b70afd1f7e0ef87e284df00ec05c80bd002e01c40b3815303aa05ea0c7c7df031e09ba3fac51905191fce0ec82870fe307240c047df8fbe01c23f7c50b09dd1fb62b682d684df09bc11647eb813e03423f4c1f303f51f9e10986988fcb1b1c22f86ca8fc7054c0bd47e1898a1a1a3efc0e504e208ba3d5c25f0f551f761e284fe8fb7087431947d9899619ea3ebc16b04de08323eac32706e60fe23e9c26b04da01c23e8c1810282060a3e7c1db03011f360f1815b03051f2e0aa817e8f9311b420647c7889212b23e2c2170c291f0e22f840c8f83078c0c147bf85fa0bec27647bd899e113c26f47bb813e0d4a3dcc4d109c11ede10986148f6b084c262868a8f67084c34547b1898a146a3d7c01705320a6c16847ad84261a5a36bc2d90dae0c3c18882b3059d1eae13080708f4b05ac3d247a9802e1e9e0b3820c8f4b099410647a383b205ac0c047a1854a10423cfc1d900e11e760c18181028205823cdc46709dd0d1619a83448f33118c0f383270a3212ca2bec2b905a515462a8857c8f2f1e5c0ef81e30d951e5e32d81eb0cc91e561b8809f01a91e4e1c983468db31b6400b4791864e0b4a2cec5b70b391e3e152840a8f1b0dcc06b478b8a2e0fe23c4c1eb09551e1e0f581808f0b07ac258478380c60b5c29785bb0ad9165e2cc85968f030f7c2df85518b82164a294c5290aa11dfe2e685ca8a570f14295858506b91df61e283de8b1316dc2c4477b875a0e7417547798a52153a3bbc6bb043a19ca3bac09f06a11dce0a481828ee309a42a5476f8b5e12fa3b6c335072e0d0a29ac1eb0519148e03185230a691dae02c80808ed305140b8454b84da07ac03880490a95149e29285c2836b149c2c04143836a06cc0a1819c8ecf17042df476583da060c03e84b28ec717042be452180060b5c29085b50add1d862628691042619ca3afc2e90779152e0c08183028205c2292c5250a951d7619681ed09611d6e26884de8eb3078c2554757847a08ac0d94755885205bc37a475382de06023a8c2e7002d1d3e34f842d0d411d36396842d0e5d1d2e152834e8e93085c10e86688e8f085439a842d0e6d085621884290e75083e10782150c25) (ReplayFast.packedGroup 6 0x904436c25d050d219e01d803d04191d560d28755102310b43a647f58146010c068418f847a063a0c8c191002d1d560d280bf0d96087c30c87970e9e1aec02787530f9a1d522a5c4630825069605f81a510dd0d9e11c881110d90b6e02480d083a70cb443341a58c2a0b6c0e983890f66084c34881a50d1207cc3dc85c90b8615742db854f0afe0d9c31a809903f60d1c0a48405053a10d42a5869c86cf1a440f2824103be0a3a0f2c51903af10d435041a58d2a17a419e8237034a077c143828f0f560fac1f4804910d2036406b805706cd069611b86950bd21a3c3bd81950fea0694143828f0f560fac43441a5846e075c0f287ab034920f63bd819503661fd611e87f49023098c11c880301ca08ba2a5c41308c61a8216dc7b303a6136c19e83b90426087c30a8691086a1a842a584750d490b061ee82c106b5048e231812283a702fc3d982db03a6185236bc06900ce09e20e9c86f067a0dcc10981d30d1e077c02780d90f1a022436b8871015d1b5e02781df0dad0ef61c487b9103e1ad2170c2d905c20ef2194c3730652012c040805900ae1e3406c8367811202ba16dc615017e21bc3d981df05b5069603880e5046206440d2883b02110b6e05f87b306ce136c19e82db0772090414343839022018a16dc1df05b6136c19e83b9048221d426d833d0f321f4c28d828e85b7136c19e83b904820b6c03281e50096016404082f5076e0e0c41e81088daf028c3e8801686cf1854027833d06ce1b5a439c3c5109d21ae14e8317056a0b3a3ccc2d905c20eda3b5c32b0ed51b5e26d82db077207ac0c081830fa200f43cc87f3050e21bc3e681590dae005c04e80d102560234038805902111e66120886e86cf0d9c43741d1892207421b3c367009e1856109821f0c290d9e28c81e710d61e641b3887182b2060a1b3c32709660c0419e887106ce0acc43982ce85670a64159487389620a6c01f82bd08460602438c49105660b52437c2130cad21b6131828a90d7079c4324867890a11642574827816e034a40fc4cf09c11fd607e82328eab1b1c21486c88b57056c208440f80b221a2091c15b081d02fe10f80bf024616ac3d9821f017e048c2d583890c321b3c3a786bb009e133c27085c30b6e15fc2df85c10b2616f42e685cb0b5e17bc35f86bd0d6e1ae424b884b0992132c36486c3057a10a419a8343097e0d0404d829d06be0b3c19386c48e9f10bc3a6c4c90d9116ae2d584750e991bbe19a834288eb07ac1c484cf09c2170c2db857f0b9215742a785bd0b9a161419e84db0426212c23a86ed0c3a17cc34886af00921ed414682870a32132c1dc86f10dde0dd440f46af8da217cc0c087d103061d540a486af0de511d61c484cf09c2170c2db857f1096084c0f585c90aba153c2de85cd0b0a0cf4217843308ea1a3c2f486950c2a1a7434f874f03021f440c1816d029205740fd80170122026406c80d10c6a02dc05d807106ea0cb428c839d03a11d3e34a85e90d1e07ac1c484cf09c216f42e685cb067a010c263874f05761a640ba842508f213ec27e83c5049a1fd434d474f881a104418082ae88eb11d40f584db104e1d3a425c4bd03f20d0a413c4c9009200e419e81eb0e0a1ed414682870a32132c1dc872d06ea1c8c40fc10501a60f1405987fc8e9f1d4c3e881830c0e1b8c39a81490d5f05740fd801701221aba3a6c5ab0df6084c35284c9085e1cfa357c0b901a116ae07d86310b560c9c28c8389099e13842de85cd0b9607ac2588479104e13f22d5c38901f618c426784e10b7a17342e5858504261854264862b0c4e18c42658625066a0f1427d841b06b5074625884b30602110c17540fb867a03ec0e8458184ba092a0e8c21309b607441dc82db009e07ac0c087d1030600f441f836b0d321d4c39184290e42057400b856b817214ae04e80d083a30dcc28c832707ee0c4c1c081eb051a12c4259812f0602110c1ec81d105d503ee02780fa86bf133c1e284fb07ba10f4177856b054103ee19a821309b60cf41c4835f0f1a03441dc8091020a03ec1a185810b32171c27087b9099e1ad440a86a486bf0e2419e84db03d60d7c0c183b906e60364044802b015d0d7e01d80b3066a084c0f587d103060d7c3a9868f0d4a20fc267837309c21a6c29585bc86bf02cc19a82130d5e133c27085bd0b9a16143fe85ab06bd1abe01d86e90d4a1cfc05c8429002e057439c45ab866a133c1e284e10b7a170c2e685b70b5e15fc1a1809103f2036425f837308321cb2091c0bf043e0e24091862d0e86133c27085bd0b8617342db85850b5e15fc1df86f70b561cec02786af0e4a0cd41a1809103f212fc20c835f01660342357c04f04261a84247c36b091d16ae10984c90d410efe109842f0d42132439d412382460efc2acc42d086a1bd21dfc213086a132434841238712113427285c30b6e15fc2df85c10b2616f42e685cb017e087c0cf833d09b6048c16d83bf0ab216ac19a8343068210c41098091053a1abc3a684c90d491d3626783c509f612641ee46af8c4e1804395869b009e103c40f80d08b570e2410f8123017e156426384c90fcd15662ac85ab085a18aa2d5c213085a1d3c39185a781820dac2bec04f01ad156622684e50b8616dc2bf85bd0b9a161419a83430e9a10b4048862b0e7e0f1402780d101660d72091c21f0ab2048c2be842d0d91)) (q (ReplayFast.packedGroup 6 0x5f2083c1070a320a3413387b503560cb417481b2820f09a4082c511051903fe001801b046e084c143825d04be098413186150d2a18d403886a5072e026402484cf09c217242e1855d0b6e153c2bf80f790961dcc0fd40bf857220e2045c5190fa9000e00d8001067a0904001821f0c2a0a1c31080bf011502b61c1825a8117090413282670f6a01640878111011603dc05682e9001205640ce81ac817f090407f87aa8007006c120819f0002031c109828f050e093405f8313061e17d43698695020e000c37e851907e21c241b981d2817f0904143828f09b602fc08287b504ca099c02c884d021e027405180f705ba0ba41728143002e051402c8269031d041626d80bf04820a1c126828f0426067c2f3868d0d12000c34d868f020a0794348410586e620fa001c4d103e60e443dc85bd0b92170c2e6855d0b6e154c2a7857f044e089406d80030122043205fc241050e084c12e87ab0d1e01644268191017e02740518104828b14642398157035a05140c9c0490fbd063e26d851b094621a20c6c193035d05462ae8556827b17342a9410590d221540ad828f09460bdc00b82e708e5006e3d9822b020a006c3d985ef0d7e1ae410f861903aa078403880bd0fea1e9c00b820d013a05dc06841058f6608ac00d81c10f6617bc35f819f0002136c08286c5043e18643cb81e303c210c413980710d8e1474097815b07e60fd41b9833105ee0bcc2094105820a1a9c26881f30036070412685ef0d7e1adc2f6819f00020e443dc85bd0b92170c2e6855d0b6e07842a9854f0afe01c411281270006024408581a70219041600d81c10f6617bc35f82710209006e00d840e81ff016405f8111021e00ac07480ac8037063c35387b3003618e41cb80990f7217242ae854f0fd2052407f401b8f66006c2f786b901fe056c0ac81530d8e005c21980b9013a1aec1b980d281ff05f42bb816f10c61aea00dc7b30d8a006c04886bf0d722044365874f0d7615dc027818d02b209bc068401b872203fa001c3910fd220dc1a3813d0672101400d800302a2147c2dc8540831f1ecc11587b30bde1afc35c8001047a063c02c884d10aa20ea115c639072e0eda0ecc5cd0edd06ce1fc83f506d20f620c8c23d00b221340d9809d014606420d2c0b7011d0636025876a820b078403840fb85ae12042b685bb0b4902fe11e810f045606b202bc04301ad000605f81a500ae196c00081050f2d000600084db067a0ee407d85190cca0416264842d0cc50096024886901b20c0c012806081f7000426d828d0b020a3a000c32901f60e2407c80010cc2178432e81e903b20634038809d014602f43d440fb86520b841c480f900020a1c08280fb0a320fa406c804f090d03ee17084db0f62031c287866701f611d2170c2e10653087c30842e1871203e4000828d051204142f08661031b07a40ec8071017a034407ec1770419000633085e10cbe177c126826904ba1ed4333865900e6133c0f987b90b7a17342a985cb0ff6089c27e884f087e06e408e837d00c614bc2dd853b0a8a0384000818c80af069407e875503be015c170832909ee0fac1de85c30b6e15fc14684db067a0ee41c4851909190fae02b82e1046e0a1a194c057098a20a2170c25d04d2093426d833d05c20ee41c483bd0b7a170c2e685b70b9615fc41484cf09fa11e419483eb091b087c307862d013221841a143eb8a321d72194c7b5043e176a02bc4db067a0b841dc8329051a0fac1f4828d0a320cf402b8487009e12443c682d5030600bc1374487877e13242ac43bf877e1bda02bc04910d2035c06c8057017202ba194c33d09b6121c17083290f69121e006803b000a00e405780d08653097413484db067a0b843af83b900920ca40d583bd0b9215742a7848703e61abc21a83be890f1acc21a86a8888b1d0c21a86fa8357012413282690a320cb43a9828f10d212540d584ae881f087c30c43c1891a12ba1dbc09901ff131426586cf0d86133c41940fd834a0edc07e81df01fd0656355885a81ff090414382410712093410f828f0a320fac1f4810703e613443dc85bd0b9a154c113822501b606140ca8059020603fc06c80390f6a013c38481d3886a1bb20cac4d1021206cc0d6809108920524293410784ba1aac2f58617081e1ed207fc6210bb61ed207ec1a5017e03f4408879681fb069407e88110d9503f60d283b7043e186407e81050e9e1aec1b9849a81fb06941db86bf0d721dec10f861901fe065435384d107121ee42de85cd0b96074c35f86b90ef611642f7810708f2111424384fb03660f0402c80fd00e202f4098410789560fac25640ff8712093407f86cb020e08f435384d10f7216f42e685cb03a613f423e874c820f041c0e9c4c50d9d041e07f86cb0d721afc3bd824d107a117421886c681ff093435f86b90ef617bc1c4845903a61b3c267883d047a041c07f810509c21a9c2de81f30b9a154c11281850362054c0ac8798907b133c35f86b90bde0e2441e86a703e61ee42de85cd0aa6089c11280db030a06cc0d7810300b6054c3ccc0170172023a0cac23d032a08b20e9c50d03a609ca1dbc75503be1d540d283b7007200f40c043b784820a1c26d833d043e21bc120879904d209943da8059051e146c1db808110ea18c4026847490eb136c19e879910d21ed21dbc2f509460edc174814290df) (ReplayFast.packedGroup 6 0x5240fd45cb805a1042250c16f084a12840be45c1899e13f218ec31d07c116fe10787c50c3116ee26784fa8b5b12cc2d684b08b73053c0fd45b782fa00840c04047808e0aa416745b18b6220c22dac0470b6705740c142f785ee06b2058c139072602c22c6c1b50b8616322d8c4bd028a07ea0e3c1c70331168e26783c50b4502c605883de8b5f0f1440b877f0ffa080c3ee42118ec61bba107c20f04221a2a107c21b041d16b6221801a8b470e5409a855c840b07d41288204842319b41088618841f083c334404d809a060a159c023056505162a68525036a170c0a245a1889a0f522cfc099012a188a2cdc4cf072a15722ccc4cf10810cce32183328aa315441ee458f8a2a1e120c6c4590319163641a84dc8b1702e43ca40fd817a03f42c2c0bd01ad15fe02781828af3013c169429f81320a7a2bbc3b508ca13ca2b8c463104515b602682ce8acf02940694563849a0a1a2b0c335072220ba2aec78109c1007e00f802b02fd02c60588592810b021405a455b8b2e0b041a0455785f60aca2a8c5510681154e26985528aab0cd41ad455389aa1e0a2a7c4d509f511d618f8474880f12ec203454b856a0d82058c763068502ae0558007016115062a0854783d20a3a2a2c3930a870cd41a1835b0ec6161a21dc68909a21a8a0edc1ed03b50b9e01681a682430f1427d40e18816103401781c105be0c940904087844e021c112822708760384173857286bb18cc120865481930e4419a83c5106e0d7406483de8a831ed4144411981be0462090c4b30952077400d4115822a04841ef41138226089a29fc1e70005114e12884fc84c3114c13085a28237046c113405b80b600c229ec70d002a002c00983bc8a77117c276453989021194365401788be11ac38480150016004c00b45378d06117c33f453184b2095c415446d86320e3c1ee43378a2e1454397426f88da13ca08cc33707160f0c1374117822e046427f430b861a0c2c27d452789ae0f1c293447f89ae094c23f84fc8a5f090c28e452d866e0e2c1a1452784aa13fa151c2a30815147e22d84f28a3b0a3c14482671059120635f84808667002c19944bf88d6116c243c677090d125634a80150016004c1db449389ae1f72248c38b071e15ca246c25b057a07121c3c127025e0e1a233c24308ce13d219cc3390685121e00a801300160dfa240c0150026002c1c1447586321e0a199c01500260cca239c411081a0bf40e04125824a02340624445813e02e41f580d10fae11060248070887f097411b840583be0a1a025c04b06560202079c0f310290ffe18082fd06a90f661ec822e87e3010404043eb816e03bc04742318f5601c4072823087b303d417243d784d61dc21b3c50f06cd0f562688526802f182400b43bf8c020efa1dec60b07790ee62ed83b8876f17a41db43838bde0e0a1bfc5e506fd0df62fe86d886bf17fc1be433b8c0e0d7a199c5dd06750cc63018332865f183419843298be60cba175c5f905d50a6e2fb8328852700fc14d41ab807a06aa07fc31101fd026e188809a838b0c2414981c485d717c41754015802a0baa005c00b05d5004e00982ea802f1b9400b43bf8dba005a1dec6e7002d0ee630d8016876f1a3c00b43838d72005a1bfc671002d0df636d801686bf1b8c00b433b8c7a005a199c6df002d0cc63748016865f1b4400b43298daa005a172c2e5002d0a6e14d801685330a6400b43218ab6150a189c55b0a7d0b9e2ad853c85c3156c29c42618b1e098211ec5b504790b5e2da8536857b16d42b3422b8b7608aa15dc5bb0fd90ae62dd856080c716e403142b78b72158a158c55d0a8d0a462e08290855f17042aa42a18b32162a139c5ad04e50a5e2d6859e84df173413742958b6612fa148c5b1097d09ce2d084408457166c115426f8b1a0dfa11ec579047909862b882d680c714b4031425b8a62018a0e8c86503a103ee18680fa82cb0dc440240b5806602d201ac03502c908f614a833a84570a5c1ff41e5860e0c820ebc2910541074e1868480838b00dc15b41c185320aba028c03900a106ce1878330835f0c3c19741ad861e0cca062c03b018906ae0e2876882e300f40b841a785320ac20c8c3150925063e18983d882af0c4c1eb414386260f5207fc29b0579026e14d82ba80370c5424a40038036000400180ff0135041e13480f78a1e0a3204dc21f01360e5c04c80f70c2e1ee42e485c30aba16dc2a7857f0fd20d0c1a38149080a0a7431488610a9618b207bc157020e050c26784e10b92170c2ae85b70a9e15fc425834703f60a740a4818f0a96212c0fd814901ee05f4027816f0ab20efa0c7c5c30b6e15fc1a385c90aba153c42581fb080a0d0c19a84cb0e41055e2628106828b20d427041438d6a1ee42e485c30aba16dc2a7857f0fd20d1c0a48405053a1ce407b8413009e118c22241078426185434487b90b92170c2ae85b70a9e15fc3f483470292101414e869d01ee104c027846303ae1a4204dc21f042618dc307863503e613440ab87b90b7a16fc2e185cd0b8216dc2c285af0b96164c2bf84c50ca6050c04d81450c86190431d8497020e19240c784cb0c8d063e19a83c5097e0d0420182c106bd050e3dc85c30b6e15fc2e4855d0a9e1fa41a38149080a0a740a1864b0826118c32741578c860e443248107028b193c218864b02b6050e216864d02de))) (q (q (ReplayFast.packedGroup 6 0x14ae01d84c90d9214ac321c6c106e2188621786ba8a5700ec26486c9067a132c1ba804f08521b1c02a87f50a560e0a30dc20b030100ee01d861b06e204e230dc4c90c2f183410e827d885e19ca09cc21d0cf100ee01d861b06d6182c10e80330d0900ee09c80bd017200ec30d804f099218342168429043a19fc341805503b616d41bf41398c360dac26486430c16183409c827d0c160cd41e2860d043a18cc1c983df0b261d8c1a0842d053a10a433f8537081504e630b81390fb5185e19a83c50c42185a321c4c90c1a186c02780d1013a028c2fc8055043a18f6214867e8c7710b43414637801a001400785f88a5f219c297820c8c2f185c1ef46218b22205c3bf835b0836140230dc33d09960dd230bc3930fb5183610e86808c17087433d460388ca121a300c3a3021908b61c9822c8bff087433e45fd81460dfa18ec137063917de1e28554891b0c2424642fb85f617da08dc0a5023517e610e837e8bef119c22f81c1005e1032058c7210c960f14058455b866a173c2ea87630542156a1dec09d01460ef22f9c09d01460d7a08dc09d01460df2058c3350161021e08d80868bd7008401782ce816302640584563801600542b143d78a2e0f5a2dcc1ef0965163e02483148aeb0244068405b8146016a2b3c15b0f91158e00983b88663002c00980150661157e03f84aa80ab059c3e5403182ba015401842b7838a0adc2af4547805605ea2a0c245087514e629c873708661bda29cc43508621bca297c16b00e114760058013002a0d7a250c013002a0cea155c2ad05560bac0098015053111f6009801500160cea153c2a706ad11a600a832886471b2c22b853881b7119419184a880c7018c06d427580c609d221dc0630a8110e6031851c83b7018c0ed43d780c614ba005c0630015004e0318012823f018c08f423180c608c200ac06300290c5603187b48623018c3e9430f80c6200a17cc0630f550b9e03183d680e3018c03842e38046069a16cc34f005a0d42139c34f06a21efc173426185520a6212fc47b04e508b619a80990685079e3b3881e81d3077c001406380c603a43824063885a018a0dbc44d09bd06661e287fc80c70c5418780630e1212b433b81eb04c106360cc822c8213158c3ee40638e1204240db84630e02018c0c641b78cee1c2408484630e02084c34a816f031b10a438241098e1206dc0f3810905c60b6428a84770cee1294188830f043e18840c6804f059e102412f418d831a084c382816f0d29097e10f86210622060c027818d04261c14250869483cf079c38441b78e120b8c16c825f08ee018c3828311061e079c0db84090cee0634167804f043e18820f3c1e702110abe15282ca84bf097c3844261843a1afa12fc30f062a163c08441e783d621920dbc4a502f9063621786ec82131afc10e867681d3018c0b78695042619da06dc2390a8e1eac144407780021b0202cc24704dd007600e81e7050e01dc00e81e7021217a434a87ab00b2043c3ab80ed08d2116424a4077821201dc08680db003a044402c868907d61a8c33481f30876079c0cf84970bd21a54349868d04be0a3c14386a50a320934093869b044e01c409e82af036e16f42e784df031a13f4178838d0872098421480fa80ef042400e83eb0d4619a40f3827b0bd2000c2f5401d803a1a9434a85e904bd007627b801d02120be40888077021a11f40f782870dae03a43e883b685f300740f786690c2a0be405180490f3911d602f80e7021d0c16076810e803b17a434a801d0d121eac220401d8d2a17a412f86a5003a024432b81eb051e145435182f90d3a1ef42e487790cd207cc2dc42f98cd2185404e80a3014a0edc0aa87d1009e11ca00ec1090222043400e830505f211d42f48695100601c414381cd09590076084811100be159c34a85e900e2200c0848111003a009c14381c902f5159e084810d08eb049c220c1eb050d0a2e0f5828a86cf115c27a425f8a1e097a084c1090cd106ee27f81bb09f5097e147828903de1f4a0c6c5e90d2a1ee440f83670d1104262bb810908ea09ec00086970a1e1a9426785190d3617cc1c484e10b7a1dfc2f486950c2a07ac143824d0fba1a641b2856701b204ac220410988ea09ec00086970aea0ecc28786a5099e146434d85f3071201a40ee84e10b7a04f43bf8615050e093412f87dd0d121a640f98365044e159c06c80db0176010c08483b700be054c0c645f580021a5a23ac4750d4517ce334827b08ea1a8c00085eb8d2e029430a457783d60a3a1b3c3670d4911d628a84748aeb0ecc1d0849488fb0154088447589de15dc1d1844588ae1252160c45709dd07961cb8832823f003422240f5801a03d2031c311062a1092019c391099e13842de877f0242205c19a83c506b6170c3f183410b8e165c16087dd03761ff408f830d00660f7c1ee807504b60af40e282ef00c615d423e81e481c314640704307860e11d226cc15d0bd508c611c82308233136408c446788be102a00bc45b002d0fae28a846681ff027c1f5403f807e03fa1ecc381031d03160338049018a035a119c335072e138a0e3c2f3036503d607a8011000e0ba41ec81c70465178610f85e08be30a1c146823b0a3517ae154804705ee104a026c1e9009917862ed84c9085a1a022efc4310cfd177605480a106fd026e01f809a8bb7087c10c86688b9b) (ReplayFast.packedGroup 6 0x183436484c50e7e07ac0708401009e060c3e887a3050e0a3428a873d0aea012c038858509960dc40eb87228aeb06a40138160823f047c07044518c1a1b240f586070aea1f440c08451062a081c16d87f50bfd114630686c903d615d43d1818301c21004303828704821e743fa8027017a01c402584508aeb0384027811f88661bd2070c60d0d921a0439a81eb0d721a7c17b811f043e18ac2b5804f00860cec05c809d01c2034a2b5c2f7030605742b5833a89b308e4436411f8c1a1b2439a86b90d3e07ac17b844b0e7a1a0426c86b104ba087c31584cb0e4615d40c1815d0676041c08f81d70e7d15d602180490676131405c873f0a5e00cc07f871689b31a0426c84e1843e18aa26cc64d0c1a1b2439a844b0e7a1ae434f88430b921de40f582f70c0e11d426c804300920cec18a80b9041a05d423980e1013e034a26cc60d0d921cd435c869f08961cf40f5864d10860f6c11181230a1e1cfc2de877f09a21f3412581090943132c391447585ee1a0402785b503060cec0a480b90aea1fa2091c1eb0246013c3e6824b051d048e0f5828f0496118c091861702b60bcc3b281ae88971a043038213043e1a7c31581eb04c60bdc19d83b5808616ca17bc1670cc9098e28a81eb08be12ac05c87a5020e0a3400d831505be0b6c330809f0381091e28384ec840b02443b641a189a2133c35882630e7d00d601a820481db1f8c33b405b81220b6a02cc4c50e7d00c624b83db0062016c1738059009e181c12283b508fa0e8c076833b02aa1f44026847504e903b604e80eb0219016e027860708b6102c20681550a720b9c04e82450fde0364068836b01721332018c04f0552028c0ae803101da0bdc26c82d506d600fa029c0530341016602c824700b61282173c21d0d9106ee267881f037616f207bc4e10896137a070c60703d603dc35f84cb05ce0dd4070851908aa0a34132831500361d72173c1eb0c0e203c1738049019e033418a852f0f4e0a34143820d067614540ba811f01861034367c46304950b9e3e881810676082c3f540f783d60b9c07b46bf8d3e1ae610986808d6f145427741d780661c5a00cc01903ad05fe027817e84bf135c0c5825e8d6b1c8c396873d0c9a1abe43985cf0ece1662355c7a101aa203c0aa82928d53176c34ac6150c251a3e26283b685d70bac00a800b00260a641a7445389ae114a2d6c149029e1e5c0c1407b80f601a6034832b0b5919de2ca877c89ff0cac2584253878a0d8208ec255044e047427f41b984a608940dc84fc881f19b4015867702aa0e0c04f840e8cef19b436382130ce31a2c214874c8ccf186410f866c8cbf01ac061829888c3118425942ab8556197a332c15502f9198619584b2859f0a74167465183e207cc34445f98f7e11ac20543ad8ca20eb439841f78616133c385418983ee06243fd4573899e17242eb87ff0bf213f2228c4290866132437a444b871a114422585728cbf118420542d986a20d3c16c80a10531197602787c085fb00a40d382fd0361190e0ed87d0854f029c15342ad855a029c1ab4539805e0a620ddc77f037511162328444891b10bc237c4290de50ce632a843108dd03ee18680fa860b05742e54041801e190a018c041006102fe1b580be848f091c19c423f847e0c1201bc037091901661d1805880530bfc01444bf8e8e212429c446f8ace19fa234c4bf09e51176237845d090d04fe009800b08d100d609f803481c7088430040c38186038c04746018e921324300463b80920362300c21d0cb2180434084cb007e19743398373009e1e4431d465d843a10bc34045fd813a17f232cc21d0c25180627b827b0c01185e23184b28bf311e43e345a9806617e218dc31b09b90ed61da85a88c03088401d85ef0c2517e626586248bdf00ec2e6c21d081d16a623584f2847b08f40ec42fb8a760bec233430587460c1219cc3b5067116761cb86488afb116c42b41e783ce173a238c39f097d101e238868a8637170c2ce87e3080e0d02130c31b04c211c6109866c84c3085c18d403b84c219b410b803a84c3084c01d40b1847e02c20acc15d04c1054e0ac8153076d0ce623884f2807700ec18dc669060f0874345426182aa0eda07dc30703a603ec2d4831b0a45057e1cf82aa81db0aa4209409381260ce202dc04500b500a601481a6816303b4300403b80761a1c01d881c80b70aa40af805a8077173405884c90076098436442d188521b1a130c42f0d76013c2f78261017a082c216865d0d950986217857d0d7502c626482610161035602780d48163132c01f803b0162185c027865901ab0a9416840b181aa132c01f803b0162185c02782d100aa0aa42fc80b901ad035613080d48cbb076c0c04261843a197206ac4cb007e00ec30b804f01aa08742f2867f05a2015413041c190ae0704205465d88521a0206ac0b9013a035232cc21d0cfd192e19582d2807700ec343803b1039190e0a9817b03aa078403845ff813a0cea2a2c0990a8902c633f80b10e2900ee01d85cd8bfe1b122ddc0a3013a0efa295c0330ca100ee01d852b078a2162295c03b09921b2429580c1017202f406686430bde0cf41ba842d08521b2c36381db00aa16d41c1452b807619b426486c90a5618e426586430d860e4c04c83350a860d0c2bd85830efe1de4216842908361b1c09085bb09721b343f285cd0819)) (q (ReplayFast.packedGroup 6 0x1a7c21d854100de09d413f80fc80df0a3418a804901ae02241038547015d018e02980310e5a01bc1cd860d0d92145c02c811f0d02034c10980630d3e0fdc06080bd098a063a037c0310e5a016430686c900a61e2c031c0310e5a183436480530a2e016408f86810c0e084c06980d90d3e02f403e831504ea0a32025c0310e5a014c02c83a706a200c4396860d0d92014c08f83a700c6022c025874680c7014c02c80310e5a0e9c1a780310e5a183436486b90d3e047c02c8053074e1dd4053833b0f16145c17981a70a7606cc03f82f680a7018c39d80310e5a1834364851900a60164405832d03d60452029c0310e5a014c38b839900c61cec340805903ae183436480310e5a14640f5828d0c0e131413384cb062a063c400406380a61c5c39e811f0d0201bc03182130d3e02ac048809f014e0cec05a81670c1a1b2408f86810c0e097418a86b10092064c0bd86630292168205ac11f00a61c5c053809f06761e9c06587d08157047c02c80d9009e1562037c60d0d92047c02c806700a61c5c30386b90d3e0c542c280bd0086034c3d3809f0675014e39e860d0d921a0405586b1016a1cec0298663087e075a029c0310e5a183436480590d02000407d8063023a1cfc033806f039e181c22687ff0b92170c15887e3020a193411c80e50462043c0c28052823b14441e983f281f7183436486810c0e000c331844d01f6170c3f181050c9a13640eb41058d020264109876d09421a7a07dc0310e5a183436484df0ffe0684082873e816b02ac358860d0d02000402c80310e5a1b24303880b0a320cb417c80b5051902ae306868100020164018872d0d9202ac07d880b0a320cb408ac60d0d921a04303828d062a075a07dc68103ae047c30686810c0e000c331873b09a206dc2e487790ab211d425f40ab816a02ac39d40b58c1a07ac36440ab8d02016408f860d0d92181c2ac8275009e16140eb40638c1a1b24303827480b3047c018872d06de1c5c1b487230c1a1b24340860700b21cf405a80ab097207e40f981e501f61ac4326873b0a32018a05ac6810c1a1b24018872d023e0dbc38b860700b21cf4074866304261a7c0a7873501f61cec28c81eb016a10ec2c0828c81f700c4396811f06e61562055c0ab0d0200c4396811f06de1c5c0fd809901f6193205ac0310e5a047c30686c90c0e02d207dc0310e5a047c34082130d3e0dcc37a860d0d92181c21985590e6a1cec05ac51903d60a342c7856a8157016439e80310e5a047c34082130d3e0dcc30686c90c0e1de42ac873b0a3207ac262828d0e7e093418a832d0ae50166018872d023e1a04109869f06de1c5c1b4872306e61bd430686c90c0e145c02a86b103e615043268099015607ec2a681b5053e016439a40ab80621cb434082130d3e181c30686c907ae198c0a7873500621cb408f860d0d920dcc02cc44b0ab21cea02ac23b051e0a240f482f8809700c439683a7023e0dbc3a540318d02138434081d700b2012c39d8681043a00c439e80010e2e132c01f80ab009615d2018c681043a1b2430380fb0dea013c018820b017a09d40c0403181f61bd42d38723098a1cfc1e2803f009e012c0fe80c700b20e2406880d701220d2c38b80310dde150c3f181c50b2a15a41ee811505c20c5c3a380b5008e0154041833a8063012c39d86810ffa161c3b1822d0c9a00c43a340fb809610d439d40e186920d3406c40d587221ee202cc04b00b21d1a055c55901270dc406a405980961cec34080590c0e0874364821f042618ac34f8559009e015406880bd017209d42da833a80b3012c39d868101c2016417387470ab2056c0ef80930afe02aa049c04b00b21d1c07087170d020b9c13d8607048209bc074873c80b30164070871700961cec04886810dc2181417387470ab2024c35881f30296087c109873d0c561a7c285804f00621cfc32684d70726123c39183350dde0f142bd87e30efe04640ec859508fe149c07d409380961cec2ac874701c21c5c34082e70cc60244049873d0476147c02583db0d02181c10f82130c561a7c027825d08a21e8c0c6409380961cec08e868080b3198c070871700961cec048868100b21ac417380930e7a04761c8844d09ca084c2e1869f0fc6132c3778722812708ec278405981c21c5c02580910d02087436487470126052c39e84ed09e2116c122847d0c9a0dec1c9868100961cec0f982130d3e087c31586e10c0a1564027805909ae123c39183350dde0f142bd87e3027a1dfc0ec85950372047407dc121087a03ec1ee414b8d02084c34f84d10ac21282049c6810122012c39d80e10e2e1c0c370860505da16b439e809309a2158439f84c30e45024e1c8881f0fee14b426b8391089a0f5440f88310126052c0a685c50976097c29045ad80961d1c23584ec81c3012c39d80e10c56027c053833b0aea05543d085588aeb1cec218873488a3131401d825d0f4e02f413a85f083df0a2414781ef05f1012e340804b03af084c34f404b8096047e31580e1843e1a02025c60d0d9207ac070840107b6181c228811f049a09a418a82670e7e01240eb86f5009a214c0258643040e15d406b828f06d6145435a41d788a21934340860d0d92047c12e86b103e6181c18a804903d6038424b85ad03061f440c0820701a2024401581fb0676153404f81b5104a1c5a08fc11f0c0e) (ReplayFast.packedGroup 6 0x864309809f000e1a1404380350ce5021e0438433086a19fc2488682810f0ec41cf843500260ac43414035809e0dc406c4029894219ca003c2130432184c10b866d078a0d640fe884f0bae173c29481510ece00d404f8011000e16643ff881f0c6611241c481ab06aa04340888371024a00a417f82db1046017a01ac4cf0cde16643ff881f06ba18cc178838d007608e4190866b03ea1fec0438187006912f633f86790c2608c4339848f094310d434144918a2a14ea247c45f09e501d603a83dc89170be4146448985f2073a241c05908ff01b404d43c7864e0f1a23ec2130d0d0fee17c83fa837f06fc03142d5864e0b5223ac0cb0f9d0cbe3a28391043e084c31886a5076a01ac17b832f01721e9426587290186194c04c81450ac212e421781fb0df611460a4857e818702e404e82db018601c2225c0a3013a0cba21fc2a309d910ee0ca84ae887302f406843d182d209fc1e8442580d61a5a034c1ed00d107460f581d0884709b408f4421843e19e220fc32705a5105619681e487f70cb413143f987360c441eb43f787321d2a1fac3150732125207bc21300d61a2a01dc03b01ed0fce01d8552815b00ec05643ef80761242043c03b010d0fb601d8530857700ec15d43e98076148a1f3c03b0add096e01d825a87cb0c5c1d343e3842612521edc7ad0cf10f5e071848087a7087c30e43d1869214121e7c4b102ee01621e6c381069d0f2e196816c87930c9c259403b807619d21e3c373074d001613d80048373135c0dc40e984f603a2155c2dd05550a9e1b882a683df14540f743bf87b6146a1bac3db06e90dde1ed837687770f6c1dd41af87b606ba0d6c3db0359055e1ed815682870f6c0a141e587ee07921d7c3f503c90eae1f981e487530fbc0f243a787f207921d2c3c903c90e761ce81e487370e6c0f24399873207921b4c36903c90dce1b981e486df0f9c0f2432d865a07921b6c3ed03c90c9e19381e486c70f940f2434b87a207921a4c3d303c90cee1e681e4866f0f2c0f24325879e079218bc32503c90c561d281e486230eac0f2430f8a1a0792186c3a903c90c2e1d781e486130f8c0f242f98a320792176c3e903c90b961b781e485470e9c0f2429b8a26079214bc50903c909de28b81e484bf0db40f241f780fe20320f7c5070a2617ba0b1c46b0545048e11d811b8a2a15da01dc03b042601ac34940bf86e20be201dc03b0e1e084c26286928077058c1fd86ff096a02fc10f8213043a187c34986bd03de07ac1da82f7053614640f285150e160c2c2e78767103e137c2cc839108921904205811b0cbe00ea05fc16307f61bfc25a821f0426087430f86930d7a02fc38581f70b9e1d9c216870703d60ed417b829b09be1124259828d04ba099c0b7832d0076048a05fc21d0d7a084c349821f0c3e058c1fd86ff03de1f0c05f845f02aa06cc205416382c610a437f416382c607be216870682c70c34184821f0426087430f86930d7a07ac26282f70e1e0ed414d80bf03ee174c14b841f085e058c42386ea83c307ac423403b8172027416d84c500e214bc132803a83ab07840ea80708397072c03141b1903606c20f2c1e50cf905fe055817e83cb084c34d82ed04261a6c12f885d0e6600ec17281ef099e09dc1878267041a01f43d3804f0b4e00e418a80d10e3e024c324809103ca1c4a187c21304be217413b869b00760c4418743158b760342188c21304be217413b869b0e6600ec17281ef099e004402787a50b4e1e54038871f0e260b6c19a80910b761674418427784ee1a6a172c0b9017a01ac214872b05ca0c3e08f82f70b6a0efa17cc2a5009e1e840aa815d0f7606120f7c1ef0cf90bb639582e7885201aa172c42f0de10b8603f844685b30d8c06b42b18a2a07ac22b807f09550a7e14384e905190a661b886aa801f090c007423186e21d2a0f7c1ef043a1b120f7c23103dd09be216806a83df09bc0f7872e84df2174109869b04de09de3788275885e01aa137c1eb00d601a4131c16f0519097e10f8626846308743628731066e07be21681ee845f0a0c08f8215817a08320f7c21300d61a6a072c287045e039408f41db817a01c20ebc1e910d1052e0a586a0800b001429f41cf800a10ea02ac00500a906de00281ee817f001405f41b3800a14e2074c00501d106ae00282d88343001421c4195800a076a0c9c0050531063600282e4830b00143d74171800a1d42001c005000505be002831482db00141884169800a0c3a0a6c00505f101c600280708297084c341411f800a09d208ec21f0c5904560558058803b1a2c31a801d0d4104161e3811707bd03f6195856c81f70e5c04c80fb03f61534292858c81f712e425e84e280d3105403440bf882a098a03dc41500f500c605f8030819705b401840b5884600c2055c1690061022e245803080ff120c018407d82de00c2037c4c1006101b6263803080d713240184065882a06aa031c41502e10166212803080a7105410a404b882a1d1a01fc489006100f621080308073105401f401b882a006a006c4150999001600282130bc900162f4806d000a088c262806b001a09dc433400f8a2a1e6a006c5e9099200c42168609007a00e43c340058bd201ac032806d032a003c002800d0096097431b83828097219c2f4403180c6012c018872d0c1a1b24029851700b2047c34086070426)))) (q (q (q (ReplayFast.packedGroup 6 0x2442fd827b085a0f1438c85150e361abc2cc83950b3617240dd813702661de43f480ac80a702c43d1801700d60574017802b004e034402980bd0182047c038803903020fc4103881306da0dd407e80cc8163043400b80b10056034405e811f0c35043600b81410fa2047c079c267042902c607980b10203093c03540f380d6132c01c80b106e205942c28185023e1f42066c039005e00ac0668371054e030c31d82cd05ea06b2066c719084e1c52012c025074d030e17280d8816302e43f5405582de07a400b801901a200ac24482f907f621a40d481010219006600b8175009205bc1064017899601ac00b80550031005e00b80c303d60824146405581e6033406880d7002e073c035805500ba0b94058827f030504360308303039502c614681eb016210b437b842b0e6d03360618017009205dc131405d809e0dcc06b405580d603cc0618167002e073c262826f00ba013c06b80d106e2043414681eb0e861c6419a80330e82012c02a864f0d061acc066822c821b01340b7405d86b203cc02e810d02de01241ba80d6821b03cc061801710260a34297817706ea161202ec05d018503ce061816b002e03ca061c017039e08c408f827f0429017600b806b02d6059c061805d00860344079c0bd040e204c038405d84de005c035842f049e1bdc05c81eb05b6098a025c2450779005e025820b00d6005c025816b00a6059c06b8057009e09d4194809f08e611ba029c63b03b6034a025c22f02f9005e02e8053002e0b941b982f9023e08bc05e817701a2012c058c5cb08e5012e025806a802f01ac00b80b1023e08bc05e84cb02ce05dc06880c306e902c602e8053850e05bc024820902f5005e00b81eb0afd005e03585a706e2013c02e857f023e0a0c05e84c501a2005c00cc42d0e49005e1df809100d609ec216804b00a61d0c0588719002e104419a80f3053a00641a280cd89ae07cc2bd810d03b10176142857f0502132c142806b00ba0cf41ba848b04ea10b437b405d850a0174066818280bb08fc14084cb050a01ac12b805d06ea03fe2458277046d017614087a700d60174061c0a7013e093a02ec2e5050208343d387a5050a01ac06882db0086093c02e85150095017603880ff0186092c02e8355034e0bf416f819c80bb030c038824900ba0b7c0d8425785021e9c3d2823f09960a1403584e7046e122c1ba818300860124067807107fe069c1aa8249049f10bc19442498186023c07883ba847f0a14035817d05ee060c1da816b0092033c0388473081a104427381930cbe08dc07f86ce846f13141df82e5085a1c62118c17b0092098a108c19f0491005e00b840c84070ebc1d5832706f10806196814c83ff097c19383a683970b7418b83af025e063a0d5c2e505461dd20c3c373093504960ee80cb02f9024e3bf8093038a04842b284d30575024e27c81d9021a024a091c213000d024e21e81c5001b0af41f34007812619cc25080930ce600343428007049e19b4128866b049a080c0f58287078a08e431983950b3216f42e388170b2e0d8416183dc812700343428007049e19b4128866b049a00cc33c80930cfe0864309804f08621a0c0f5857f050e00d411b802b0f39024e20082bf001a1a142678007078a0cf4091878f0712112426e8203043216f404988170a95048e11882190c2503964078115031902c634185370d6d006635386b30a2a0a2a006c3c5000e09341278251001a0864109820302461644072857b03fe095c12c866f0bc619b433580b107da0fa411d843508620ae401b867304a6162415085d1024a0cd423683f3052a048421e83ef0031049633f8679097a11c43c74123878a205c3fe83610cd60ad405884350862024a072c12301ca19b4122863281cb19b433580e50c65048e09b866b07c20c7c058411182ba206203ac07507bd04363bf8817078a12ec086835a801b13dc0fe83590019043625a841d024102c6086866c800f02c41ac800700720864109842f0852024e33c86130ce6024c33f40b1842602c434284cf066a001c1e287dd0b9e175415087fd0bee080420c82908163001c10c8213042e184c058866c821b048c34140b183fa10b421784290d0614dc339808783d6078428a84ab009e1f440e540078432084c10b8007067a184c336810d0d0a021c3398433086a19fc341851505f5021e10982170432001c309810d0d0a19b433783c5057e013c04384d709aa134c33581230d0602c440b87fd0bee02cc0e2856505760e3c23680d10b26024410840b18426085c10c80070c260434342866d010e135c33581230d0608ec26984d5009e0afc33783c50b2211b421882bb067219fc2b2819f02c607142aa85890ba2140424c83dd07120e4c2348633016208fc18285fd00be07a43e8408784260864309804f057e085c003810d0d0a19b43378335078a13dc3ee85af0b9e17542bd859105421ff42fb80b304020ad40e282910aca021c1c4838b071e0e4c15d8633086e0ff4122867f0fe603442478191022a17f2086c335078a133c42783910b5e17542ad857b0b220a84339834107ba17dc027886a810f0cd42ad82b700330d0c1a083dd08060bbc00c4007842e084c10c86790c2619b400380870ce610cc21a867f0d06203c0f5837f01561992043c04f06e20364053837f0156078414c85df0d05001e10b82130cda) (ReplayFast.packedGroup 6 0x87c24341db82da0c5c123839b098a086424a41a381fe0e9c1928378827f07741e0406f80de04fc1888246827f05b409f8481098a0bf209fc06f0736091a037c13f02da119411481a309020cdc0ed806f0d7508a6232813f02da085c114824307360c1a121c0150016004c347422982da090c00a800b0026056c14980b080df1314037413f82da0a6c24b8229066e0c2429d830d08ca0c8c0ad8373060a04fa186c2290612091a114c229064e0dbc183c4c50ec201be14d853b00de10ac34e82170d8d0c1621983308607141417fc49d09d908a614d8229098a05b41d7808106220bf610b849484530a6c0b683af03470e6c188848082db0a6c2428457045213b40b6836f034505b6242829b0452141417e841502d90bf62628260827304e4360422988ae121417e41a38536115c257850509de0f4422384ed0452068c185821085fb091c22b829b06920d8c21d40778cda01dc36642fb84260c1a17bc1f70cd10bd6071866c859f1f8c167834085e301bc15d41b5829e0bbc00b81fb0a9a06d421482f105ea0f1c1938227844e074217ac22d0f260a7410980310d310bc61b9836b045a1f9a177c017042610cc34842dd8576084c071867085b310cc35d40fb889e053c07d40c58092022406242cd83be06f414742bd874e0f640f240a5814a06c2120c24103610aee23e868710521a1c352801710390ae618681b083ab16140ea42a784ee10fa0dbc2f9036d06c60d882a70c650a5e14b843e8183077c06042b7899e11e427e824d09150a9e10e863885330be41e341b1836218ca14ac31708c107c613d81f10ca21e7c00e418180a61a62031c06303010a462ec85e7002e17b20adc01502b50a2e1a6802d0aad03b607686ee82b7004c0058221077103060ad80c08097012c060419f88ba0302012c19f00490a1632e80c083ab0754060400f801e0302141c82301810a062d580c0800b001406042758eb20302139c5670181054e0a980c080830104060426f8ae2030207ac19f01e906860d080c084cf1014060426387d60302001c003018109660cf879c8347068c0604061833e018212bc19f08ed077e0ef80c080bf067c02f4197833e065a0b0c19f02c1092e0cf824a849f116406041e383c60302120c2410181052e1b483aa823b1a0c08e824f0d96005c0a540e981d20302127c21d0d0506be28581ae8493014c345408981ae022406c424387360cdc0ed423f8732120211bc6130c2a08dc137862c846f08f432c861903d60a6c11f86130c2a0a3411b806980d201f211bc61d0c261854035829b046e14ec2158628847f0a6c2788237846e115c32c8619053607ac1e4823708ae0a8c188823f0cb218641588236847f187421581c10c5108f62628694846f0e6c188856284631734309422f88c6030205ec2210c26085c05e866882b7056c2bf4227864e0dcc1e3838103c9057e233853b02be0bea10ac5510682126418c80930af5083603f8482841700540058013052508260ad80c080c71f440314207840e0c441d642078a7a0c2c19941f7842e19b20edc327061e0ea20cec67f024310cc3394093878a1dfc40b8121033a140425c84b701260d6a0e5c4570c05063e2ee863280f70a6c1b9832709da12cc254839b0622070c240848503ee079403d807101620d2c01c407b80ce01ec0c782d90c9506f612180c08363087c109860f002e18d20d7c28908460a3a0d4c21f0c4906761e1854e8337157c0d7417b843e084c30e8177802e1a420b9c3d30ce505ae0aa87a082cf084c33f4007800e19a20b2c71102461a5a0abc141028f10843114141802e0f6a099c66901bb001c33d40c18182037432b4129870a04a40ab411f84be0fda086c0490299040e0f7853a81fb0cfc0ec40dd84261952060c65501ba03f203ec07d0181040617c83c881ff143c1d740fd8cb6087432a40dd843e0372079c39f04e5037e1cf834e81bb005c308406982de0a0403440cd86760eba060c26702de047c4284081866e0e6c1d740258092020406c802502060e9a05ec0c70c021f82058c04f06e6107a047c0e30d0d014e26580528107027c0474053802e182c361404b808621c2010c42f002e1dda00cc16702aa051c17b81bd032a078c05e820d04e2217c0cd401780d6005c025804f003205542464019802e012c00c80b90042013c080404b809603cc08f81808097082c0254027804e0fc2025c209098a005c0688173051a014c03584cb0096020c33d80b100ba09d433940b18d0e00cc21686850a2a1a0a025c4cb002e05cc143828d02ce01ac058804b018210b428a864e80970244225804b0be6133c2b040c18c8e14ac32940b1802e00ac0b3805d04ea0ca404e863e8107132c00b80d102e60a1c146802b0122059c029814900d6020c02e827704ea1be437d839700a9020e0a4839301060efc121823b09ce1e74205829d068e160c3bc87e9085a1aca041c1490a2a020c197874501d20582041c39300aa1c9c1e2822d0a8a15ec2c1877f0ef207ec25c841b0241015626785b080a70434058805306fa020c05c867901a2035c2628091013a191402a80c10419015638e85fb00d6005c0a4824d02de097403986ad03e61fa426b8549085a04f43bf8719044e037c06e8055092613f40dc8417047a096a02ac36900a9030600b8173098a052403581fd09960a3438880ff0e3a)) (q (ReplayFast.packedGroup 6 0x93c009807f00d20bc406b84a7065a0dbc193808f00ee0a3c146814d00ae05c435481610362049404e882700e1015e2db80cb00e204ac02b86a880ef023c07f823100ee05c402180d90056060a03bc07701a602dc05d80710136048203bc09f00ed035e25881eb032a03fc118810703ca04b41a5805d01ae026c1e7410781fe08c41b9810701c60b62041c01300d20c0412b81e300fe008c13d82f909620c9c18080f1010605261cc83f50426121a078c6a304261a12041c19d00a3084c2fa402380ee02f411f401380fe0c04034822f08aa008c0ae840902aa014413d82f903d60a3c14684b1065a05340d8826b0572081c009848700020df2028c0770b7e02f4172840f06a5008e180845500fe01a40ad818302fa02ac02882f90822008c0c980f1002501460be80ab0196060c2588149065a0c9c14680710256049c208802300a211cc041819282b7115403f830103d605260a48495042e12020a4c06901e30e6403b40518962060c196805081b718bc058c21f0d0901fe05882f903d601fc114828c80ff02c403f806b091207ac17c803d807a0a3203fc07f08aa01ac06d821f0c79036e2148628816301fc18080b10732036c22a806b05a2088432c40db82b61202058c06900ef02f403b407f80d601660298359007202c4010403d82de099413f832d003612c200ac2f10017145403f803d01b60164035878900d2115c222800b002600540af4059807a01fc28a80f102d213fc258807101960164162847481e305241c385150a6900f628a814905fe00f205ac01301e2069201ec0b500fe00f40b683710af105b6036806b0c2a04cc03440b580fe01ac0b680b503c21aa20b6c07f02da127c08d8465029212440de8069033605ec2bf804f0bd609620b6c5151041052608d851509d605240ee81a2829301a40a4839f00da0ec408d81bd047605b40cb820f0a3a002c009812300d60eda0b6c149073e0ec41588014829305241498678829301a403f811b047609140b687c30292119c14e82a90a2a13ac0f98821035e202416382c90c2602241bf41f381321e4c2c1877903f601ac328416d80da05b20d7c06b0bb505b60b6806b035d05b6034811b048a06f411d812300d6145434b869d0d1219a40f9816d0c2906be34c82130cf5066e16582b305a505ee036837682bf048c036835e80ff057c28a807f0339057e0d7843302f501fe034815f08be17e403f819a835f1454158815f043e084c0d786288527084c212427988661b1a13ac2e5014a0ae41a8424b814a0ae41ab4045808a028c06c4211814602741c140f981f208420d8c0f9049502be07c80ae80c303e4030410f821e06c2085c10b036109b618581b084d70e740d840a3814606c2054c0a9036108e611c81b0848b09140d8409d813a06c2050c0a1036109a61d981b081cf039c0d840eb81d606c2131c4f7077d092627b8278828713dc0a1401b89ee006a0c8c4f70321091e28282ba848709b415d423d84d60aea114c269057500fe01f82ba843b143c15d421b89860aea101c0bd040504060f5810083db07b4330420f88ae0b82105c42900d907fe0ff86cc840719b4109824883ff01a408e41db85be0aaa05ec21d0179072e26282ba8393078c02541b7823e097c1528327055e201c155820a836b07ac17c828e835f005c34e419b833612a203dc2e500f5022e04581c900b105e619585b882ef0be40ff414b8e4e048c3514115874606c2079c3a10361020621f846b08b60202066c21302ed025e03f827480f70e641a8406f874a052a034c07b01e601a4066809706f201bc14d8067065a0af203dc09700f6033411b811502f205bc2ed407b819a03cc08a807b07360a6c0b4833b0405068e04584aa82f30a6c14681148243032c02c4097819a08dc26585da80d3033411b85db0536045403781eb091201a41464095812e025433c40cd822a048412280cc824306c4079807b07360454131829b0a7605e40908213002e194434e816d0d2d048603d839b053614ec33f83c70241033608a807b07360a6c27a828f02d2129c0664179822a08ec0db416d813206d2079c29b00f60e6c29d816d078e0b94079416d853601ec1cd823703fe0a6c03d839b0a76087c0ce4115853601ec1cd853b035d03fe063820e811f11fc08a407b80de0aec07f829b034614ec22f82a307f201ec047816d10be15f41e4815502f205c410d823706e6022203dc45f053601bc15d853b07f20a8c33685cd00f605b20d1c06f01fe068a0d7c06f03470aec08380e305ba19b2083c0e30d8d03fe14d80ff08ae0a9c0d182370562041c0b6821f0536041c0e541a381fe0ac407f8017035e06f411d81a30362115c153829b03b619a434b80990ca2041c0b681b50d39076e22b82a70536084c083816d039719cc215867e835f0a6c16041a385360c2c122836682db115c16f81c0820f07ac1e440ff853603fc188884481ff121c10f8213046e005c24a408185460b94175406f80de020407f8349066e05a40e581070426111207fc16d00de0a6c07f83cb060505b604084eb035e01ba040c16d01020c5c123839b098a04fe1f18486810301bc0d1816d0536020409f8311090e005c1f1413f853601bc09f80ff069205a403884af0a06204a0d1c06f052e0a6c11e81db045203fc0d1834902d20402114c23d03b60a6c040816d0622) (ReplayFast.packedGroup 6 0x1b411c86990d12018401d80f3092a0364106817501c100ee1aa810b010600ea030c0bb011a03ac068849502ea083201dc3c503d6133c063827b00be01cc16d8079016612b423c84fb0bae173c2ea81510ece0a842cb803b06c20c4c16183e102760954089404983d6029c0958061014205f40c18125015601240c98071013e02d2086c1eb017606d42458089021a06c207ac6150045002611c80f48007002400141418922000a095c1db000502060408002825306dc001411f852a000a088c209000503060608002820709cc00140ff8206000a00cc019000503f60b5800281f7047c00140e581ca000a07bc111000503761da8002817f02fc00140d9900e000a06bc1630005034e40480028197070400140c3855a000a05dc159000502de3c78002816311cc00140a98f42000a023c0470005007e00f822a814f203c00140a588aa000a051c45b000502862088002812f0554001408588d6000a041c409000501f6205800280f7103400140778826000a03ac45f000501561528002804701ac2ed86130cd207dc17880750cd2000c05f867300aa0b9413a8023094101d617886690006203c104828303be0a040cf817d0306032c055804900e2029c0c980b701a601ec1b280dc80c3217c001405d84de000a00fc4010005001634682130cdd000e00180fd000a04e40af80050426000c33c4005810610a4035800505f6001407e8213003e020c21980cd06e2018424d809f02a50156091800a800b020c214800501fe001e003800a808302a405083b8807f09a40798562804f0844068400b80da19ea001c005010610c400140058016001409c80270282188a013c00b0842001607f80e3003e001433680d701fe038c0028083086207fa002c005003e090401381a105f2047400f801704ce10b421a807d02e5009e01f8005003e09043548267036a03a434184350ce6007c027805d030e0dcc044812b01460dfc0138040807f001400f8241007e005c0d080bb04ee02c201fc03f01e1009e04184270155001600280550016055a002c0fd00aa01d400f80d9000a009c0ce407580aa007c03b801f00aa005c109807480ef00fc3424075807e1a8a030c1df0afd015602a800b027203fc071812903fe133c1cb866d04060264419405581fe038c333403f84ee0b32005c129017a00fc0058406807f0154172801f023a078c01f804f050a162c0a482d4807f002c05e803f0d750156005800f8b9a0182005c11d0016009c17c801f05ca030c00b819d02ba07240d38213003e003c06183f5027e0f341d5400f849e025a005c11d00160404009817680170674041821f08661872001c0fd0006002c052801f01d1000e00580ff01c6007c3cb866d003e000a005c0ff01c6002c00f811d0cda003c342403f8866020a00fc129003d00c6136824509e100be03686c2803f00bc00f81670d05008e17c8069036a07ac011401f810605a402a8083005e03fc01884db0f7a16f408e877f003e00de17c81b503d606c415b848b040212c2018c02f017a07fc01f811c805f020c01b8683005e184c17385da805f020c219867300c203fc041801703d6013c334857f04b2048c017867b085200c201bc0ff00aa020c0a7800b089e10a410f8433023a084c05e829101f600dc0b0807702be03dc0664037899e16642e38597072a16f43bf8105102e1abc1e281bb00ea00dc12d80ad04a60b5c04283d482d30b9c35440f7809e0dc40f5849b04b200ac2bf405580aa1a0c07b816782ce03f607e86a882cf020c214819d06e60c9c03582f705f2089c14c40f780aa03dc30985db01fb0b9c04140f780aa0184052c0ff002e19a4091867b0416020a02ac083001610a408e805502c2020c109801f05f203dc052815e81ef09ec000829905dd01560058083043e084c2148533003e03fc04187bd0866053c10985bd089e033402a8035806a057a02ac0ff099e020c1c8831b00aa100c0fc80fc803f020c21480f6801705740b3811d01fe1734005801e82cf057408e80ff01ee005c00580f081ef02f407b408f843a023a053c09f014e0dfa0b0c06b0d51057e00b8696825b057c096861282bf087c0e587b6811f023c144415d8852020a047c243011d056e0f5821d051a05363f8806282931f440d9412d8396176a06cc0d9010504a6218808281ff03fc0414121886a19ca083c435019903fe21482f081870c541f240a585720b94052824b074e030c17982c905c50366218811c806b029401a40d785f6173413c86bb00060dcc02781d4817708dc3174027804e0a62041c083017a1b1a041c1670d3a19fc10f8082811f05a41474083802e18a203fc247043604a203bc2030b99018605e866c80af01a4028c42d0239007e10f862e8013002400f81bf076900fe0348025802e03c2011c48b036205341968024803706c4030814d065a075a009c013093e110c23c807f06020e2403486a90046122c126801b007e03c40f385c08037073400d80630092020a009c30100d201dc011805700fe01a41808077004609ec00980f10292014413e4083848608f4038407780fe115403b848d002501de02b80270b7d015e19382f90f09009e1b980ba802701fc03480130106015c17c84a3094a0bb407f8231017601dc0478049004e060a05dc04f030e0a2c16a408f81fe08c4047807702e2012404440578106))) (q (q (ReplayFast.packedGroup 5 0x1602a8354800301ac178800d000e00040048069023a1aa4002804904260482002c00501ee0dcc027818700170224057400984ee00c2000c2f101e2002407187b300120004002800700161aa410980cd0d2e03a400984350239004e17c81eb023e06d424580dd0035002e267800900020014003800b023a1aa410980c100da0dcc34b844d0d3208cc00280910936167a005c00705f207ac1e4801305321aa2004c2f100021a1400280e30cda19e41cb8669000e002440f85bd0b861dfc3f182190c26002c3398435006e0472005c0050cf2061c102800a80130014071866d03be0444004801d0d51002606086a880030bc40068009000e0054354801f01e20004083811c800309ec014800100460be40f5828d023e0374036809b01160924033812f024e017c1d5810b013a033c0c18213017500a600287ac803f001433c86690d0a19cc33584cf004610d408e82f903d6047c036867b066a007c2de875b0892032a00fc25103ea04f43bf81d9044a06e40c484530316074c00f85a4804700140ef8111003b012c0584015800e002411c86a9036a04740838239036a00a2006c2fb05e9002600386a906e6013c0448045030a025c0bf400785e2007400380150d5204740178669020e001c00286a9005e19a403686990d1a1a5c00a80d7001208ec1228689045a15ec08c800c8013001c00a80050d5200bc34b868d0cd201b434c80d7057e04740048061014604fa004c04f01ee035c34680050d2e040c00a837b001a15ec11681150fe6008c033804d03d202ec0048286801b013c15f83c5066a047440b85f703320ad400680b308da0e3c2c985950ec60b3c377805b035901861e2833509e601f41c4829d042900be09182130015003604981c508f60032004c0090491008e02f807101ce043a00ec0e30d16048c0174007800a01b40998165029600cc3f3400580d60bc4003800500c2008c036809b02c20a8c17280c300d206ac00e806f00f6034c0d9807c803b0ba40c680e50156025c00e406f810a028c1eb406180c2001c17d813280c305841ac8203000f0bc4002801502c2001c15182e5004609dc04083a700de037c06281c6800f00140038015023a058405f8213009100760c881c302f90016178806b000a0072011c2a3016e03ec12f80d701460baa00ec02305f603c400e80f50046084c08e80bf009310d4348401d81ea031c13d802304260a4402e8049003a09d4172810c803b008c1098049017e1a4402e81eb099e09ec00e8599072a16f42e3877f0b2e041403686990d5e0f14084831d037600ee0d882230159007605d809f017e1a4402e80a70256125c13d81f1003a) (ReplayFast.packedGroup 4 0x61c001800a801304b4000842d023a001c00486a88027001c000812900a1001e0098025000d004e0038017000e02fc0028395002a001c00e86690d321a5c04c85610026051425c811d03f607ac228401d8002001400380c1009e005400e8013023a07840f5821d011e01940a6806303621fe403f8234803b084c0994015800e0004027836b085a04740f580dd0fa202240c2400781b600140068007028e1aa400a8625003700cc0e54015872a04d410f80950cf603b40e54007800a003435481fd000e004c08e81eb002a176431281cb072a09ec267881f0d5e0f142de855d03761dfc08b81370076042200ac21f0cf6168c0e54013885a0002006c4cb0d510016002800d000201441b98299064e0be413581d0801b0014354800103960144004c0010202122417c81eb014a00f2002c005002e001400480f1002e00040288001009e07ac0ad81830fa203740198013042602ec0068180802719ec1bf800d86d60222004c00903fa00d2004c0bf07b5001606d80050d52002410f85a90395002600286a90012184c33581cb01aa171c2cb85c30fc616f440b80c90fb10026354825d0472072c0e7844104c500160a380fd00aa002410f8041000a000401f842d01b20472004c0fd00aa184c0c7800504d203cc24380d90bc20472003c1110151)) (q (ReplayFast.packedGroup 3 0x4e05e800f023a000c00480190706010c06e843903290036006800300121b34007801b00a5003e0018260801b002c0018138801702f40018001001202fc31040098006003a003c05d0239000e0008003000e005c2178172800f1aa40038001000610bc06640078002000c13e4005805602ba001c005002e0014000842d023a00040018075010d0016000800300ae04b4000842d0006001400680070d520024005862d0a2a01d40a0817902de07ac14f400b812a04d4210839301d9001e0008003048a001c0284009835219ea003c11b0005001600080550006014403a807c8007002400980170002001c1b98005009e) (q (ReplayFast.packedGroup 2 0xc007805306b2001405c80070016047403a8069017a19b40f784ef01fe004421786bb009e07b400680f90fae01c4077827102620e040a1400d8006009c004400b817a0004004811d001a01640074005817a000c00580010012004c08e800f00a600641ac8211070600e4002802d01ba008402384a700ed) (ReplayFast.packedGroup 0 0x1085a003c0e580010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475915 : (runProg 6 (evenMask 217) (s2475915,get4 s2475915 0) p2475915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h58 h59 h60 h64 h80 h84 h90 h92 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475915 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u28 Z1344 28),Z2541,Z3926⟩,⟨(R Z386 u80 80),Z1636,Z2829,(R Z4029 u90 90)⟩,⟨Z695,(R u101 Z1939 101),(R (R Z3236 u59 59) u64 64),Z4121⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R u101 Z2304 101),Z3713,(R (R (R u84 Z1021 84) u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z64 65),(R u60 (R u28 Z1413 28) 60),(R u123 Z2637 123),Z3950⟩,⟨Z473,Z1735,Z2894,Z4046⟩,⟨(R u7 Z723 7),Z2034,Z3321,Z4141⟩,⟨(R Z1100 u30 30),Z2362,Z3806,(R Z1100 u30 30)⟩⟩,⟨⟨(R u84 Z179 84),Z1540,Z2722,Z3969⟩,⟨Z529,Z1819,(R u123 (R u121 Z3036 121) 123),Z4070⟩,⟨(R u65 Z840 65),(R (R Z2138 u44 44) u58 58),Z3488,Z4163⟩,⟨(R u71 Z1163 71),Z2382,Z3875,(R u71 Z1163 71)⟩⟩,⟨⟨(R Z298 u69 69),Z1582,Z2791,Z4007⟩,⟨(R Z621 u5 5),(R u101 Z1895 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4093⟩,⟨(R Z915 u90 90),(R (R Z2195 u44 44) u59 59),Z3633,(R Z915 u90 90)⟩,⟨(R u84 Z1220 84),(R (R Z2460 u44 44) u64 64),Z3902,(R u84 Z1220 84)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u123 Z1385 123),Z2586,Z3932⟩,⟨(R u65 Z415 65),(R (R Z1655 u80 80) u92 92),Z2837,Z4034⟩,⟨(R Z699 u80 80),(R u37 (R u7 Z1971 7) 37),Z3293,Z4125⟩,⟨Z1028,Z2329,Z3719,Z1028⟩⟩,⟨⟨(R u65 Z68 65),Z1475,(R u60 (R u52 Z2649 52) 60),Z3954⟩,⟨Z484,Z1754,(R Z2906 u116 116),Z4053⟩,⟨(R u71 Z746 71),Z2055,Z3339,Z4146⟩,⟨Z1119,Z2368,Z3825,Z1119⟩⟩,⟨⟨(R u84 Z184 84),(R Z1547 u90 90),Z2753,Z3973⟩,⟨Z547,Z1857,(R u123 (R u121 Z3040 121) 123),Z4074⟩,⟨Z864,Z2154,Z3563,Z864⟩,⟨(R u71 Z1172 71),Z2409,Z3879,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1586,Z2795,(R Z4017 u90 90)⟩,⟨Z631,(R u101 Z1901 101),Z3200,Z4102⟩,⟨(R u84 Z947 84),Z2256,Z3651,(R u84 Z947 84)⟩,⟨(R u84 Z1225 84),Z2473,Z3906,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u28 Z1397 28),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3941⟩,⟨Z440,(R u37 (R u1 Z1666 1) 37),Z2855,Z4038⟩,⟨(R Z704 u80 80),(R u101 (R u71 Z1997 71) 101),Z3300,Z4132⟩,⟨Z1054,Z2341,Z3758,Z1054⟩⟩,⟨⟨Z87,(R Z1497 u125 125),(R u60 (R u52 Z2658 52) 60),Z3959⟩,⟨(R Z492 u90 90),Z1761,(R Z2910 u116 116),Z4060⟩,⟨(R Z754 u80 80),Z2060,Z3385,Z4151⟩,⟨Z1125,Z2372,Z3835,Z1125⟩⟩,⟨⟨Z189,Z1566,Z2773,Z3978⟩,⟨(R (R Z593 u80 80) u92 92),(R Z1868 u116 116),(R u57 Z3112 57),Z4080⟩,⟨(R Z887 u20 20),(R (R Z2166 u105 105) u122 122),Z3579,(R Z887 u20 20)⟩,⟨Z1186,Z2415,Z3883,Z1186⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1591,Z2799,(R Z4021 u90 90)⟩,⟨Z638,(R u37 Z1913 37),(R (R Z3207 u122 122) u125 125),Z4107⟩,⟨Z969,Z2264,Z3668,Z969⟩,⟨(R u57 Z1239 57),(R Z2483 u80 80),Z3914,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u60 (R u28 Z1404 28) 60),(R u52 Z2597 52),Z3945⟩,⟨Z459,(R u101 (R u65 Z1692 65) 101),(R u52 Z2865 52),Z4042⟩,⟨(R u7 Z714 7),Z2025,Z3310,Z4136⟩,⟨(R Z1072 u69 69),Z2356,Z3763,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1529,(R u37 Z2703 37),Z3965⟩,⟨Z522,Z1799,(R u57 Z2925 57),Z4066⟩,⟨Z774,(R u57 Z2074 57),Z3430,Z4157⟩,⟨(R u7 Z1145 7),Z2378,Z3866,(R u7 Z1145 7)⟩⟩,⟨⟨Z287,Z1572,Z2783,Z4001⟩,⟨(R (R Z598 u80 80) u92 92),(R u101 Z1889 101),(R u57 Z3124 57),Z4086⟩,⟨(R u84 Z902 84),Z2170,Z3610,(R u84 Z902 84)⟩,⟨(R u84 Z1213 84),Z2434,Z3895,(R u84 Z1213 84)⟩⟩,⟨⟨(R u71 Z364 71),Z1605,Z2806,(R Z4025 u90 90)⟩,⟨Z652,(R u101 Z1935 101),Z3226,Z4112⟩,⟨(R u84 Z1008 84),(R Z2273 u124 124),Z3701,(R u84 Z1008 84)⟩,⟨(R u28 Z1291 28),(R Z2487 u80 80),Z3920,(R u28 Z1291 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u28 Z1347 28),(R u52 Z2544 52),Z3928⟩,⟨Z387,Z1641,Z2833,(R Z4030 u90 90)⟩,⟨Z696,(R u101 Z1940 101),Z3257,Z4122⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R u101 Z2311 101),Z3715,(R (R (R u84 Z1022 84) u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z65 65),Z1447,Z2639,Z3951⟩,⟨Z477,Z1750,Z2899,Z4048⟩,⟨(R u7 Z725 7),Z2049,Z3328,Z4142⟩,⟨Z1104,Z2365,Z3816,Z1104⟩⟩,⟨⟨(R u84 Z181 84),Z1541,(R u101 Z2729 101),Z3970⟩,⟨Z531,(R u52 Z1824 52),(R u123 (R u121 Z3037 121) 123),Z4071⟩,⟨(R u65 Z843 65),(R (R Z2140 u44 44) u58 58),Z3506,Z4164⟩,⟨(R u71 Z1165 71),Z2385,Z3876,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1583,Z2792,Z4012⟩,⟨Z626,(R u101 Z1896 101),(R (R Z3183 u30 30) u58 58),Z4094⟩,⟨Z917,Z2214,Z3642,Z917⟩,⟨(R u84 Z1221 84),Z2462,(R Z3903 u90 90),(R u84 Z1221 84)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u123 Z1387 123),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3936⟩,⟨(R u65 Z418 65),(R Z1656 u80 80),Z2839,Z4035⟩,⟨(R Z700 u80 80),(R u37 (R u7 Z1973 7) 37),Z3294,Z4128⟩,⟨Z1032,Z2330,Z3722,Z1032⟩⟩,⟨⟨(R u65 Z69 65),Z1487,(R u52 Z2650 52),Z3955⟩,⟨(R Z489 u90 90),Z1755,(R Z2907 u116 116),Z4055⟩,⟨(R u71 Z748 71),Z2056,Z3341,Z4147⟩,⟨Z1122,Z2369,Z3827,Z1122⟩⟩,⟨⟨Z185,(R Z1551 u90 90),Z2762,Z3974⟩,⟨Z574,(R Z1865 u116 116),(R u123 (R u121 Z3041 121) 123),Z4075⟩,⟨Z869,Z2156,Z3566,Z869⟩,⟨(R u71 Z1174 71),Z2411,Z3880,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z327 71),Z1588,Z2796,(R Z4018 u90 90)⟩,⟨Z632,(R u101 (R Z1904 u69 69) 101),Z3204,Z4103⟩,⟨(R u84 Z948 84),Z2258,Z3661,(R u84 Z948 84)⟩,⟨(R u84 Z1226 84),Z2475,Z3908,(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u60 (R u28 Z1398 28) 60),(R (R Z2593 u116 116) u122 122),(R Z3942 u90 90)⟩,⟨Z450,(R u37 (R u1 Z1672 1) 37),Z2856,Z4039⟩,⟨(R u7 Z707 7),(R u101 (R u71 Z1999 71) 101),Z3304,Z4133⟩,⟨Z1056,Z2342,Z3759,Z1056⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1498 u89 89) u125 125),(R u60 (R u52 Z2661 52) 60),(R Z3962 u90 90)⟩,⟨Z493,Z1763,(R Z2911 u116 116),Z4061⟩,⟨Z762,Z2061,Z3386,Z4152⟩,⟨Z1126,Z2373,Z3840,Z1126⟩⟩,⟨⟨Z247,Z1568,Z2776,Z3979⟩,⟨(R (R Z595 u80 80) u92 92),(R Z1869 u116 116),(R u57 Z3116 57),Z4082⟩,⟨(R u84 Z891 84),(R (R Z2167 u105 105) u122 122),Z3589,(R u84 Z891 84)⟩,⟨Z1198,Z2418,Z3884,Z1198⟩⟩,⟨⟨Z334,Z1597,Z2800,(R Z4022 u90 90)⟩,⟨Z641,(R u101 Z1932 101),(R (R Z3209 u122 122) u125 125),Z4108⟩,⟨(R u84 Z997 84),Z2267,Z3670,(R u84 Z997 84)⟩,⟨(R u57 Z1242 57),(R Z2484 u80 80),Z3916,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u28 Z1406 28),(R u52 Z2600 52),Z3947⟩,⟨Z460,(R u101 (R u65 Z1698 65) 101),(R Z2883 u64 64),Z4043⟩,⟨(R u7 Z716 7),Z2026,(R Z3311 u124 124),Z4138⟩,⟨(R Z1073 u69 69),Z2358,Z3767,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1530,(R u37 Z2710 37),Z3966⟩,⟨Z523,Z1813,(R u57 Z2926 57),Z4067⟩,⟨Z779,Z2086,Z3443,Z4158⟩,⟨(R u7 Z1149 7),Z2379,Z3868,(R u7 Z1149 7)⟩⟩,⟨⟨Z290,Z1574,Z2784,Z4002⟩,⟨Z599,(R u101 Z1890 101),Z3158,Z4088⟩,⟨(R u84 Z903 84),(R (R Z2191 u44 44) u59 59),Z3613,(R u84 Z903 84)⟩,⟨(R u84 Z1215 84),Z2435,Z3896,(R u84 Z1215 84)⟩⟩,⟨⟨(R u71 Z366 71),Z1606,Z2808,(R Z4026 u90 90)⟩,⟨Z685,(R u101 Z1936 101),(R (R Z3232 u59 59) u64 64),Z4113⟩,⟨(R (R u84 Z1017 84) u92 92),Z2276,Z3707,(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z1313 u30 30) u58 58),(R u57 Z2490 57),Z3921,(R (R Z1313 u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1367 u59 59),(R u52 Z2557 52),Z3929⟩,⟨(R u1 Z389 1),Z1647,Z2834,(R Z4032 u90 90)⟩,⟨Z697,(R u101 Z1941 101),(R Z3261 u125 125),Z4123⟩,⟨Z1023,(R u101 Z2317 101),Z3716,Z1023⟩⟩,⟨⟨(R u65 Z66 65),(R Z1469 u30 30),(R (R Z2643 u113 113) u116 116),Z3952⟩,⟨Z479,Z1752,Z2900,Z4049⟩,⟨(R u71 Z742 71),Z2051,Z3333,Z4143⟩,⟨Z1105,Z2366,Z3820,Z1105⟩⟩,⟨⟨Z182,Z1542,(R u101 Z2742 101),Z3971⟩,⟨Z545,Z1851,(R u123 (R u121 Z3038 121) 123),Z4072⟩,⟨(R u65 Z849 65),(R (R Z2141 u44 44) u58 58),Z3519,Z4167⟩,⟨(R u71 Z1167 71),Z2388,Z3877,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z319 71),Z1584,Z2793,Z4013⟩,⟨Z628,(R u101 Z1898 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4096⟩,⟨(R Z940 u20 20),Z2253,Z3644,(R Z940 u20 20)⟩,⟨Z1222,Z2463,(R Z3904 u90 90),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1388 u89 89) u92 92),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3938⟩,⟨(R u65 Z424 65),(R (R Z1657 u80 80) u92 92),Z2841,Z4036⟩,⟨(R Z701 u80 80),(R u37 (R u7 Z1974 7) 37),Z3298,Z4129⟩,⟨(R Z1046 u5 5),Z2332,Z3733,(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1495 u89 89) u125 125),(R u60 (R u52 Z2652 52) 60),Z3956⟩,⟨(R Z490 u90 90),Z1758,(R Z2908 u116 116),Z4056⟩,⟨(R u71 Z749 71),Z2057,Z3382,Z4148⟩,⟨Z1123,Z2370,Z3830,Z1123⟩⟩,⟨⟨(R u84 Z186 84),Z1553,Z2768,Z3975⟩,⟨Z581,Z1866,(R (R u123 Z3050 123) u124 124),Z4077⟩,⟨Z881,Z2161,Z3569,Z881⟩,⟨(R u71 Z1175 71),Z2412,Z3881,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z328 71),Z1589,Z2797,(R Z4019 u90 90)⟩,⟨Z635,Z1905,(R (R Z3205 u122 122) u125 125),Z4104⟩,⟨(R u84 Z950 84),Z2260,Z3663,(R u84 Z950 84)⟩,⟨(R u84 Z1227 84),Z2478,Z3909,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u28 Z1400 28),Z2594,Z3943⟩,⟨Z452,(R u37 (R u1 Z1677 1) 37),Z2858,Z4040⟩,⟨(R u7 Z710 7),(R u101 (R u71 Z2000 71) 101),Z3305,Z4134⟩,⟨Z1058,Z2345,Z3760,Z1058⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1499 u89 89) u125 125),(R u60 (R u52 Z2664 52) 60),Z3963⟩,⟨Z514,Z1765,(R u57 Z2923 57),Z4064⟩,⟨Z771,(R u57 Z2067 57),Z3390,Z4153⟩,⟨Z1128,Z2375,Z3854,Z1128⟩⟩,⟨⟨Z284,Z1569,Z2780,(R Z3999 u90 90)⟩,⟨(R Z596 u92 92),(R Z1870 u116 116),(R u57 Z3117 57),Z4083⟩,⟨(R u84 Z894 84),(R (R Z2168 u105 105) u122 122),Z3591,(R u84 Z894 84)⟩,⟨(R u84 Z1209 84),Z2429,Z3885,(R u84 Z1209 84)⟩⟩,⟨⟨(R u7 Z343 7),Z1598,Z2803,(R Z4023 u90 90)⟩,⟨Z644,(R u101 Z1933 101),(R Z3210 u122 122),Z4109⟩,⟨(R u84 Z999 84),(R Z2270 u124 124),Z3689,(R u84 Z999 84)⟩,⟨(R u57 Z1248 57),(R Z2485 u80 80),Z3918,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 (R u28 Z1407 28) 60),Z2606,Z3948⟩,⟨Z467,Z1712,Z2888,Z4044⟩,⟨(R u7 Z720 7),Z2029,(R Z3312 u124 124),Z4139⟩,⟨(R Z1075 u69 69),Z2359,Z3778,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1534,(R u37 Z2712 37),Z3967⟩,⟨Z525,Z1817,(R u57 Z2928 57),Z4068⟩,⟨(R u1 Z817 1),Z2117,Z3449,Z4160⟩,⟨(R u71 Z1158 71),Z2380,Z3873,(R u71 Z1158 71)⟩⟩,⟨⟨(R Z295 u69 69),Z1580,Z2786,Z4004⟩,⟨Z602,(R u101 Z1891 101),(R (R Z3179 u58 58) u64 64),Z4090⟩,⟨(R u84 Z906 84),(R (R Z2193 u44 44) u59 59),Z3620,(R u84 Z906 84)⟩,⟨Z1217,(R (R Z2456 u44 44) u64 64),Z3898,Z1217⟩⟩,⟨⟨(R u71 Z367 71),(R u28 Z1612 28),Z2811,(R Z4027 u90 90)⟩,⟨Z687,(R u101 Z1937 101),(R (R Z3233 u59 59) u64 64),Z4119⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R u37 Z2291 37),Z3708,(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1341,(R u57 Z2493 57),Z3922,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1384,(R Z2566 u58 58),Z3930⟩,⟨(R u1 Z398 1),(R (R Z1653 u80 80) u92 92),Z2836,(R Z4033 u90 90)⟩,⟨Z698,(R u37 (R u7 Z1962 7) 37),Z3292,Z4124⟩,⟨Z1025,(R (R Z2325 u105 105) u125 125),Z3718,Z1025⟩⟩,⟨⟨(R u65 Z67 65),(R Z1470 u30 30),(R u52 Z2648 52),Z3953⟩,⟨Z481,Z1753,Z2901,Z4050⟩,⟨(R u71 Z745 71),Z2054,Z3337,Z4145⟩,⟨Z1116,Z2367,Z3823,Z1116⟩⟩,⟨⟨(R u84 Z183 84),Z1546,(R (R Z2748 u113 113) u125 125),Z3972⟩,⟨Z546,Z1855,(R u123 (R u121 Z3039 121) 123),Z4073⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2143 u44 44) u58 58),Z3534,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1169 71),Z2392,Z3878,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1585,Z2794,Z4016⟩,⟨Z629,(R u101 Z1899 101),Z3199,Z4100⟩,⟨(R u84 Z945 84),Z2254,Z3645,(R u84 Z945 84)⟩,⟨Z1223,Z2472,Z3905,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u28 Z1395 28),(R (R Z2590 u113 113) u116 116),Z3939⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1658 u80 80) u92 92),Z2843,Z4037⟩,⟨(R Z702 u80 80),(R u101 (R u71 Z1988 71) 101),Z3299,Z4130⟩,⟨Z1051,Z2340,Z3756,Z1051⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1496 u89 89) u125 125),(R u60 (R u52 Z2655 52) 60),Z3958⟩,⟨(R Z491 u90 90),Z1760,Z2909,Z4057⟩,⟨(R u71 Z751 71),Z2059,Z3384,Z4149⟩,⟨Z1124,Z2371,Z3833,Z1124⟩⟩,⟨⟨(R u84 Z187 84),Z1560,Z2771,Z3976⟩,⟨Z587,(R Z1867 u116 116),(R u57 Z3106 57),Z4078⟩,⟨Z882,(R (R Z2164 u105 105) u122 122),Z3570,Z882⟩,⟨Z1182,Z2414,Z3882,Z1182⟩⟩,⟨⟨(R u71 Z330 71),Z1590,Z2798,(R Z4020 u90 90)⟩,⟨Z637,(R u37 Z1906 37),(R (R Z3206 u122 122) u125 125),Z4106⟩,⟨(R u84 Z952 84),Z2262,Z3665,(R u84 Z952 84)⟩,⟨Z1228,Z2482,Z3910,Z1228⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u60 (R u28 Z1401 28) 60),(R u52 Z2595 52),Z3944⟩,⟨Z453,(R u37 (R u1 Z1678 1) 37),Z2859,Z4041⟩,⟨(R u7 Z713 7),Z2011,Z3306,Z4135⟩,⟨(R Z1070 u69 69),Z2348,Z3762,(R Z1070 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1528,Z2700,Z3964⟩,⟨Z520,Z1788,(R u57 Z2924 57),Z4065⟩,⟨Z773,(R u57 Z2070 57),Z3425,Z4154⟩,⟨Z1129,Z2376,Z3861,Z1129⟩⟩,⟨⟨Z285,Z1571,Z2781,Z4000⟩,⟨(R (R Z597 u80 80) u92 92),(R u37 (R Z1888 u5 5) 37),(R u57 Z3118 57),Z4084⟩,⟨Z897,(R Z2169 u122 122),Z3596,Z897⟩,⟨Z1210,Z2430,Z3886,Z1210⟩⟩,⟨⟨(R u71 Z361 71),Z1603,Z2804,(R Z4024 u90 90)⟩,⟨(R Z651 u69 69),(R u101 Z1934 101),Z3211,Z4110⟩,⟨(R u84 Z1002 84),(R Z2272 u124 124),Z3690,(R u84 Z1002 84)⟩,⟨(R u57 Z1253 57),(R Z2486 u80 80),Z3919,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 (R u28 Z1410 28) 60),(R Z2620 u59 59),Z3949⟩,⟨Z470,Z1726,Z2889,Z4045⟩,⟨(R u7 Z722 7),Z2031,Z3317,Z4140⟩,⟨Z1076,Z2361,Z3789,Z1076⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1536,(R u37 Z2716 37),Z3968⟩,⟨Z526,Z1818,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4069⟩,⟨(R u1 Z823 1),Z2126,Z3475,Z4161⟩,⟨(R u71 Z1161 71),Z2381,Z3874,(R u71 Z1161 71)⟩⟩,⟨⟨(R Z296 u69 69),Z1581,Z2790,Z4006⟩,⟨Z609,(R u101 Z1892 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4092⟩,⟨Z909,(R (R Z2194 u44 44) u59 59),Z3632,Z909⟩,⟨(R u84 Z1219 84),(R (R Z2458 u44 44) u64 64),Z3901,(R u84 Z1219 84)⟩⟩,⟨⟨(R u71 Z370 71),Z1634,Z2815,(R Z4028 u90 90)⟩,⟨Z688,(R u101 Z1938 101),(R (R Z3234 u59 59) u64 64),Z4120⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z2299,Z3710,(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u28 Z1342 28),Z2511,Z3924,(R u28 Z1342 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475915 ok2475915)
