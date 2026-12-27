import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2442044 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106114751783085) (lf 140202833862815) (lf 3539321)) (node (lf 14161191059) (lf 106115557187757) (lf 59930565189677) (lf 136349911810076)) (node (lf 121508719730837) (lf 127008023060679) (lf 991297) (lf 126456320278586)) (node (lf 125906229436549) (lf 103367511432038939215052822) (lf 3473729) (lf 138555109113976))) (node (node (lf 11074183301) (lf 169328347856932) (lf 15504007331) (lf 12483354682)) (node (lf 117108257235091) (lf 9298023808193998979228) (lf 140203773452463) (lf 138549740404776)) (node (lf 14966579351) (lf 8560262138234951729288) (lf 3227913) (lf 14227767363)) (node (lf 1384489) (lf 66526426767385) (lf 3162443) (lf 1384489))) (node (node (lf 40134926082057) (lf 12953510069) (lf 1062977070778040484) (lf 2080775)) (node (lf 118208171548823) (lf 7084410014100092207262) (lf 679987) (lf 102266661453876)) (node (lf 123708011454617) (lf 5436416017) (lf 3424537) (lf 14227767375)) (node (lf 95669055742114) (lf 136904298930377) (lf 3244381) (lf 95669055742114))) (node (node (lf 1433745) (lf 16711491737) (lf 136904835916005) (lf 126454038577176)) (node (lf 7969714099905612644488) (lf 55530236715013) (lf 2072701) (lf 14228570196)) (node (lf 29140078370853) (lf 12544200349672429731860) (lf 3391789) (lf 126458199326806)) (node (lf 12819243183) (lf 1567320846287601692) (lf 3285391) (lf 12819243183)))) (node (node (node (lf 1204359) (lf 3557187619) (lf 1013431976714764448) (lf 3441021)) (node (lf 29138736029715) (lf 139100906021037) (lf 7315497005) (lf 12215189544)) (node (lf 2214846487) (lf 1646665) (lf 3227907) (lf 12885450816)) (node (lf 8412526040113556504708) (lf 999917878962077846) (lf 3178821) (lf 8412526040113556504708))) (node (node (lf 188423) (lf 169328347742228) (lf 1603340847750594628) (lf 647175)) (node (lf 117108257235077) (lf 106115691405487) (lf 7449976913) (lf 102266124582956)) (node (lf 18143888220177) (lf 5436448837) (lf 3244301) (lf 16643981379)) (node (lf 1333091880732491784) (lf 136903762043093) (lf 3342667) (lf 1333091880732491784))) (node (node (lf 1155085) (lf 12953510057) (lf 13208400242012121219142) (lf 94568200896536)) (node (lf 7895918115861830975622) (lf 1441187619047604256) (lf 1728691) (lf 116560312827956)) (node (lf 11208532131) (lf 1728595) (lf 3277083) (lf 16643981391)) (node (lf 11068532859376786292748) (lf 9150562459341049888920) (lf 3318163) (lf 11068532859376786292748))) (node (node (lf 1187857) (lf 1116992775226982552) (lf 136904835915945) (lf 92369446043676)) (node (lf 1270031589472165906) (lf 97926681079912863791333380) (lf 16980476092) (lf 15436529766)) (node (lf 55528894308389) (lf 121510330785989) (lf 3375413) (lf 15302656100)) (node (lf 16040452263) (lf 16980353237) (lf 3482023) (lf 16040452263)))) (node (node (node (lf 872488965) (lf 12148170899) (lf 1859683) (lf 10201653272)) (node (lf 29139004497941) (lf 139101174472877) (lf 139104127590573) (lf 109962437656616)) (node (lf 6375596055) (lf 12101460469257547055112) (lf 3350935) (lf 117660629778496)) (node (lf 56628003282983) (lf 66526426882133) (lf 3211591) (lf 56628003282983))) (node (node (lf 1368199) (lf 846776247694688404) (lf 1603340847750348836) (lf 14362402902)) (node (lf 117110136283269) (lf 140200686117039) (lf 974947) (lf 117659287601196)) (node (lf 123705863954589) (lf 7315628109) (lf 3244303) (lf 116561655005256)) (node (lf 1400875) (lf 136903762043081) (lf 3473749) (lf 1400875))) (node (node (lf 9887797112474236461060) (lf 16711606441) (lf 13208400242012120989734) (lf 105563317338136)) (node (lf 18143619768329) (lf 581699) (lf 7986798679) (lf 136351522422836)) (node (lf 15235080355) (lf 14430150867) (lf 3227943) (lf 15034122324)) (node (lf 130304812884133) (lf 1826971) (lf 3457381) (lf 130304812884133))) (node (node (lf 5435957257) (lf 11585104751532957909034) (lf 128108474212521) (lf 102265050841116)) (node (lf 837756402579759250) (lf 125907571875973) (lf 139104060407996) (lf 105565599039546)) (node (lf 55528894275589) (lf 990910679573217428) (lf 3506485) (lf 2080992)) (node (lf 4362477615) (lf 139103322218653) (lf 3252619) (lf 4362477615)))) (node (node (node (lf 4630618117) (lf 12550824099) (lf 7181492323) (lf 12080701492)) (node (lf 46732801155093) (lf 139100905971869) (lf 7449960495) (lf 15033761832)) (node (lf 14966595743) (lf 119310502125765) (lf 3514795) (lf 136352327729216)) (node (lf 127005875298467) (lf 66526426882073) (lf 3424585) (lf 127005875298467))) (node (node (lf 40134925950981) (lf 12819292327) (lf 130307497681061) (lf 16643981319)) (node (lf 47830433718291) (lf 140200551866543) (lf 1007699) (lf 136350985551916)) (node (lf 106113677893777) (lf 778319) (lf 3490067) (lf 126457259802696)) (node (lf 58827831877675) (lf 123709622493337) (lf 3408215) (lf 58827831877675))) (node (node (lf 385041) (lf 16711590041) (lf 131407143526567) (lf 116558433779736)) (node (lf 10330573011789929414664) (lf 46734412161093) (lf 16712016089) (lf 12886392896)) (node (lf 29139809902627) (lf 14430134419) (lf 3424553) (lf 138552693194836)) (node (lf 4228243499) (lf 68725718556749) (lf 3408231) (lf 4228243499))) (node (node (lf 82814444134824463330082835) (lf 855787295844221098) (lf 7181459499) (lf 116558702215196)) (node (lf 10478164982626875768844) (lf 1630279) (lf 17114579134) (lf 116560715481146)) (node (lf 125906229436579) (lf 1761367) (lf 3350935) (lf 17047519332)) (node (lf 4362477613) (lf 15101321431) (lf 3424633) (lf 4362477613))))) (node (node (node (node (lf 1106053) (lf 106114751766673) (lf 17114587351) (lf 3187075)) (node (lf 10403111059) (lf 106115557187741) (lf 8389501029) (lf 17046929436)) (node (lf 8117414157133615939732) (lf 117661167575174) (lf 3162371) (lf 136351925076026)) (node (lf 6641602578041397330052) (lf 999917878962176198) (lf 3506497) (lf 17047683192))) (node (node (lf 13221666949) (lf 169328347856916) (lf 126459139874978) (lf 12885426183)) (node (lf 117108525670547) (lf 1564735) (lf 16040902830) (lf 17047027752)) (node (lf 1318945) (lf 8560262142083443753096) (lf 3293449) (lf 14362001475)) (node (lf 1333091880732508196) (lf 12691900403601495457864) (lf 3195211) (lf 1333091880732508196))) (node (node (lf 79791760533807327459983364) (lf 12282405033) (lf 1044961022799544484) (lf 2080903)) (node (lf 118209782161559) (lf 1581121) (lf 13651140118577370775602) (lf 105565196386356)) (node (lf 123708011454609) (lf 12396576851988690042896) (lf 3473689) (lf 14362001487)) (node (lf 102266259734699) (lf 123709622395033) (lf 3277149) (lf 102266259734699))) (node (node (lf 1302663) (lf 864791196094234776) (lf 128108608659657) (lf 136349643374616)) (node (lf 1269787) (lf 55531042086981) (lf 1711436586065690716) (lf 14362787926)) (node (lf 24741763391493) (lf 12544182333624451366932) (lf 3440941) (lf 136353804124246)) (node (lf 11745452199) (lf 15101305045) (lf 3342703) (lf 11745452199)))) (node (node (node (lf 1335431) (lf 3557187603) (lf 1013431976714698912) (lf 3473789)) (node (lf 46730922074131) (lf 139100906021021) (lf 68726792429645) (lf 102265856147496)) (node (lf 4228128799) (lf 40136939708425) (lf 3252619) (lf 109964048269376)) (node (lf 8412526040113757855876) (lf 999917328870719638) (lf 3195205) (lf 8412526040113757855876))) (node (node (lf 319495) (lf 99517816152213) (lf 1603340847750594596) (lf 14227767303)) (node (lf 117110136316053) (lf 106115691405471) (lf 892977) (lf 105564659515436)) (node (lf 35736342732825) (lf 6241755205) (lf 3326221) (lf 16912449603)) (node (lf 11342766245) (lf 123709622509769) (lf 3211601) (lf 11342766245))) (node (node (lf 24740957921293) (lf 12953510041) (lf 13208400242012121219110) (lf 98966247473176)) (node (lf 7896026205551422750854) (lf 12953575613) (lf 15168323762) (lf 117659824472116)) (node (lf 12013838499) (lf 5839167571) (lf 3490077) (lf 16912449615)) (node (lf 11068532859376786243596) (lf 1827037) (lf 3514795) (lf 11068532859376786243596))) (node (node (lf 1140957193) (lf 1116998272919339160) (lf 128108608430249) (lf 94568469331996)) (node (lf 102815008792731) (lf 97926681115943859833552900) (lf 16980345020) (lf 16644489336)) (node (lf 55528088969221) (lf 121510330785941) (lf 3391797) (lf 15436873830)) (node (lf 16040583343) (lf 16980353181) (lf 3539313) (lf 16040583343)))) (node (node (node (lf 2483101701) (lf 12550856883) (lf 6913040483) (lf 10470088732)) (node (lf 46731190542357) (lf 139101174472861) (lf 15906668716) (lf 11274936360)) (node (lf 6375858207) (lf 12101460473106039095304) (lf 3416479) (lf 15033958464)) (node (lf 10846892702916925472774) (lf 48934106603545) (lf 3227975) (lf 10846892702916925472774))) (node (node (lf 1630343) (lf 12819292339) (lf 128108474425541) (lf 1835015)) (node (lf 6641530511650192507012) (lf 140200686117023) (lf 974931) (lf 15033794604)) (node (lf 123705863954585) (lf 6241755149) (lf 3260687) (lf 117661166649416)) (node (lf 32438747504683) (lf 136903762043033) (lf 3490133) (lf 32438747504683))) (node (node (lf 9887797121270329483268) (lf 16711606425) (lf 131407277777123) (lf 10201096216)) (node (lf 48930482233353) (lf 680003) (lf 1684412239321022550) (lf 138550545711156)) (node (lf 12013887651) (lf 1745107) (lf 3309863) (lf 125358553464916)) (node (lf 1433647) (lf 1728667) (lf 3506533) (lf 1433647))) (node (node (lf 14026940557) (lf 11585104751532957909018) (lf 136904835670185) (lf 105563585773596)) (node (lf 1286173) (lf 125908377182341) (lf 140203773386943) (lf 12482797626)) (node (lf 125905424130211) (lf 972894631594852500) (lf 3522869) (lf 126459138850916)) (node (lf 35737416605737) (lf 139103053717661) (lf 3342711) (lf 35737416605737)))) (node (node (node (lf 4630683653) (lf 12550824083) (lf 6913024035) (lf 1490951)) (node (lf 29139004465157) (lf 139100905906333) (lf 7449927727) (lf 125355600674856)) (node (lf 10671579287) (lf 128107132035271) (lf 3547567) (lf 138551351017536)) (node (lf 127005875364007) (lf 66526426865737) (lf 3457353) (lf 127005875364007))) (node (node (lf 22541666230281) (lf 12819292311) (lf 130307766132933) (lf 16644104312)) (node (lf 47830836387863) (lf 140200551866527) (lf 1007667) (lf 138550008840236)) (node (lf 123705863938193) (lf 909391) (lf 3277079) (lf 136352864600136)) (node (lf 58827831894059) (lf 136903762026697) (lf 3490135) (lf 58827831894059))) (node (node (lf 9961593105864873607174) (lf 12953395353) (lf 1071984270166999238) (lf 117657945423896)) (node (lf 10330573015638421454856) (lf 55530505183301) (lf 16712007896) (lf 1491011)) (node (lf 55528088969251) (lf 1728659) (lf 3457321) (lf 17047388244)) (node (lf 4228243495) (lf 51132995575837) (lf 3539303) (lf 4228243495))) (node (node (lf 10134659219) (lf 855787295844221082) (lf 109412288176133265261609002) (lf 117658213859356)) (node (lf 103914654638235) (lf 56630687899719) (lf 1024121) (lf 117660227125306)) (node (lf 125905692598437) (lf 103367511432038939215151174) (lf 3375425) (lf 136354877866086)) (node (lf 4362477609) (lf 17114603743) (lf 3449251) (lf 4362477609))))) (node (node (node (node (lf 1204357) (lf 1466419) (lf 123710025212113) (lf 3219847)) (node (lf 12013756563) (lf 139101174472891) (lf 7315693645) (lf 94569274638376)) (node (lf 8117414157133615939724) (lf 126457260597382) (lf 3187075) (lf 138550948364346)) (node (lf 8412526040113757855906) (lf 999917878962176150) (lf 3522881) (lf 17047715964))) (node (node (lf 13221798021) (lf 1387137825643986964) (lf 1876069) (lf 12886007872)) (node (lf 117110136283283) (lf 35738356244527) (lf 17047609518) (lf 98967589650476)) (node (lf 18144022470681) (lf 647245) (lf 3178765) (lf 1835075)) (node (lf 1333088032240467976) (lf 123709622509781) (lf 3244363) (lf 1333088032240467976))) (node (node (lf 79791760605864921497911300) (lf 12282405017) (lf 1062975421309026468) (lf 85772107743256)) (node (lf 118209782145171) (lf 4362592305) (lf 1859795) (lf 109963242962996)) (node (lf 7084274890716363292816) (lf 123709085524113) (lf 3490073) (lf 1835087)) (node (lf 1417261) (lf 136904298930329) (lf 3211615) (lf 1417261))) (node (node (lf 1433735) (lf 1116998272919437480) (lf 128108608659625) (lf 138548666662936)) (node (lf 32437673631771) (lf 55531042021381) (lf 139104127525053) (lf 1835190)) (node (lf 55528357437477) (lf 12544200348022960848916) (lf 3457325) (lf 138552827412566)) (node (lf 16040452267) (lf 16980386013) (lf 3441009) (lf 16040452267)))) (node (node (node (lf 1335443) (lf 12282405043) (lf 1013431976446263456) (lf 3539325)) (node (lf 29139004465171) (lf 139101174472885) (lf 68726792429613) (lf 105564391079976)) (node (lf 4228112411) (lf 48933166948361) (lf 3285391) (lf 12885549120)) (node (lf 1368103) (lf 1777753) (lf 3227973) (lf 1368103))) (node (node (lf 581639) (lf 12685058197) (lf 1603336999258325028) (lf 14228185172)) (node (lf 117108525670533) (lf 140200686117051) (lf 1657385143260282928) (lf 109962706092076)) (node (lf 35736342700049) (lf 7315497029) (lf 3162383) (lf 2080835)) (node (lf 15637749925) (lf 136904298930391) (lf 3375445) (lf 15637749925))) (node (node (lf 24740957888517) (lf 16711688375) (lf 13208364209366475784230) (lf 12215058456)) (node (lf 1253401) (lf 869299194305052832) (lf 8121147495) (lf 15033860148)) (node (lf 15235063971) (lf 5704933395) (lf 3522845) (lf 2080847)) (node (lf 103915460059301) (lf 1810643) (lf 3391845) (lf 103915460059301))) (node (node (lf 2214731789) (lf 1116998272785121432) (lf 136904835899593) (lf 98966515908636)) (node (lf 10537361555) (lf 125908377215173) (lf 139104060407996) (lf 16912924796)) (node (lf 29140078338053) (lf 121510599237781) (lf 3424565) (lf 16644833400)) (node (lf 1450033) (lf 139103322218709) (lf 3359091) (lf 1450033)))) (node (node (node (lf 4630585349) (lf 12282388643) (lf 7181475939) (lf 11274616839)) (node (lf 29138736029701) (lf 103915996946589) (lf 1957999) (lf 116559507521576)) (node (lf 10805829787) (lf 12101460473106039078920) (lf 3449251) (lf 125357211287616)) (node (lf 10847144907794593103878) (lf 66526426882121) (lf 3342663) (lf 10847144907794593103878))) (node (node (lf 1122313) (lf 12282388647) (lf 128108474425509) (lf 1835143)) (node (lf 1237015) (lf 105015911309487) (lf 974899) (lf 125355869110316)) (node (lf 123708011454623) (lf 663631) (lf 3326223) (lf 15034024008)) (node (lf 58827026571307) (lf 123709622493385) (lf 3539285) (lf 58827026571307))) (node (node (lf 95118293082253) (lf 16711688373) (lf 131407277777095) (lf 109961363914776)) (node (lf 10330320810210796666888) (lf 811075) (lf 2039929) (lf 17047126068)) (node (lf 8338730055520019054755) (lf 14295916691) (lf 3326247) (lf 126458065109076)) (node (lf 7449485359) (lf 122060556353690) (lf 3539301) (lf 7449485359))) (node (node (lf 11879587985) (lf 105016045559987) (lf 1117020816129425576) (lf 109961632350236)) (node (lf 10478164982626875818004) (lf 116561655931012) (lf 17114710238) (lf 109963645616186)) (node (lf 99517413499043) (lf 990909030104334484) (lf 3359035) (lf 136354743648356)) (node (lf 26941055115281) (lf 1826911) (lf 3375481) (lf 26941055115281)))) (node (node (node (lf 4630814725) (lf 1482805) (lf 15504023779) (lf 1491079)) (node (lf 46731190509573) (lf 7084401006900703232156) (lf 61030076833839) (lf 126455112319016)) (node (lf 12819095707) (lf 114912455598217) (lf 3178761) (lf 17047224384)) (node (lf 6715398561535624495238) (lf 48933972287513) (lf 3490121) (lf 6715398561535624495238))) (node (node (lf 40133852274697) (lf 105015642742935) (lf 130307766132901) (lf 16912449543)) (node (lf 47830836371475) (lf 140200551833775) (lf 811091) (lf 17047060524)) (node (lf 123708011454621) (lf 1712209) (lf 3375385) (lf 138551887888456)) (node (lf 102816082665643) (lf 119311307448473) (lf 3539287) (lf 102816082665643))) (node (node (lf 1187975) (lf 16711688361) (lf 1071984270166999206) (lf 15033630744)) (node (lf 10330573015638421438472) (lf 55531042054213) (lf 8389615675) (lf 13423263816)) (node (lf 29140078338083) (lf 1744981) (lf 3506473) (lf 15034138710)) (node (lf 7449468967) (lf 68725718556701) (lf 3441003) (lf 7449468967))) (node (node (lf 10403094675) (lf 855787295844155546) (lf 1941613) (lf 15033663516)) (node (lf 103914386186389) (lf 98530627489893313900199942) (lf 8389599297) (lf 15033909306)) (node (lf 125905424130181) (lf 103367511432038939215151126) (lf 3408193) (lf 138553901154406)) (node (lf 3288670225) (lf 15101321375) (lf 3473785) (lf 3288670225))))) (node (node (node (node (lf 1335429) (lf 3959857203) (lf 1013431976714764496) (lf 3416479)) (node (lf 1220629) (lf 103916399599773) (lf 7315693613) (lf 98967321215016)) (node (lf 8117414157133615890572) (lf 126458200121478) (lf 3195139) (lf 17047175226)) (node (lf 8412526037914533249156) (lf 972895731106496662) (lf 3547567) (lf 8412526037914533249156))) (node (node (lf 73735) (lf 1387137825643986964) (lf 59930162274341) (lf 13422878792)) (node (lf 117108525703317) (lf 1432179320012783646) (lf 909421) (lf 12215222316)) (node (lf 35736342749209) (lf 1486246156383649858) (lf 3195149) (lf 15301640259)) (node (lf 1333091880732508168) (lf 119311441764553) (lf 3260747) (lf 1333091880732508168))) (node (node (lf 110512261177481) (lf 16711606453) (lf 1892455) (lf 92369177608216)) (node (lf 6715326495144419672198) (lf 4362592289) (lf 1859763) (lf 12080242740)) (node (lf 2617548835) (lf 14027391120) (lf 3522841) (lf 15301640271)) (node (lf 11068532859376786292772) (lf 136903761928345) (lf 3244383) (lf 11068532859376786292772))) (node (node (lf 95668115996806) (lf 1116998272919437464) (lf 136904835915977) (lf 17046896664)) (node (lf 32437539397651) (lf 97926090784102505085681668) (lf 16980476124) (lf 15302312036)) (node (lf 29139809902597) (lf 119311307530437) (lf 3522861) (lf 17047404630)) (node (lf 12819226791) (lf 15101304989) (lf 3457393) (lf 12819226791)))) (node (node (node (lf 89070240841860) (lf 12148170915) (lf 1013430876934635680) (lf 3383707)) (node (lf 46732801122323) (lf 106115557073053) (lf 59930162339885) (lf 11274838056)) (node (lf 4228112407) (lf 12101460473106039095364) (lf 3326211) (lf 116561118134336)) (node (lf 56627600613411) (lf 48934106603593) (lf 3342661) (lf 56627600613411))) (node (node (lf 1237127) (lf 12148056213) (lf 13134568224772871192612) (lf 14362001415)) (node (lf 117110136348821) (lf 140200686117047) (lf 1007735) (lf 116559775957036)) (node (lf 106113677910173) (lf 5167947789) (lf 3211535) (lf 13422420040)) (node (lf 8560081976655523119240) (lf 123709622509721) (lf 3391829) (lf 8560081976655523119240))) (node (node (lf 42334217805837) (lf 12282306713) (lf 13208400238163494748198) (lf 102264782405656)) (node (lf 18143619768341) (lf 565315) (lf 8121147479) (lf 125356405981236)) (node (lf 11476983971) (lf 5839151123) (lf 3211559) (lf 117661971955796)) (node (lf 130304812916909) (lf 1827027) (lf 3424613) (lf 130304812916909))) (node (node (lf 3288473609) (lf 1531963) (lf 136904835899561) (lf 12215091228)) (node (lf 12550643867) (lf 117111478853765) (lf 139104060407996) (lf 2080950)) (node (lf 55528894341157) (lf 990910679573217476) (lf 3473717) (lf 16913268860)) (node (lf 3288719401) (lf 123709890928797) (lf 3228023) (lf 3288719401)))) (node (node (node (lf 1409392645) (lf 12282388627) (lf 6778806307) (lf 11275395112)) (node (lf 46730922074117) (lf 139100905971885) (lf 7449960551) (lf 117659019165736)) (node (lf 12819112095) (lf 114912455614661) (lf 3482023) (lf 126456722931776)) (node (lf 127005875314855) (lf 48934106505241) (lf 3408201) (lf 127005875314855))) (node (node (lf 22541666164741) (lf 12282388631) (lf 130307497681093) (lf 15301927012)) (node (lf 17044108140563) (lf 140200551866551) (lf 1007715) (lf 126455380754476)) (node (lf 123705863938201) (lf 647239) (lf 3358995) (lf 125357748158536)) (node (lf 32438613270563) (lf 136904298930389) (lf 3359063) (lf 32438613270563))) (node (node (lf 95118293049477) (lf 16711590057) (lf 131407143526599) (lf 10201194520)) (node (lf 10330573015638421454868) (lf 1613893) (lf 206716307161176) (lf 12483739706)) (node (lf 1351717) (lf 1761491) (lf 3408169) (lf 136353669906516)) (node (lf 3154468903) (lf 1810525) (lf 3359079) (lf 3154468903))) (node (node (lf 14027071633) (lf 105016045559963) (lf 1049465172316979368) (lf 10469629980)) (node (lf 10478164980977407000588) (lf 125357748953220) (lf 17114710206) (lf 12482895930)) (node (lf 125905692565667) (lf 990910679573102740) (lf 3277119) (lf 138553766936676)) (node (lf 3288703017) (lf 192420910841886) (lf 3408249) (lf 3288703017)))) (node (node (node (lf 13221601413) (lf 1387137825643986964) (lf 15369789603) (lf 12482723847)) (node (lf 46732801187861) (lf 9298023808194401697948) (lf 13503516619794991923246) (lf 136350717116456)) (node (lf 12819095703) (lf 7969930299079227113608) (lf 3211529) (lf 647235)) (node (lf 8486285992611741450374) (lf 66526426865689) (lf 3539273) (lf 8486285992611741450374))) (node (node (lf 40134926016521) (lf 855784546461073558) (lf 1062977070778040516) (lf 16912539772)) (node (lf 10256777031044682629126) (lf 140200551833759) (lf 811059) (lf 12215287860)) (node (lf 123705863905425) (lf 5436448841) (lf 3408153) (lf 17047289928)) (node (lf 102816082649251) (lf 136903762026649) (lf 3211609) (lf 102816082649251))) (node (node (lf 1302673) (lf 16711688345) (lf 1044962122311188646) (lf 125354526933016)) (node (lf 10805780629) (lf 46734143692805) (lf 8255266875) (lf 1491023)) (node (lf 55528894275619) (lf 51133264076869) (lf 3522857) (lf 125358687682646)) (node (lf 7449600047) (lf 68725718491165) (lf 3211631) (lf 7449600047))) (node (node (lf 12013707411) (lf 855786745484361882) (lf 7315742821) (lf 125354795368476)) (node (lf 103914654638229) (lf 98531217785703672605851654) (lf 1024065) (lf 125356808634426)) (node (lf 99517413499013) (lf 103367511405016791359471638) (lf 3440961) (lf 17047535718)) (node (lf 4362477585) (lf 140202833862871) (lf 3506553) (lf 4362477585))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd23c3c2ed06dd 0x1d441ca836f05da 0x19a3c4c38d0eba 0x15aa3c5c13b0262) (w 0x1e3e2fb878d8c0e 0x15b23c8c6070bed 0xfb427347938a2a 0x14242f885a48f2b)) (q (w 0xb023cbc001064e 0x16ba02fc05f00c2 0xadc14e40618c0e 0x146c2c24799855e) (w 0x17423cdc2c90b0b 0x1e7e2b7879d8bd2 0x142c28447a18856 0x181429745098002))) (q (q (w 0x142e000805b0a0e 0x175a3d1c5fb0afd 0xd6c26545d78c1e 0x1e9e10382228f4b) (w 0x18223d4c5190b65 0x146c30047ab8f26 0x19a3d6c57309ae 0x8823d7c1350286)) (q (w 0x58411047b182de 0x16c28885348f67 0x147229ac5950a23 0x16c022852d0c06) (w 0x130e2f684c2808b 0x110a28ec13f00cd 0x1ed620f85ed85ea 0x1ede050835506e1)))) (q (q (q (w 0x14fa3dcc7a90ae1 0x15ae2b587bb8c0e 0x15ca3dec3510705 0xd4c26545738a36) (w 0x1f060f584a48f7f 0x3a3e1c217001d 0x3a058c0a50162 0x17e23e2c1790302)) (q (w 0x38c13945f98bf6 0x296052800e8f8f 0xdc23e4c351070d 0xfcc27547cb87da) (w 0x1f3e1db87ca8f9b 0x110a3e8c3e909d5 0x168a3e9c4c506ce 0x16c193852f0c0a))) (q (q (w 0x1f5e23084da8fab 0x13aa3ecc3fb09e9 0x17ec2e747db851a 0x13be24884ee8b9f) (w 0xd8c3eec0610bed 0x1f863c6857c8fbf 0x13a210fc2c9043e 0xa4427847e38922)) (q (w 0x15b42fd856289e3 0x158630385608fcb 0x13a23f3c34b06c5 0x1fae24887e98522) (w 0x17323f6c35306e1 0x1e442e646078c0e 0x15962f485648f23 0x15ba2a6c51b0a99))))) (q (q (q (q (w 0x45c03347ef8a2e 0x17a42d841e183c2 0xaac03347f18ba2 0x14642b882288557) (w 0x10b22d9c3630b66 0x10b23f9c2250f3e 0x15cc11247f58826 0x1fe617684428fef)) (q (w 0x1fd638b87f50e29 0x1f42305c5e90c15 0xc041c347fb8522 0x1ffe28b85fc8ffb) (w 0x139a400c2890fa1 0x201623e880387ae 0x1102403c7e10451 0x5d411848098922))) (q (q (w 0x202e14884ea82eb 0x174428b856f0451 0x3a407c42d101b 0x1022408c21b0432) (w 0xeec26d481387f6 0x205e3dc8362902b 0x206615882b300cd 0xfcc40dc29309d5)) (q (w 0x207e267875c903b 0xfc4410c29909d5 0x20961f884ea9047 0xaaa413c28b09d5) (w 0xffc20442ab8552 0x1f0e10a87c29053 0x19a415c3ff09f1 0x89a416c2b90576)))) (q (q (q (w 0x13e43b8482f840e 0x4660998119022e 0x9e228cc5190a95 0x168c19342b5856a) (w 0xad60de82b48a97 0x168e36881690ee9 0x10b4418c79f0441 0x88c26083629067)) (q (w 0x3c241ac099073a 0x104c2154837823a 0x20ee10382209073 0x141628285a1064d) (w 0xdca2d0c2af09f1 0xd4c1b743738152 0xfe41ab8382907b 0x5f41798442907f))) (q (q (w 0xbb423184429083 0xd4c1ba4843883a 0x17842bb484587d2 0xa9e02d82a70a66) (w 0x6160c280070315 0x8a20c5c60f0b6d 0xedc1bb45778132 0x1e3c11045b787da)) (q (w 0x1adc23486848f1f 0x10c4209816f02d2 0x118c22f48478852 0x1472424c41d0602) (w 0x81c3d9451d8266 0x138c25b842a9097 0x145428b86090ba2 0x150228ac56d0ade)))))) (q (q (q (q (q (w 0xbc4221456d8f46 0x21361f284e68f47 0x169a2a2c5cb0a89 0x6a2286c3270a1a) (w 0xe6c26b416382c6 0x213e04c83628b4f 0x372428c4cd0efd 0x136a429c39d0082)) (q (w 0xb743f3485588da 0x10b425e836290af 0x104c243842a90b3 0x217616e843090b7) (w 0x16ba42fc6070aad 0x17a42a147bb8f76 0x1040d480dd0ab6 0x173442c454383f6))) (q (q (w 0x169419345af8b5e 0x10b43f883628b4b 0x17dc26b84b10966 0x1562289c5af0a26) (w 0x1f741b045598bf6 0x16be267834b09ae 0x156a28bc5170ab5 0x119c26d45cd8ffe)) (q (w 0x1ffe3d682228fbb 0x3723c7c78f09ad 0x14bc02d48618ad6 0x146e28d85468a5f) (w 0x17422a0c5fb0a81 0x80403345478c16 0x1fbc2ad42018406 0xd822adc5770407)))) (q (q (q (w 0x12e41b045d18982 0x1fbe180883e8c17 0x106e20c841b0f2d 0xb741b187f10851) (w 0x10aa3f8c34b071e 0x12ec25f84e30a8e 0x218e1f483d48a8f 0x219606e856b0445)) (q (w 0x352433c1690351 0xc9a06ac2230ad6 0x24443243278b52 0x88c3dc83608ad7) (w 0x21a61d683848b53 0x3521c3c357070d 0x8cc27b40d58122 0x14862f8852090d7))) (q (q (w 0x22c6c5f10b19 0x144a281c6030a06 0x1884033486d8736 0x12d425985a890df) (w 0x21ce1e584f890e3 0x21d632e824b0dc9 0x17d243bc34b06fd 0xafc03348798316)) (q (w 0x27c322487b857a 0x5bc0b0869a90fb 0x151c28a822090ff 0xf341e583829103) (w 0x220e1a58360879b 0x1d72442c4cf0dc5 0x5a435a48878722 0x14ce2f085329113))))) (q (q (q (q (w 0x20aa2f0c3010711 0x5a432f488b855a 0x30c1c4488d8c8e 0x17462e88222911f) (w 0x10aa261c60f0985 0x1d40f04891897e 0x786307857480eb 0x10c22bac2730ad2)) (q (w 0x22562fe88938f3a 0x16a283c5070001 0x104c22545338a66 0x22661a28066912f) (w 0x6720e0c1e50381 0xc40cf419d8062 0x31e01780c6833f 0x322065c02f0195))) (q (q (w 0xa405f40c9805e 0xd0e19a8342817f 0xbfa17ec02d05f9 0x9c02142ff805a) (w 0xb9e16782e68087 0xfda175c2cf05d5 0xcec24f43f78672 0xba616782e8893f)) (q (w 0x6520c9c02b0325 0x84c15a41958056 0x218e1a98862856b 0x1e22022c0270089) (w 0xe442d74789910e 0x106e16a841a8b5f 0x16a000c50f0001 0x14b402d450f8a62)))) (q (q (q (w 0x14b629c807880b7 0x11ea03cc53700f1 0x17cc269447b8bba 0x134e2f784d28a63) (w 0x166a03cc60f00f1 0x17a42f345378bd2 0x166e2e5859c8a73 0x14b22cec5cb0b75)) (q (w 0x17ec2cc452d8b96 0x159e2c385668b33 0x16a2afc5870abd 0x1814293405b8c06) (w 0x161e302858a8a4f 0x152a283c6050a0d 0x17c42c9454b8c0a 0x15462f885508b17))) (q (q (w 0x148a269c5f109a5 0x15e429545238b92 0x15562bc85548a57 0xbf2000c5790001) (w 0xb4417f42fd85a2 0xbf619b82fc85ff 0x3a17fc33705fd 0x190c00745798066)) (q (w 0x16ee309800e8b27 0x3a2e4c631001d 0x189400745cb8c5a 0x179e31d800e8bbb) (w 0x3a2f4c611001d 0x5a433f45ef8c6a 0x13241ba45f18cd2 0x82410585088be7))))))) (q (q (q (q (q (q (w 0x84c15b827e8413 0x19741d0873484ff 0x17a41cc85c88bf7 0x46c04180ca8b93) (w 0x180e0b281a88197 0x18163a783ad0ea1 0x183e230841d0bd9 0x216a308c47d0855)) (q (w 0x954369461382ca 0x59441c462d8e36 0x221e1e086e48c63 0xe0a44dc29709d5) (w 0xa6c275489d898a 0x22861ff8784913f 0x228e3b283ad0edd 0x119c452c3b109b5))) (q (q (w 0x22a604c8222914f 0x1eca455c0910445 0xeb441448ad8f1a 0x7d402581ca915f) (w 0x22c601b81a48097 0x139a459c0410351 0x119c37a48b588fa 0x22de1c6839d09b6)) (q (w 0x69245cc2dd10b1 0x162c17f48bb831a 0x91c325458b8a1e 0x22fe19e840a917b) (w 0x22f432648c187ea 0x230e16e842c917b 0x10b2252c1e90949 0x129422f48c585ae)))) (q (q (q (w 0x118422044a588b6 0x62c29e48c7883a 0x232e095867c9193 0x13e2466c1650855) (w 0x1e7421548cf87f6 0x234e24884e691a3 0x14246ac1611165 0x235e4278019065e)) (q (w 0x36246cc2030351 0x213a46dc029004e 0x222246ec5710f52 0xe7445c488982c2) (w 0x1c4c1d687109173 0x1c2c1e0871291bf 0x22d645a842a91c3 0x238e385824d0db9))) (q (q (w 0x14b2472c24d0d4d 0x14441a680e7016e 0x6e42d283270a12 0x26410381b70366) (w 0x155c3c6822891cf 0x10ac39348e99166 0x119c20987008e4f 0x6e4282852491d7)) (q (w 0x23b60e581c700a2 0x71c027804d11cd 0x15942b8804b0396 0x1360b085770ade) (w 0x1ea411284c1109d 0x10b42ea85d30ae6 0x23be1e0875091cf 0x23c62ab878d1095))))) (q (q (q (q (w 0x35a05bc0b701ad 0x105421548f3816a 0xa6c34048f588fe 0x23e610388a891ef) (w 0x1a6247dc3c110a9 0x12142d248fd8782 0x10c4171854a91ff 0xcac174490191ea)) (q (w 0x141c1a6836106c6 0x240e02d852f0b12 0x446093811101ad 0x241616982cf06c5) (w 0x143628685c307c1 0x241e1b0832b06c5 0x2426118820d04d5 0x142429784990b49))) (q (q (w 0x241c28644998a0e 0xec09680dc9217 0x243e0ad842a921b 0x24460fb81fb0d55) (w 0x372489c3ab1051 0x6a2094c03b0252 0x22c1b141f583ea 0x109c1938001069a)) (q (w 0x152a045c48508fe 0x109e47a8901090a 0x51e0d48147034d 0x240601b816b0351) (w 0x11220b1c03702c5 0xd5c2654915892e 0x2466157882a922f 0x246e46d89050fa9)))) (q (q (q (w 0x247620e84630881 0x1cc2487c417121d 0x5ac42c491f8742 0x2486303806105ca) (w 0x105e2d284170a11 0x7560ee81d50345 0x1fba0eec4151199 0x84426549238756)) (q (w 0x49407a492586b6 0xe4c441412581ca 0x1f9e1c987e69107 0x249e06283590ff9) (w 0x67400381490bd9 0x107422f845b0942 0x24a61fa837a8bdb 0x214a2f6c4610bd9))) (q (q (w 0x362495c0930256 0xeb426d492d8f76 0x6760f4819c925f 0x2332498c45f08b6) (w 0x12542244933891a 0x24de12386d6926b 0x2e405d818f0931 0x112416f82d90682)) (q (w 0xc441898877089e 0x1042cf85bd0bb6 0x1ef216cc2fb073a 0x2e4285444f87fe) (w 0x12040ee450b8176 0x16f61f1881283bb 0x102420784011131 0xdc401182f68803)))))) (q (q (q (q (q (w 0xbf244cc36f1027 0x112c22481910a6a 0x239e0b488e68a6b 0x24e6214815b0115) (w 0x1b4c49dc2470dd9 0x24fe3cf8576927b 0x104c49e8169085a 0x250e2b982289283)) (q (w 0x43402985270a5d 0x246a086c0f501f2 0x4341af80d7021e 0xb2401d8191090e) (w 0x219c0d188f50856 0x1ea428b879d0afe 0x15bc3c985450a32 0x4ac0fd85770ae2))) (q (q (w 0x934369871b02d2 0x24c3a5863d048e 0x250417182e50826 0x205c112435f8dda) (w 0x239c25f84bd0a4f 0x24ac316481782d2 0x5ac49c462d8a8a 0x24c1b188b9097a)) (q (w 0x1c6a45cc2dd073a 0x16d428d892b04aa 0x1b4c31685d31172 0x1cf41ce82dd102e) (w 0x18f41af877d08ce 0xd7e049874b0e56 0x1e1441582d90ec9 0xb2425a84bf0546)))) (q (q (q (w 0x7ec495851b0446 0x1d2c395863d0256 0x93437645d38126 0x2e420d82d88c5b) (w 0x1f9c483887705be 0x24c268834b05f6 0x14f40c5851b073a 0xe2216cc53f00c2)) (q (w 0x1c6a16fc3ad1142 0x15c449e85d30c5a 0x11843be876f0b06 0xd7c3bb846d0e7a) (w 0xdec1eb88c08b07 0xd2c17d88830626 0x1d922e9c39d09a2 0x48c05a85d305be))) (q (q (w 0xe74049885301b2 0x166c3d4859d0082 0x1cf418285830a8a 0x1ddc230846d0efa) (w 0xb7e3b7863f06be 0x15f43c680611069 0x1124254830e86bf 0x16b42d885d70a6e)) (q (w 0x134417d87f10fce 0x12a616e8413073a 0x20ac128811f018d 0xffc1c1838906b2) (w 0x1d943c28583875a 0x1df418287770952 0x11cc234846f0e7a 0x24c3b782df0d42))))) (q (q (q (q (w 0x149a16fc0cd0c7e 0x213a293c013002a 0x1e340308225003a 0x25429380dd0a7e) (w 0x79c0f484f6812b 0x7a61d487bc83cf 0xdc2293c3e906e1 0x107422f459d8992)) (q (w 0x174e49a84f48b5b 0x13aa3f8c1fb1165 0x1fc265483587ca 0x23241bf48538102) (w 0x22e61a987869143 0x23061be88c901ad 0x15da473c3e909cd 0x1b04354816f11ba))) (q (q (w 0x1b5a46ec2990536 0x24ac345893584a2 0x24c3f385b50a36 0xb741a588dd0ce2) (w 0x130c2b448dd871e 0x1eee3dd80d69273 0x1b5a49ec3c109b5 0x20ac383494184a6)) (q (w 0x19c409582c90546 0x10ac24386a90536 0x15bc3c9879d0afe 0x7ec0b480990452) (w 0x25064a0864e928b 0x1c1a4a2c413128a 0x98423983050b06 0x188422389450d16)))) (q (q (q (w 0x205e04c88168b07 0xd4c3e748b7916e 0x17542af88b28f9f 0x251e249884c928b) (w 0x8a416b88930add 0x19c41a9809106de 0x213423e89470536 0x1b040b483ed09b2)) (q (w 0x1f3a449c68b0dfe 0xfb42758893045a 0x1a2a3e7c9351282 0x211c0b286c104ae) (w 0x1c02449c6a90862 0x11cc233868b0c62 0x1aa444982dd0dea 0x24d62bb89409127))) (q (q (w 0x24dc360494782de 0x224c2ea8573128e 0x1bfc426847d0d52 0x1bd2449c7cf0df2) (w 0x23ae42e842b11d6 0x1c0446e85830df5 0x11cc234864f0dea 0x1e7c475458384c2)) (q (w 0x160c34581690452 0xa6c3608671013e 0x1be441a8893052e 0x11f437886ff0f9e) (w 0x58449a4583909a 0x145c45989408f9f 0x224e0b087cf0ade 0x19c432782d91255)))))))) (q (q (q (q (q (q (q (w 0x224c360829904b2 0x7e430f86f30dee 0xb6441e86f885b3 0x1bd4345883f0df6) (w 0x13943548701060a 0x1184236843b08de 0x13642c188350922 0xb6642686f10c42)) (q (w 0x128a2c1c2031165 0x13e430fc4f503d6 0x1c1c41fc3fb0de7 0xb7445b4893888e) (w 0x1f3c0b08582916f 0x1bc424886a903f2 0x1bd41e2864f109a 0x94434584db0782))) (q (q (w 0xb6436b82470d82 0x160c45b86fe8b07 0x944123868b0d82 0xf0432786f50dae) (w 0x224c38084db078a 0xedc26d458385b2 0xb642c186f90d83 0xb6412686d685b3)) (q (w 0x160e0fb88b285b3 0x202a3e7c461125d 0x1842dc489387ca 0xd2c1b088b786f6) (w 0x23ae1f584ea91bb 0x1f7249ac2bd0945 0xf1c42a49378776 0x251e000858e9283)))) (q (q (q (w 0xfd427a494985d2 0x9601282f49297 0xa9a17ac1691071 0x11224a6c0bb03b2) (w 0xd441b7494f897a 0x11fe23f88fe92a3 0xdea463c17b118d 0x124446348ff8696)) (q (w 0x14962928050918f 0x9421f495380b6 0xb6616c86fc804b 0x1fc24aac2fb0625) (w 0x5a40d149578ab6 0x93427f86f092b3 0x205a16cc2d90e0a 0x120c17a495b85ba))) (q (q (w 0x257e448822092bb 0x219c2ab878d0c0e 0x88a4b0c48302d2 0x143c28382090112) (w 0x218411449638a5e 0x2596048812b10c3 0x10c22e9c3f50ba5 0x7ec0d149678906)) (q (w 0xb6616c86d692d3 0xdda4b5c16f0d51 0x47c27c496d814e 0xe0c1c48359018e) (w 0xb5c1b740c787fe 0x17162e283f692df 0xdc24b8c47309b5 0x138a4b9c3510752))))) (q (q (q (q (w 0x1e4426b4975896e 0x1c0a4bcc83912ef 0x1f6a4bdc2d909f6 0x4bc033497d87d2) (w 0x5a4218412f8272 0x141c04682228273 0x2360af81710412 0x143a0afc1f10a5d)) (q (w 0xb5c40741718aa2 0x15461b8836f010e 0xcb4173480f87da 0x1c0a196c42d0856) (w 0x1b5a4bfc2d90a02 0xac427b49818496 0x260437849838942 0x1e44215498192fe))) (q (q (w 0x140c2c482e68f23 0x21b616e886c930b 0x18024c3c5cd09ad 0x246438349439286) (w 0x1c0c26786fb0dae 0x1ec3fe498985b2 0x104c17787010166 0xd44407837106de)) (q (w 0x1bd437c86fb07da 0xe341d0839f0732 0x25ec38280f3043a 0x5a44c0864f0dfa) (w 0x262e16c87030d16 0x26244c5894309ad 0x260432780910dfa 0xb64381868b02d2)))) (q (q (q (w 0x1aa2345c97f0de2 0x2444a1816f1126 0x1e52449c97f0de2 0x224c327498b88fa) (w 0x25ec38248939302 0x1bea449c89312f7 0x100441486f5072a 0x1ebc1c682d90e06)) (q (w 0x96c32746218c42 0xfb437c839f0deb 0x135c38389830c42 0x18864c482d90e06) (w 0xd44405896b101d 0xe6437c86fb07da 0x1c0c26b838d073e 0x25ec4c4889305b2))) (q (q (w 0x104c37a897f0de2 0x224c34586210e02 0x18864bf86f112f6 0x1bf220bc415082d) (w 0x1e4426b46218c42 0x10a2345c4b5097e 0xd8e1b186f5897a 0x1be61ad807d07a9)) (q (w 0x216237dc3ed1131 0x117a380c0610c0e 0x10740be81730af2 0x27c04886588f23) (w 0x224e1ce895a90b3 0x1f2a2bcc2150af1 0x6ec28747cb874a 0x46c06441bb8b4a)))))) (q (q (q (q (q (w 0x1d441c9875c8237 0x120c41c495b8cba 0x296052837092d7 0x25ee38781f90d5d) (w 0x260638881f90d61 0x46a4c4c8390ed1 0xf9c1ea40838106 0x263622a84f48237)) (q (w 0x13da4c7c16f044d 0x12544a549918946 0x24d427a494b8702 0x1bca4c9c4f9126b) (w 0x13fc38946f38806 0x265e15b84f6932b 0xb6e16d82e10f2d 0x3161ac80c50715))) (q (q (w 0x3a1c5c16f10b5 0xdbc1b8802300f6 0xc0e019830290b7 0x179a2d6c4650b59) (w 0x65c2d64999815a 0x267610b85e69337 0x62c2eb894f06fd 0x267e1018220929f)) (q (w 0x165419382fd1229 0x1c0a17ec34d0002 0xcc182432785b2 0xc1e0198306860b) (w 0x1e42381c2071155 0x1c3da479188ca 0x22ae16789848f6b 0x253a42dc4c510b5)))) (q (q (q (w 0xce42d2491589a2 0x142e014850a929f 0x126216dc2cf05b5 0x2414481433b8676) (w 0x1f2e1a887ca8933 0x132427a84550705 0x217e42f885c9207 0x25de20989771199)) (q (w 0x26160b381590a11 0x2fe299853b017d 0x137441787ab09c5 0x14260db85088a77) (w 0x8223d5c7f70c01 0xbcc2f9416d82da 0xaa6154827c8fef 0xd82417c2ad04f1))) (q (q (w 0x26c10449a18132 0x139c248829c8137 0xf1c18149a389d6 0x7ec34c49a58766) (w 0x26a60fd8686934f 0xc8c18f8467060d 0x1dd424187809357 0xd0e2d58342935b)) (q (w 0x1c722d5c0990cc5 0x224c36e49af89fe 0x26ce2af81a69363 0x26d60b582e512cd) (w 0x26de3a980990cbd 0xc0a4dcc10f01ad 0x20c24ddc3c1075a 0x23aa4dec38b02de))))) (q (q (q (q (w 0x20c417a49bf8516 0x1e7c41d49c182d2 0x27160b482f51387 0x271e0f98161038d) (w 0x135a4e4c7ad0e05 0x22561cd82dd112a 0x6524e5c1610451 0x26c114417182e2)) (q (w 0x27360cc81548137 0x16524e7c2fb06f5 0x23cc1c440018002 0x23ce16e884e8b2b) (w 0x1e02196c4b10659 0x27463ab868107e6 0x274e3af84910d61 0x27561b880230f85))) (q (q (w 0x2641ce892d1341 0x232c06a492d8966 0x24b43a883f30cfa 0x6a206ac3d7096a) (w 0x1e02496c4b5133e 0x80c3f848a39146 0x1f5a101c4b5044a 0x1d7439a87690762)) (q (w 0x15ae095856a933f 0x275e25884871199 0x1ccc3a788930ebd 0x276e449873493b3) (w 0x6342b785170349 0x5840fb892c93bb 0xe9e1d3878693bf 0x1fce04382d70fe5)))) (q (q (q (w 0x12c425a897306de 0xdc24b9c3a906a2 0x12c425a836f0fe6 0x11a423386908fe7) (w 0x278e128869c93c3 0x2796259839d1341 0xdc24f3c7a911e5 0x1f324f4c36f0046)) (q (w 0x1ee447949eb8516 0x19f24f6c39d1152 0x13e24f7c3e507d6 0x20ac3b749f18806) (w 0x27d63d0822093e7 0x1f8c23e877902d2 0x27de25884b509d2 0x10439f83c10ee1))) (q (q (w 0x12d4048838d10ca 0x1cfc0b4820293f3 0x136c3eb84670ef2 0x1a0c048812b13f2) (w 0x1d6a4fcc9f70536 0x1e5439f83d713ca 0x87424888fb1346 0x270423e884c93cb)) (q (w 0x1ea43b889e50ef2 0x1a0c04882230ae2 0x1dfc4fb82890536 0x1c7435184b513f2) (w 0xe9e1a883a693cb 0x26bc3c249f987de 0xa444fb49e593ca 0x27ee12686ee93ef))))))) (q (q (q (q (q (q (w 0x94437749e593ca 0x1cfa4f2c9e513fb 0x23343bc88fb0b06 0x27fe258879508fa) (w 0x26447d82030e7d 0x28044fd871c9403 0x27fc3ad89d70ef2 0x1ecc2b785170f3a)) (q (w 0x279435e84b502c2 0x23ec39f49fb8ee2 0x24cc0d487790082 0x93438e81f30962) (w 0x1e1428b879d0dde 0x5843d989fb0ade 0x1af43b889fd0d46 0x132a4f2c4b513ca))) (q (q (w 0x110c22f8367046a 0xeec1d48303083a 0x1f0c03284a2846b 0xbcc21b84cb10d6) (w 0x8d41f484e706ea 0x139a1b3c4db0fa6 0x111221bc3770876 0x10da1b4c4c506d2)) (q (w 0x2224342444587d2 0xa6c3e647c390fe 0x1dac0ab82348f9b 0x269c39a84d11166) (w 0xedc1dd875d0d32 0x232a11ac4db0752 0x1f4e273879507e6 0x1da4435c1690fe1)))) (q (q (q (w 0xedc1dd86990e6a 0x27ee15188ce90ff 0xd9e1b384d90889 0xd9c3e187cd0be1) (w 0x13443be436782ae 0x27f61db86e4888b 0x31c4ffc4d10dc5 0x280618286e50dd2)) (q (w 0x27f426d846908e6 0x134435b4a0384a2 0x11143b246b78d62 0x18463088794888b) (w 0x1fc424881610d6d 0x1dac4f187390f2a 0x274a4f1c7d710aa 0x1ccc3ca87f102c2))) (q (q (w 0x278c26886970eba 0xd9a4f1c855084a 0x88c11080870122 0x25421b3c9e5096a) (w 0x132c020843301aa 0x2d411b86990e6a 0xd441c187c907fe 0x21543eb830513c6)) (q (w 0x15bc28b89e509b6 0x33410e826306ce 0x184439b40d58586 0x1a6a11bc4b10e6a) (w 0x8dc3f886990c22 0x10443242378962 0x5a43af8737072e 0xd4c44c4433896a))))) (q (q (q (q (w 0x1a643e4c3ed0c23 0x17c4048812b0866 0x10ce11b87c30f9a 0x17c63af84d10ee5) (w 0x1dce3b584d10eb9 0x278e34e84d10d2d 0x1e5423e842b02d2 0x10cc49b85f10ee6)) (q (w 0x15bc3ce85170962 0x33410e826306ce 0x1da2219c0d50586 0x22641f6869902d2) (w 0x8ec4344237846e 0x432502c3ff1056 0xfcc455867d0112 0x25cc216803b07ae))) (q (q (w 0x24b40d1818f0322 0x1d14319835d0962 0x1f4c16481691202 0xe2c4e0847d090a) (w 0x1a644d3876b0ed2 0x8dc1848937140a 0x15fc06a843306a2 0x1e4c28c85170f3a)) (q (w 0x12d41b385710ade 0x33410e826313ca 0x113c3b240d58586 0x1f5c182877d09a2) (w 0x49c05b423790aa 0xe8c281805b0112 0x16fc268818f0322 0x24dc2c485870efa)))) (q (q (q (w 0x1e7439e832d0346 0xec01b85450a2e 0x24b42b8856f0082 0x8dc3bb81690442) (w 0x1d2c350876f03f6 0x12d406a863d0e56 0x16e1ae89e509aa 0x15bc28b823510fd)) (q (w 0x13641db876f06ce 0x33410e826300b6 0x27940668a030586 0x1ce41cb876080b7) (w 0x16e27f805a816f 0x35639c84d10e65 0x1a2211ac3511409 0xd9e3468237849a))) (q (q (w 0x1c4c1d1c24d0dc9 0x113e12686e68867 0x12ac46845878e2a 0x5a4110892d0ade) (w 0x238a255c4b1096a 0x16fe26d846700b6 0x12aa39cc4610b0d 0x136c39c85bf0082)) (q (w 0x12ae02d836700b6 0x16fe38884d10e2d 0x93439cc9ff0dd1 0x100c1c145bf8b7e) (w 0x1f4a43fc3510fa7 0xd444f28855060a 0x10ca3e9c05b0b7e 0x1c5438d8169101e)))))) (q (q (q (q (q (w 0x16fc1a884b1049a 0x203e25587d300b6 0x1fa637687e90d4d 0x1e744eb842b08fa) (w 0x1b9c0b482210ade 0x12c425a880f04c6 0x12ac3e980cd043a 0x1c5c24189c0901f)) (q (w 0x1452455c4b50e2a 0x120c110897307ae 0x22ac12686e702d2 0x16fc25a87d3101e) (w 0x16c1b3805b0956 0x12ac1db84328957 0x97436c44ab80b6 0x16e02d84ab04a2))) (q (q (w 0x16a43ce83d71169 0x22a41c981690ade 0x1cc439b873d0132 0x12ae25984b1096a) (w 0x4ac1eb889f0cfd 0x26dc3a988650b52 0x12d40b487c30eee 0x24b23e9c0cd0966)) (q (w 0x1041cb87d303f6 0x34c07c44ab8956 0xf5c14d89a10cea 0x1ab402984e709d2) (w 0x10ac4eb82e308fa 0x1e7401d8037085a 0x15bc49685190f52 0x26445481690ae2)))) (q (q (q (w 0x12d439887370e7a 0x1d4a029c4b30962 0x24b40b487d3073a 0x14e0fd80530082) (w 0x12ac029852b0a61 0x118423384ff00a7 0x12ae02d84d5088e 0x20ac298c23b0711)) (q (w 0x35439a87d387fe 0x203e42a830513ca 0x1244401c8030b51 0x1d543be80b70132) (w 0x200a05bc4b3096a 0x1d9404c839d13a6 0x1adc05b84d10e9e 0x2de21284b3096a))) (q (q (w 0x1f8a2b5c4b50ad5 0x1abc33c86b78536 0x234c35947e38eb2 0xf5c09188af0ede) (w 0x1f8c04c85a910ca 0x279425984b50ad6 0x1d42401c04100b6 0x2dc401839d0fa6)) (q (w 0x203c020892d02c2 0xc1402d89e503f6 0x494287480f90aa 0xc9c0c8858d0122) (w 0xa244ac832d0cf2 0x145c3ce83d70536 0x139c27486af0a32 0x11f424385710ade))))) (q (q (q (q (w 0x1d540b489c10442 0x12d43ac87410ea6 0xcb601b803b004e 0x10ac23e84e70889) (w 0x111625885f102d2 0x101c091831b0b29 0x1da22cac3ff115e 0x139c23e876b1382)) (q (w 0x16543b7889f896a 0x12cc2d483d7088a 0x26426d847713ca 0x15bc3ce85710a8a) (w 0x26aa2cac4b51152 0x5a4216840505ae 0x12c42f8844512b6 0xa6c086867c880b))) (q (q (w 0x121435981db09d2 0x27041c5895908fa 0x1dac3b4874507ae 0x13e4202882b113e) (w 0x145c2b88519096a 0xb24151856f0f3a 0x10163c9857f03f6 0xa8c20289f30ec9)) (q (w 0x16541c980d30592 0x26445487930afe 0xd401d8037065a 0x135406684b5004e) (w 0xc240fd805b13ca 0x1032196c4db08ee 0xb241c481230636 0xffc41582a30476)))) (q (q (q (w 0x88c3c987690afe 0x24b40b489b70be2 0x12d40fd8477065a 0x203c02d89e5019a) (w 0x20aa196c4db0956 0x17c2202c3ff126a 0x1da2222c0d51126 0x13fc196447793b6)) (q (w 0x278c3e98698865b 0x12ae42a87d7060a 0x278a2cac39d11e5 0x16544f08699080a) (w 0x15c43d484ab0d36 0x12d419686951152 0x136c02d89e50966 0x16fc3e98432865b))) (q (q (w 0x279442a87d7060a 0x11340eb87d48957 0x21ec24a827100d2 0x13d417c80330546) (w 0x1c4c1ff87d31056 0xa243398327024a 0x139c27483d70536 0x275c47a871b0d56)) (q (w 0xb8c2df87171156 0x10ac216846708fa 0x1c5444981690e16 0x175c28c879d0956) (w 0x15a42b8856f03c2 0x188c34680991152 0xcb4387870d0e12 0x12c425784b5049a))))))))) (q (q (q (q (q (q (q (q (w 0x136c02d89e509aa 0x36405a8386824b 0x22a41ce85710a8a 0x16fc02086e10132) (w 0x21543eb830511c6 0xcb6161805b096a 0x11f424384830fd1 0x5a42b7879d0856)) (q (w 0xcb437086e71152 0x98c02d84b1096a 0x1a24066821d024a 0x16c4774125824a) (w 0x5840f9892c865b 0x1cc4020856b0fc6 0xcb61c6805b065a 0xe1e22f8239119d))) (q (q (w 0x13fc196444d9376 0x16c092824d0e1e 0x35c026894c865b 0x14ac46b812b043e) (w 0x72c00c82e90b1e 0x236c2b78565038e 0x1ea4483884f120a 0x15c42a2890d0966)) (q (w 0x6604c84b51152 0x643b784910d65 0x10940fd8745133e 0xc241e084ab88fa) (w 0x64356452b871a 0x1cbc1d684910e66 0x7ec10184ab0e7a 0x11f404c8425071a)))) (q (q (q (w 0x10fc22181570a56 0x15c43d4884f05ae 0x12cc1c684b51152 0x238200cc41d09b2) (w 0x1c6c24889111166 0x15bc28b824d0032 0xb5c21f844302ae 0x22a42b887a9109e)) (q (w 0x1364259838d096a 0x10445d4019883a 0x26ec1e088e308be 0x55c00c84ff0e26) (w 0x145c42782d70886 0x22a42b8856f0f52 0xe3425984b5065a 0x1074126812509b2))) (q (q (w 0x80e11c845e8033 0x107426c844d0d31 0x6609289e50032 0xcb63aa84d10c09) (w 0xec61d883c10ee5 0x200c21fc16112ad 0x2da255c7730e6a 0x12ac1d680d5087e)) (q (w 0xe3402d832d0762 0x16fc4978712816f 0x2de26c80b701ab 0xcb63aa84d10e9d) (w 0x93400c84ff016d 0x49426c80d5024a 0x1a6205bc019049a 0x6405b89e3125e))))) (q (q (q (q (w 0x14a00cc12509b2 0x1c3c09284d511de 0x111c00c805b049a 0x93402d870f09fe) (w 0x1dbc0b488b4816f 0x14a06ac4b10ed2 0x16c26a80d50782 0x15bc3ce8019024a)) (q (w 0xe342d483d71152 0x12d405b8099024a 0x14e27f84470966 0x14c38a889311c1) (w 0x641268125016e 0x165447e869080a7 0x1a6c45485710f52 0x12cc25a80530d2a))) (q (q (w 0x14e00c812500b6 0x16c196892f0ea1 0x11144978476816f 0x49426c80b70762) (w 0x1a4205bc0530032 0x22a4452857113ce 0x2dc34a89e30d36 0x12cc25a801900a6)) (q (w 0x49426c838d00b6 0x14e02d86e08033 0x26ec37240b78032 0x16c4f288870bda) (w 0x1b9202dc019024a 0x16c2df80d5925e 0x98c161812509b2 0x16e066821d0032)))) (q (q (q (w 0x221c36e88930b0d 0x6413182c3024a 0x2dc02d80cd043a 0x6413182c306ce) (w 0x14a00cc0cd043a 0x136a029c01904a2 0x110a02dc473110e 0x1b9c20e85ad0356)) (q (w 0x1b744ff85950dd2 0xb5c06a84b30606 0x12cc26d838d109e 0x14c45485710f52) (w 0x64128805b096a 0x13642348a0080a7 0x2794066805b00a6 0x23aa00cc01904a2))) (q (q (w 0xfc434140538536 0xfc433c405b8ee2 0x1ee42ca40b78ea2 0x1de4449875a81ab) (w 0x11cc35141258d46 0x224c3ac432d8e7e 0x21ec46743678eee 0x49439f43b1868a)) (q (w 0x9b610e826c824b 0x1db221fc0cd0032 0x11de40f84458032 0x132a255c2151339) (w 0xbbc1bb44d98426 0x14ae280871285df 0x9dc3d98575064d 0x218c35c82a301c6)))))) (q (q (q (q (q (w 0x13ac24888cf07f6 0x12bc25a83ed0f2a 0x88423e87a08aeb 0x161e25884b50f2a) (w 0x102403d80ff0165 0x1f2c1c289e909d6 0xffc1a883a507da 0x1b9415789f081ff)) (q (w 0x133c21f875d0b1f 0x13c22dfc771088a 0xa4c41244f188fa 0xc9c0fb804c8be3) (w 0x11f424882850d72 0x21c41eb84e709d6 0x6431c87290e92 0xabc37546058132))) (q (q (w 0x18141c987631056 0x15d43ab85f10d02 0x15d600c87830f02 0xe9426589d512a1) (w 0x1292302c3ed06a2 0x133c3b384630602 0x1af2252c851083a 0x1cfc02089f713be)) (q (w 0x12962ba8785094a 0x22143aac2af119d 0x1bb448c87648ee7 0xf5404280f08f43) (w 0x10741f28357122e 0xabc15982ad0dd2 0x17c43b983ff1056 0x133c3d087b9899a)))) (q (q (q (w 0x1fca252c575094a 0x15d61f68351074a 0x10ac1eb84f10d79 0x1ea43ce89a113ae) (w 0xe7c11285710ade 0x1d9c2ba875b0132 0x1e143bc84cf02d2 0x12cc25884b50f06)) (q (w 0x10fc2df84a50032 0x643aa86ea89e3 0x1f2e18080c68aeb 0x1b741a283ab0819) (w 0x187444987af00ce 0xacc15886e70dc2 0xffc07f882b055e 0x1e84066821d0ee6))) (q (q (w 0x12942788575099e 0x13ec252c5bf087e 0x16fc2ba80190f06 0x129625284fb087e) (w 0x1a2415788cf0b7d 0x10fe21f84a50d46 0x132a252c2170af1 0xa2c13d435986b2)) (q (w 0x65c25285ac89e3 0xadc109823e8aeb 0x84c07784f08af3 0x140422244f1856e) (w 0x16fe3cf842e888b 0x107442085750995 0x1114389477388ca 0x6412486ea888b))))) (q (q (q (q (w 0x92444247a1887e 0x1dc42c784768fd3 0x13443bd4445888a 0x133c3b044778ec6) (w 0x1b9223bc477099a 0x21443c1458f8492 0x132c210885a8ec3 0x1dee1f683a506a2)) (q (w 0x35c09588270d05 0x21c42b883d70a8a 0x1d6c04c839f1152 0x84c11f80b50ef6) (w 0x10fc0cb8445096a 0x1e0c26787670c86 0x1dec11f47f38032 0x268a263c605098e))) (q (q (w 0xfe41ab83d501da 0x119420e84430f22 0x248c39f85950ef2 0xf5c3d4884f05ae) (w 0xe7c45488710ae2 0x1fcc263875b0132 0x111410e84b3096a 0x1c74321843f032e)) (q (w 0x643c184cf0ece 0x3c493889881db 0x18144f487730842 0x10fc1f683a506a2) (w 0x133c3b38643088a 0x1172263c0190f06 0x1de4232841d0f82 0x1ea4491873f0b2a)))) (q (q (q (w 0x131c3ad88a90ae2 0x111425984b501da 0x133c3b3843f032e 0x101a076c0190f06) (w 0xfb41da834507f6 0x2662263c63b10f6 0xa6c24946058146 0x8cc22984ca8ef7)) (q (w 0x74401a81af06a6 0x1a043cc856b039e 0xe5c2d687d90ef6 0x233c263873b0606) (w 0x8741f6879509d6 0x1d8c222843f032e 0x233c22241cf8032 0x7440d744c781da))) (q (q (w 0x102c09d80750f32 0x11c1a287d909e6 0x18ec43d819708d6 0x1dd2023c4eb09ce) (w 0x1cec18185950b5a 0x131c02380190966 0x21c42b883d70f52 0x1d5c04c83931152)) (q (w 0x87425a8763039e 0x1114076843f032e 0xf82023c0190e32 0x9cc48381bb01ca) (w 0x21c40f087a904e2 0x1a41ce85690ae2 0x170404c88a9064e 0xa8c15b887b0e76))))))) (q (q (q (q (q (q (w 0x20ac49184d30eae 0x18ec023837901fe 0x12d43a487290c72 0x33410e84b3095e) (w 0x3b427084470032 0x14043884047888a 0x33410e80ff00eb 0x1d2072c4cf088a)) (q (w 0x227422f4075899e 0x6ee1d5846b0602 0xd620e7c5010e1d 0x110c0be87910aea) (w 0x1c540cb8465083a 0xb5c280870b0b2a 0x22a42b887a9109e 0xffc0dd81cf073e))) (q (q (w 0x3b402380e500ea 0x65c22284b3096a 0x13fc3c04047887e 0x11c00c871901cb) (w 0x6ee27d871a81db 0x6ea1acc39f123d 0x11c07684af8a02 0x8740668266808f)) (q (w 0x1f2a023c019008e 0x101423b40ed8756 0x1bac22282678ec2 0x99a202c019008e) (w 0x133437484450032 0x1e84023c047080a 0x11c12486ee84cf 0x27b43734405887e)))) (q (q (q (w 0x12d407f87b90dc2 0x3b436e821d0966 0x10143f483ff0b42 0x10fc222804704ce) (w 0x13ec37640ed819a 0xffc2d080ed098f 0x1014133843f0fd2 0x1ba2076c047088a)) (q (w 0x101407684771232 0x11140238267099a 0x94c32e40198032 0x3b600c865c808f) (w 0x99e00c82530ccd 0x1e0a202c4b11185 0x11a133c6ef04ce 0x13fc33240478032))) (q (q (w 0x20ca222c019087f 0xb74269c4b1096a 0x134433044f382d2 0xc0c1c3456b8cb6) (w 0x15d647d8461083a 0x19622e0c4671279 0x1954202842b1316 0x8842b7879d0b82)) (q (w 0x223400c84b1096a 0x94c00c85750cbe 0x99c0238253088a 0x10141298650880b) (w 0x94c2b544058032 0x1f4a202c019080a 0xffc49784f508aa 0x1f841644445875a))))) (q (q (q (q (w 0x223409182210ad7 0xc6c47d840d03f6 0x19443e982a3060a 0x24bc129882b0c8e) (w 0xeb41ff8019096a 0x99c0238405088a 0x66422f404784a2 0xbcc25587be8333)) (q (w 0xf8c41e4405883a 0x6433183b9080a 0x12b2202c76d08ee 0x11f4255c33d092a) (w 0xfec273840b09ea 0x15d62b7853907ca 0x1ae404f88f71069 0x14742ba884b0f4e))) (q (q (w 0x233c15b82bd064e 0x64331863b03f6 0x10143ab80e50eda 0x18ec1d844058d3e) (w 0xc8c22a87d88763 0x1cec1e183b1063e 0x24b416b82dd006a 0x161c3ab81fb09a6)) (q (w 0x11dc3b680190cc6 0x1a7c20285a30eea 0x1c6413380e5043a 0xd5c1c2431f808e) (w 0xec61ff83af0647 0xc7c06182670eda 0xc7e00c80470cc6 0x1842202c3f312d9)))) (q (q (q (w 0x93c331445587d2 0x11e023831f0032 0x1ce218fc21d04c5 0x11f447344778fba) (w 0x1b843ce842b0a3b 0x134c11082dd0ade 0x12d43eb86e702d2 0x1bb2258c7390962)) (q (w 0x1b7425884b589fe 0x11de34486d908ee 0x1b842f684f30dcd 0xf1c4d283bf0dba) (w 0xc7c39c868908ee 0x13d4229891688ef 0xecc26d84031206 0x114e06082c08767))) (q (q (w 0x11da258c28909d1 0x99c023831f0766 0xffc30f882a863f 0x11dc18f86e50767) (w 0x1932133c04704ce 0x99c023801904c2 0xc7e0bd880884cf 0x1baa23bc40309e9)) (q (w 0x1932023c04704ce 0x64133c24d04be 0x13ce126864c89a7 0xc1218ac33d0629) (w 0x11a2bac40d0636 0x13c0e544d389a6 0x92c375404f8912 0x6433180470913)))))) (q (q (q (q (q (w 0x233c3b6404789a6 0x161e244866289a7 0x17b634186b70d79 0x1c72179c2f306e5) (w 0x11a1b9c0470a02 0x92c1b9461f8a02 0xdce37780190cce 0x11c0d084d504d9)) (q (w 0xae01581708cc3 0xc8a0b8c61f0e25 0x1c4436c83ff0186 0x133c33081710c3e) (w 0x11a191c04706e6 0x1404328407580ea 0x1d40b883af0c3f 0x1d602380190646))) (q (q (w 0x6432e86e50496 0x20ac125865a82e3 0xdcc2678019055e 0xc8e03a8171008e) (w 0xebc0a083e50811 0xc8c442864d07fe 0xdcc0b880470032 0x131c023407580ea)) (q (w 0x1a6203ac32300ea 0x1b940768075049e 0x1a5c06183b081db 0x11c26780190c8e) (w 0x506076807506e6 0x133c00c824f0cb5 0x187a0b8c141008e 0xffc2d080470032)))) (q (q (q (w 0x93c1b980ed02e2 0x140436c40ed8282 0x96c02380ed0283 0x1d4076864d0d12) (w 0x11e36a80198032 0x16ca03ac4210331 0x882076c16905ba 0x21dc317409b8136)) (q (w 0x162a0b8c029005a 0xa242774199866e 0xdce31086fe8647 0x8fc13c81e3033d) (w 0x8fc0a7827883c7 0xa40168380829f 0x53e0a781e28703 0x78e3c680610ba1))) (q (q (w 0x1af22c5c9391075 0x84c0a745b38716 0x17463d386f0829f 0x27d230fc4131265) (w 0x162a330c4bb096e 0x2a42f3458b840e 0x14de29b85fc8dff 0x1d8635a82dd0d59)) (q (w 0x12c23bdc2e50859 0x52430747a18922 0x1074498845f000e 0x116c0a4819c800f) (w 0x417f414988be 0x1e23080068003 0x179a00fc01f05ed 0x1dea0bcc1790302))))) (q (q (q (q (w 0xd342d4418182d6 0x116e1818006833b 0x183e14c829b0d49 0xe2210dc21b0f49) (w 0x86426540c18182 0x676047819c8433 0x14bc287808d0135 0x26e4098950811b)) (q (w 0x149a297c4650885 0xa24275452786a6 0x21dc2c882fe8ef7 0xcac198843085ff) (w 0x1c8442786528663 0x672169c2d3059e 0x56424c419d8416 0x2640b4803b0082))) (q (q (w 0x5b42bb40138026 0x241c1f0416d9152 0x3a61a680e887c3 0x7cc0b088070591) (w 0x126601b80dc869b 0x254a2c8c2d50e4d 0x242c30546538022 0x21dc46480d88c17)) (q (w 0x25e04b84988e4f 0xd92014c029017d 0x273a05fc361061a 0xd9224cc34b071e) (w 0x217c3f846f58dea 0xb3c16a84288f4b 0x1fc438085568853 0x209a380c39d05ba)))) (q (q (q (w 0x1f3c22d47b987e2 0x1f0623e82f488b7 0xb643e182891069 0x215a3e5c8f90aee) (w 0x1f6604387cf871e 0x4ac04987bb10ad 0x124442647bb873a 0x12e625c860a8fc3)) (q (w 0x35a305c1111235 0x9ea3f4c12b0126 0x82c11147f381c6 0x12f41b2408f811e) (w 0xc7e20e831e8417 0x1262016c02d0331 0x1074297419989a2 0x14be00c878e8933))) (q (q (w 0x194a16ac2d5082d 0x642c5441780d6 0x4e01380128b17 0x105a17ec4b305f9) (w 0x13344bb4027804e 0xbf61a582fc882f 0x12ce14582890cd5 0x1bd218fc465063d)) (q (w 0xd8a329c2e3090a 0x5ac03086070116 0x24ac380853f02b6 0x22e049839d05ba) (w 0x220a0adc1650f49 0x65c11f46f587ae 0x15562aa85e28e03 0xbba03ac0750bcd)))))))) (q (q (q (q (q (q (q (w 0x28437f40a98152 0x2964f480a485df 0x20ea20cc4190891 0x5a446c85e782d2) (w 0x1e3e23484da8dff 0x3561a580d511f1 0x23201ec03d0a15 0x2314190408d83fe)) (q (w 0x200e0b482288f4b 0x201e0fd82430d3d 0x22e2404c4bf085d 0x17a2407c3ed076a) (w 0x8a22f4c0090006 0x24e43d34813813e 0x64c225481f840e 0x9601284408327))) (q (q (w 0x1e0a220c2470dc9 0x132a225c6ef048e 0x233c3724833879e 0x23fc3a148358546) (w 0xeb4063484d866e 0x1b2c4ec8696818f 0x42c08788c090a3 0x42e08589b8821f)) (q (w 0x136613f83d309b1 0x236a089c113021d 0xe4c1bc81711192 0xb4445b82d282e3) (w 0xce442642d18032 0x216e4fd86cc90af 0x5844e387e50aed 0xa9e08582a690bf)))) (q (q (q (w 0x27c2438c2510d31 0x1db23aec75d0546 0x5940d148858a02 0x22361f58820910f) (w 0x67c0a8c1511065 0x91c269419f83ce 0x226a44ec8350546 0x128a44dc6a707ae)) (q (w 0x140444e41e583ca 0x21ce43984ea913b 0x8fa42dc89d10b5 0x103a0cfc4f9033e) (w 0x1dba11fc3c1068a 0x227615184ff119e 0x14ba269c2a309a5 0x22960b7889f8d16))) (q (q (w 0x1d72269c50109a5 0x584438475d93f6 0x70422c84d890e3 0x9440a88289033e) (w 0x13dc109857910e6 0x7cc022415189f2 0x5bc4a4404580de 0x1140e481cb036e)) (q (w 0x71414e80f3004e 0xb2022c21d0586 0x4c48684911312 0x233c12886990d66) (w 0x139c185847d008a 0x21343f3890709d6 0x15943ce83d706f6 0x21940c585450f52))))) (q (q (q (q (w 0x15c42b785a9012a 0xa9447c82070ad2 0x2e441a8151064e 0xde426a88c1016a) (w 0x26400c810f02e2 0x13e41fa834b05a2 0xe4c26982a3113a 0x3341ae885b0eba)) (q (w 0x32400681c0805b 0x20c090828904fe 0x13e427b815110e6 0xb6163802c80df) (w 0x14043c140c98dde 0x3240168247021f 0x546016810e8243 0x76c3bc88970efd))) (q (q (w 0xa447d88a703be 0x1fa4495890d0e7e 0x78c2ec853f0216 0x26400c874d033a) (w 0x1b540a882510d46 0xb406487670242 0x1ac0ed810c8053 0x24044ac838b0ca6)) (q (w 0x145c3ce80f910ce 0x15c42b785190f52 0x229c3bc877f1006 0xa41ce873f11f6) (w 0x19041eb805b0256 0x1a8c0fd80990e9a 0x1b540a8877104a2 0x1e1406487670242)))) (q (q (q (w 0xa9a014c02d09fe 0x7642b8803b0a8a 0x13442f857712ca 0x1cb43a6864102c2) (w 0x1dfa026c099005a 0x1de409289c5114e 0xd7414484910e0e 0xb435184ff0f0a)) (q (w 0xe2c3bf410b88fa 0x1e7447d88a70ef2 0x15dc4ab856f0e7e 0x139c08586bd02c2) (w 0x944351802909d6 0x48436a81510ee2 0x13fc3c280c90ece 0x24c07a4029805a))) (q (q (w 0x81c2d440c98256 0x1b5438380990217 0x139c14c828b07ae 0x13fc016878509d2) (w 0x67601483930696 0x72402281b70079 0x25406b80270172 0x241c16382c510ca)) (q (w 0x15143d48565109e 0x23e410385710ade 0xa6c38386bd054a 0x26408988eb0516) (w 0x190444686d5008e 0x13fc3c2872d0e9a 0x11f401483930696 0x9e0168683033a)))))) (q (q (q (q (q (w 0x1a8a01ec2470ddd 0x12c435e825102c2 0x81c2b987070aee 0x26842d486ef0b6a) (w 0x139c1eb81210daa 0xd2c27f802d0f0a 0x24c0a880290726 0x1fcc0644045804e)) (q (w 0x814103854d0e0e 0xf5c4d085a90b6a 0x13fc3c282a309d6 0x24c01483930696) (w 0xb409086d5004e 0x35e12886a28193 0x35c01483930099 0x1c1c14486bd058a))) (q (q (w 0x11f40a884ff0f0a 0x48436a86ef008a 0x136064802d004e 0x94435180130855) (w 0x1de43f480b905aa 0x15143d4879d07b6 0x16a404a88650922 0x81c14e85710ade)) (q (w 0x13413782a511f2 0x11c08986ef0192 0x11423e81210daa 0x1e143a686410586) (w 0xe4c1a584ff005a 0x4ac07981510052 0x46a009c0270126 0x14043c0402786ae)))) (q (q (q (w 0xf5c205402989fe 0xfd4067833d1106 0xbec0cc837f0626 0xb6091834b09a2) (w 0x12d2022c48702b5 0xfda023c029048e 0x98a026c1110b8e 0x2561e084db08e6)) (q (w 0x3261d6878f04c5 0x1f4a067c13b10f5 0xffc2ba80d7875a 0xe1a088c3ad125e) (w 0x1f5a089c461083a 0x46e230841d089a 0x15e2090c4dd103d 0x69c16c80b5031a))) (q (q (w 0x15042ac88f901b2 0x2642be857f0f1a 0x74c15b899082a3 0x56e47c896305b2) (w 0x62c2cd87a90059 0x1d940ad85690ae2 0x1d2c31e877d0222 0x255c0b381590e56)) (q (w 0xb2409681270246 0x1a840fd804102a2 0x4c280878104a2 0x1a841ae83670236) (w 0xb6280878104a2 0x34417e837d0a69 0x644253860b024e 0x10ac47a82c9031e))))) (q (q (q (q (w 0x15fc48681a310ce 0x15143d485170f3a 0xb8c172818b0bae 0x15a42b8856f0f26) (w 0x104c4018169102e 0x23ec2e087770efa 0x18f4009802d0e7a 0x7ec00c872b0e96)) (q (w 0x14043c082510d42 0x15ac401402d8132 0x11b408887770246 0x136c39e876508ce) (w 0xb41c6839d0726 0x1e0412886a103f6 0x26400986ed0a02 0x11c27f876f0da6))) (q (q (w 0x91c411866e805b 0xb441185010d02 0x346446802c808f 0x19f2088c1170581) (w 0x1afc023c04701a2 0x1e2c45f84ac81a3 0x233c27a82bd092a 0x160429c83f107f6)) (q (w 0xfc4273847d0c32 0x46e412860f03f2 0x128c230841d0405 0x11436783fb09ea) (w 0x1b1418182510d0e 0x233c15e887b047e 0x46c1648123115e 0x7e41f886190026)))) (q (q (q (w 0x1b42022c8250c1e 0x344022811b8a02 0x1b34023866d005a 0x81c36b4045808e) (w 0x3460b7885c808f 0xd1c16081170815 0x233c27a805f03d6 0x1404375809507f6)) (q (w 0xb0c06683f10f72 0xb433786e5043a 0x137c25c4151808a 0x9c423c850c82b7) (w 0x33a0c6c15b0986 0x35c41588af0066 0x215c0c640cf87e2 0x56c3e38026831b))) (q (q (w 0x13841ff8409071a 0x9e394874907e2 0x9c40dc81b31235 0xd2c1c9890702b6) (w 0x49c09680270ec6 0x1ca40fc82c90246 0x138400986b90e92 0x3a41f085a8804f)) (q (w 0x6cc29985490b86 0x81c0ad827104e6 0x1a5c3e181a881d3 0x34c399825111f6) (w 0x49c09680e9073a 0x1c8c35889810592 0x4c161862f0e86 0x78404c802d09c2))))))) (q (q (q (q (q (q (w 0x145c2b887a90ad2 0x23e43c9857f0ade 0xb4c0c6415b808a 0xd2c1c98883120e) (w 0x140401380cf02b6 0x62c2a287a90afe 0x15a42b8879303c2 0xa6c4bf88f9040e)) (q (w 0xd7406688250f72 0x6401684e10026 0x9e0a880450132 0x33e43d8077080d) (w 0xffc1d688af0066 0x1ba019c0d71056 0x1704251406f856e 0x233c33a84f5057a))) (q (q (w 0x19fc3d487cf07f6 0xa7447c84910ae2 0xcc33d806f0ce2 0xb0c06684eb09ce) (w 0x1a041f28099043a 0x11401680270a02 0x6a434c402782a2 0x4b407480d304a2)) (q (w 0x21c40fc82c9024e 0x1ea42b481e10132 0x1c942b785170ae2 0x1e4c2bf86330e8a) (w 0x1aca019c01311f2 0x221416c803300a6 0x11401684e109e2 0x9c33e802702a2)))) (q (q (q (w 0xb242b6892a804f 0xce28086ea805b 0x85c0628457122d 0x1161ab83d501e2) (w 0xa72062c3fb1325 0x65c3808579041a 0x34c121879881a7 0x316062803281a7)) (q (w 0x20ac15b82bf0089 0x1161f283ff09ea 0x6bc06a846b0e75 0xc7c0cb80350eea) (w 0x1a7c103886503a2 0x201c0fd86d1053a 0x4ac07982c303da 0x1d2074c3270126))) (q (q (w 0x110c20382f10632 0xd6c231834502f2 0x107449584cb0e76 0xa5c06984930d3e) (w 0x1fa436880b5041a 0x15fc3c6854111f2 0xc9c07482c90afa 0xfec27c82b710f6)) (q (w 0x18ec16184eb09ce 0xa406280450ec6 0x9c079812b0066 0xa601483e50026) (w 0xe4c39d87ef0ec5 0x314014838d073a 0xa6280876d0a02 0x1a82019c4ff05bd))))) (q (q (q (q (w 0x95c014404589fe 0xb60fd802c80eb 0x4c03a86dd0d12 0x226a03ac0270256) (w 0x18430388830c26 0x1b9c0fd82c90afa 0x95c37186e90d12 0x4c1d9807511f6)) (q (w 0xa401380930256 0x22c3734075896a 0x186c36f86dd0d12 0x1704045c45b0db6) (w 0x9c1ae807504ae 0x5b402640758052 0x62c3c685410332 0xb242bd857d0afe))) (q (q (w 0x1b9c3f086a703f2 0x1b6c35f86dd0952 0x4ac37181710dd2 0x31c39c80930026) (w 0x25425a8027060a 0x334161802900ea 0xb2416b835e809b 0x1a9c0d581f90932)) (q (w 0x31600988c70b5a 0x15cc16481f10119 0x1f3c05d85b50b0a 0x1b7406286e70f76) (w 0x1b6c30d86df0d7e 0x22c049812b0026 0x13406483030dc6 0x33425a8075012a)))) (q (q (q (w 0xa4013835d0586 0x4ac009802c809b 0x1341238028805b 0x134128802880eb) (w 0x1ccc01686968117 0xa4013830501ae 0x16d44d4879a811b 0x21a41a483610216)) (q (w 0x20ac15b823b064e 0xffc18d840707ae 0x24c095801301ae 0xf0426d84d5004e) (w 0xa4026808b011a 0x7ec2b540c580ea 0x1b2c34b875f1006 0x23447d80c50193))) (q (q (w 0x24c09580130116 0x1d40268029004e 0x1a1c06a869a818b 0x23e43e786ce81a7) (w 0x24ac29f878d00c2 0x57a069c09301a6 0xb242a580bb03fe 0x15142bf84df0fd2)) (q (w 0x15a42b887930986 0x13fc39e40d587b6 0x268a074c045005a 0x546343810b07ae) (w 0x7ec0adc56b11f1 0xc9c0a8802d0d8a 0x33447d80e900de 0x4ac07980130586)))))) (w 0xa426a80270126 0xd2c1bc8075009a 0xa8c08b018a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,252561531298705554139634515972),(3,616563963479765780579032154280),(9,46733606772761),(12,974901),(15,125357748953229),(18,8707908163813708038344),(19,1148464638585962521),(20,1148554250126106649),(21,30830486299435568262791184),(22,3136275291040301424665),(25,76171514163655792147013657),(30,17047691445),(33,9740205143287027277828),(34,138549739921448),(35,102266795630643),(37,90673421170501635002310673),(38,77077322854969295583584281),(39,11068393247788337758237),(41,16979959965),(45,139654957080604),(47,864796144299327633),(48,3416405),(55,77078356174447874430918808),(58,77077322850465695956213785),(60,124824616366432827151122451),(65,117658147291287),(69,77077322796422500427767833),(70,42373807876986504054673196077371891737),(71,169330495365139),(74,75263934211172925856710808),(75,84628054382809525573066757),(77,68916889258322026468884680),(82,66498890031626628634001542),(84,8117540287063193231493),(88,959366237305086086),(91,1139532215987372060),(95,102762089251004095609864201),(96,8191327264457341788313),(98,631418941571602978597310570521),(99,77078208492409444191617176),(100,4624919282377255375430015632277524),(101,117659959255191),(103,5172571589052354908117140237459590),(104,107598382897332214319980589),(105,37886649129572910151174493315386286105),(106,1041376487324952352388982493457032071914308657412379927992029495369734),(107,9408960997608574730423),(114,138555109081153),(116,76169706090002592831873049),(118,250090487439994165207266304020),(127,77078356066362034874646680),(133,27808540860944496162414612),(134,25942680003083386629978382538154258800297690316804),(135,17047683137),(136,7084410014100092207265),(137,77078208519438740349305015),(140,10805829785),(141,136351521972276),(144,37783285735956404582653972),(146,76775202215699647589425177),(148,84628054184644544429195281),(151,869290396399935622),(156,13134568224770857803817),(160,12886392953),(163,1333091880732483592),(164,70126220951332925597876389),(167,69520245237368733740368022),(168,631418941719793925435448369177),(173,210469454010745391115218976793),(177,10920688689159931633669),(186,6936791021115491508372),(192,13134536697925339521029),(194,1026919682631073957),(197,3383639),(201,7261830582517768241627174176882722),(202,1324114368627269666),(204,12618036868861838139465),(221,138551350992960),(224,131403183644834),(231,116561118437460),(234,1333126515751460900),(238,1603340297994346537),(240,3383611),(241,15384998937023700443156),(242,16040902827),(243,17114194087),(244,1121518367436087494),(250,10920675176161690656776),(256,869292046472691846),(260,14647012061241271173124),(261,12544231877068844466196),(268,124258908332195),(269,15168135315),(271,160950945412883540674370338836),(282,9408960997608574853303),(283,136902151045160),(307,16711688216),(310,1116998271979683893),(319,1148520721598988442),(340,7121289991997915218074),(341,869299743993495686),(346,846779546565206189),(362,30529029751918534737313796),(364,16711630906),(365,262473816583466763872196771846),(367,76171514163677233965932569),(371,11953868503918762827780),(372,11953940561512800755716),(373,11953940565911115702276),(375,9150544416351278243960),(377,8449581680390569140357),(378,13134568225872584024105),(383,7951551351285401217082552576704534),(385,14362935495),(386,15436677319),(387,15436792007),(394,12102005413058997420040),(401,1139536614571597997),(403,12483231802),(406,1144051210186719272),(408,1603336998922854436),(413,2251535652839837332216208691347460),(417,1765455589251022864),(422,19647332203718386087362580),(428,954873080286224409),(433,881516070650809631075870474260),(436,8707894648615906992292),(441,1026922973514604573),(448,12618104422856315822087),(453,1603338098971156525),(465,16711942337),(467,1031445275377049801),(472,1148541614467260566),(473,140203169423575),(486,121510532145350),(512,631417430230437543553942159494),(514,9335025395927688126617),(523,36573991003988746660323369),(524,13208400242012389695558),(525,31133492661725849324666884),(531,118790096313828094459265060),(532,195720318328899),(537,16711942208),(539,76473155304808919395377300),(543,138548666179608),(544,16711942325),(546,9408961000907780841655),(549,17047134328),(551,136904500060260),(553,532372252379549026161985265815),(554,1139536064547561672),(571,17114710231),(573,126941712560545388294848554),(575,1783485382601064514),(580,136352395108472),(588,1040457421158686884),(591,1648378493627318318),(594,109413689352324),(597,1657456068538499120),(599,16913006713),(600,139104060137645),(601,1139514622123278364),(602,16912924737),(611,16912924793),(631,1139536614571606189),(632,1148557005751247005),(633,136902150914072),(641,14351864145614343290884),(642,1751958534398509122),(643,14499438098204019703812),(644,982944340645534065972954054660),(645,1764762774112797123438590556241924),(647,14610172612439680614406),(648,15089787958356128956422),(649,36573732682008922880770068),(650,11400650846886330859556),(651,3481897),(652,3514653),(653,3547417),(654,16980287597),(656,3252489),(657,3318025),(658,14315015690164528848900),(659,139102718173332),(661,15033958521),(662,129660319644891343849947155),(663,544983936980631588),(664,8191327264457342050487),(666,3991994022093142498183660141172383771250524166),(667,3088713),(668,3481969),(669,37782916774040687840886804),(672,3449113),(673,217899512208696292325005139988),(674,3514649),(675,4612172462718655553572),(677,1769972932907991106),(680,544758907139085297784979890212),(682,3006759),(685,1337615822130282521),(687,3547433),(688,3416365),(690,3481901),(691,3547437),(697,3547445),(699,1387155418031357977),(700,1148520721598955670),(705,10920801279150615986201),(707,136352394838040),(709,4501446951832549498916),(710,3252549),(711,15033966761),(712,1603406818917769252),(713,139648849559684),(714,102762421292397422382063641),(716,3449161),(717,3514697),(718,990910679572963476),(720,140202632290487),(721,9150611980239077974053),(722,1783483731790102594),(723,1693419988264329289),(725,9150269673679700271125),(727,544986138285875220),(729,13135225789351465885749),(731,9335174021313602289812),(733,729668911339962396),(734,1148541614534860960),(735,11400574281844173340708),(736,136904701649097),(738,26307452958),(740,64683508779089959310008409),(741,954852191243370580),(742,3088681),(743,3449189),(744,11364059142792415715348),(745,108208269226468290463522886),(747,3383655),(750,864780198695960640),(752,8523395679932774949014),(755,1387164214527172649),(756,89070643503128),(758,1144053408941309980),(759,123156175143044),(760,139103321989277),(761,990909029164671124),(764,3449209),(765,1008916277895307353),(769,10920927381589718278152),(770,9150544416351546679416),(771,3416421),(776,1026941675816788168),(783,13134644787066249257001),(784,837725059920863261),(790,138555176788092),(792,13134568225872583958569),(809,107606942186586264648130580),(816,554002134572900388),(837,4464598510128710705188),(859,139103590260893),(864,136904768757973),(889,17114644695),(890,12544781313474604245012),(892,122060555853971),(893,76472970819351584565772488),(895,3726508044407623983112),(897,1387141124380139545),(915,2393542236975084175330592359088136),(938,140202833617079),(944,8412616112100734443564),(953,8523427203480563409065),(957,139102986395821),(963,8449599696438547857609),(964,69219268305192121990586457),(966,3416373),(967,136904701575337),(968,8523427179288354660498),(969,3449141),(970,139104060448981),(971,262466865186185459019685085188),(972,77076068507949713904205980),(974,3481957),(975,2924853),(976,139103590375597),(977,8560320698774203957381),(978,7221112288367633829467881114189860),(979,169328750534676),(980,3514709),(981,1697886199932551188),(982,169882667630680),(983,1013416030708703366),(984,1387164214124494893),(985,1387137825644060713),(986,8560320691077555454115),(987,990910679572750483),(990,999917878962200774),(991,15168348338),(992,13135149190224514818089),(993,1026915284315185189),(994,1031423831544316038),(996,9335079445721628975304),(997,6247608630848637892705410873729049),(998,139102516519069),(999,12544240881519320178708),(1000,16980287676),(1002,262466865186185465617560240134),(1003,136904701681880),(1004,12544457061998149673033),(1005,139102986444981),(1006,136904701575369),(1007,13909241395078958186516),(1009,8449563617055335612444),(1010,2531629),(1011,12544177830023884120084),(1012,84628054382822719511273494),(1013,139103590424749),(1014,120960776315028),(1016,10920801290145732263961),(1018,107602884474902175663259684),(1019,8449599694786998206597),(1020,8560320698775009566884),(1021,139102516682925),(1022,8523368657784919367830),(1023,4464643538975810011156),(1024,139102516633773),(1025,1387164214124421140),(1026,16979435613),(1028,13134568224770857787428),(1029,139102986444973),(1030,196266382622740),(1031,1139536614907355337),(1032,102816350781572),(1033,1387155418031357981),(1034,136904768659657),(1036,1148524020670529670),(1037,139102986444957),(1038,139102516682909),(1040,139102986346653),(1043,139102986395805),(1044,9408852908468806017184),(1045,140202833797310),(1046,1148522920890466438),(1047,9408708775686597656746),(1048,196266382737444),(1049,15168430258),(1051,860289793879400594),(1052,1603340847884836900),(1053,169328750534692),(1054,120960776315076),(1055,17114644705),(1056,8560320698775009304709),(1057,1040457422299799716),(1058,139102516707476),(1059,881488572200419183259267137589),(1060,1040457422434017446),(1061,1387141124380270633),(1062,103371053314990781107970127),(1064,564565343267803094160492904473),(1065,15167824019),(1066,136904567357641),(1067,12618536781614682906703),(1068,954846687443263509),(1070,13134568224771998818340),(1072,26598323548540835505274888),(1073,139103120826522),(1074,26598323611591230288461832),(1075,10920927384338698674184),(1077,89464237222583958740738073),(1078,4464566976134219333652),(1079,837765198806908986),(1082,15033966616),(1083,103367511405016791560798230),(1084,3088727),(1085,1148522920622030982),(1086,5756068744873541566485),(1087,1148536666665427142),(1088,4612172462718655569956),(1089,12544200349122673451028),(1090,16644833345),(1091,10920927381589718278182),(1092,1026915276597567525),(1093,1148541614467588283),(1094,16980025501),(1095,8191327264457341984921),(1096,1603340847750209572),(1097,3726625148993387438105),(1098,36574359961388218787110948),(1100,8412706208291128754376),(1103,4464598510128710721572),(1104,84931392655893696445202454),(1105,1135026411431460950),(1106,4464598510128710721581),(1107,136904701567177),(1110,1878030185027444777),(1112,10920657160113913798661),(1113,10920801280799883427865),(1118,136899398631448),(1125,1008892082800304153),(1126,13134568224772871004201),(1127,17114603710),(1130,89463204114834492072730649),(1133,1261056275853246471),(1134,292182262422707962826025648148),(1135,1121515617112473664),(1138,136902151077932),(1139,16980476117),(1140,22064851779034120169136148),(1141,16980082845),(1142,3345258794723617902105299819091628498043928580),(1144,1337601528479195177),(1146,195720251220004),(1148,1387155418434150425),(1149,136904567431369),(1152,10920927381589449711621),(1154,1531272257522393108),(1155,12544182333624451440660),(1156,614076294861681134167680811156),(1158,84628054292737532555853841),(1159,1603340847750127651),(1160,105564659392553),(1161,9408852908468738793632),(1162,124825649622825824359596054),(1166,1062976521022021796),(1168,126034243333491479996956677),(1170,15168086163),(1172,103371385356380809277882438),(1176,70126220951332925597876386),(1178,1148544363716403383),(1179,136904701550793),(1181,138555176689788),(1182,136904768757961),(1183,1607831799772512281),(1184,136904567234713),(1185,207261498900500),(1186,13171304057792448725017),(1187,11990680904179520684036),(1189,846828060246132089979331461142),(1191,1783483732930953282),(1192,990910679707459780),(1193,1582216129874555527191914881269764),(1194,99135717634043377827258376),(1195,25692367184208747146018841),(1198,13134644787066249322537),(1199,13135468948546837192740),(1200,4612140911130032021512),(1203,1603350193599184932),(1204,1333101226581344292),(1205,1603350193733672996),(1207,990910679573217349),(1208,136903694819497),(1210,1711436585126092892),(1212,36574359961389319372603428),(1213,954868685662224433),(1214,139102516682933),(1217,140203236270255),(1218,119988322805682997972582406),(1219,163285597864024),(1222,1148546013588078791),(1223,11363649242107862163476),(1226,15033958525),(1227,140203705983159),(1229,1040457421293019305),(1232,102762089264516544363667481),(1234,136903761911961),(1235,123156577132593),(1237,75263602228335191608819848),(1238,1135043460841013357),(1239,17047224445),(1240,60453006050484584177803289),(1241,1950085029682266120),(1242,13134644785965663854597),(1246,463926290513543213),(1247,16980074653),(1248,3984960646211776692265),(1249,196266785415204),(1250,3984960646212179370025),(1251,90673421260580225223573545),(1252,36574359871293134347673625),(1253,1387137825308483604),(1254,69823804835322751310135459),(1255,846786653983331405525146026057),(1256,9150580424255361155100),(1257,9335119972063175688236),(1262,1391704096830160904),(1264,1121524415822626856),(1265,1035945573314650152),(1268,990910679573217413),(1269,139102516633757),(1271,16980353052),(1272,17114521790),(1276,8449622213886928822429),(1277,17114603583),(1278,136903762026678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c07482df1279 0x57e27f808b0052 0x42c103841301a9 0x1a6c4f1869d0f96) (w 0x1854349868f0d0e 0xde4049812b0026 0xcec25640d58696 0x26ac23e833d121e)) (q (w 0x2e401a83c109ce 0x1b3c1eb82d70176 0x37448680970d8a 0x1f9c48388db0fd2) (w 0x14e447c89051106 0x1e3403086070a82 0xb242be857f0b02 0xc9c06980d503f6))) (q (q (w 0x22c0a8815f00de 0x33406283790696 0x9c049812b0026 0x1d4026802909aa) (w 0x135427f88a280c3 0x22c01984da8117 0x274a019c029004e 0x943658697069a)) (q (w 0x10743eb8461075a 0x1704009835d084a 0x942228850804b 0x24c095835d0066) (w 0x1341288075004e 0x9601480610b82 0x7ec0b48207043d 0x34c34887370d8a)))) (q (q (q (w 0xc0c03783270226 0x1704012837901d2 0x13403a806104a2 0x24c0958013019a) (w 0x9601484d5004e 0x941c983b30dc5 0x13fc1f282de8067 0x35c1ff831b080e)) (q (w 0x94404684db004e 0x941c680330726 0x23447d80c90052 0x4c019824704a2) (w 0xe4c01380930256 0x31a019c029004a 0x200c3628247131a 0xffc164857d0f1a))) (q (q (w 0x2784399873703f6 0x136c01985c10fae 0x941c6839d0726 0x24c0958013019a) (w 0x1a62012c029004e 0x1b92019c735005a 0x229c019404d804a 0xa401386f304a2)) (q (w 0x132019c04d004a 0x56a030c029048e 0xc9c00986cd134e 0x1843b7825100de) (w 0x94026803309fe 0x1354013812b019a 0x111c25140258052 0xa601286ee804f))))) (q (q (q (q (w 0xce0128783048e 0xa401282510f05 0x9416189ae8053 0xb40b085ec809b) (w 0xd7439f812512ae 0x14d2016c0250d46 0xb2401d84a7024e 0x1e742bf886705ea)) (q (w 0x15bc3c985d70a2e 0x1dfc40184130ad2 0xc2447d85c10ef2 0x7ec0268785005a) (w 0x6404c80290d46 0x4c1bc80330daa 0x943c1874d0c82 0x268440282f48027))) (q (q (w 0x15c42b787a90f3a 0x17043bc877f1006 0x1e1401683c110aa 0x26401486a3009a) (w 0xd2c1c980330daa 0x943c180130ece 0x4e28080250ee2 0x95c34a40258dc2)) (q (w 0x1b92014c82107e6 0x4c370846f0d82 0xe2c3c786e8805b 0x1e7437086e5076e) (w 0x1b9c0b7883b0ade 0x1afc4f58327005a 0x1bac01486e10d12 0x211a016c013096a)))) (q (q (q (w 0xce36085b705ae 0x1ef2016c02d0d4d 0xffc4fc8773060a 0x24d2026c351074a) (w 0xc0c1fd88cf1336 0x1d5c3b6804d101e 0x27ec164404d8026 0xca4170895280c3)) (q (w 0x16f203ac431095a 0x127c03a873b076a 0x49c09685110bc6 0x6e40d980610246) (w 0x7e441c81cb038e 0x15943ce85390afe 0xc9c41d856f0f26 0x3cc3ca84f108fa))) (q (q (w 0x4c3ab87490c72 0x1343ba876d02de 0x1ae407282430da2 0x944026c02d0d3e) (w 0xe2a030c045005a 0xdba03ac16f1386 0x22e1db86c10876 0x4c34a83530d32)) (q (w 0x2734007408d89ce 0x28c05684c50992 0x24dc1db80330df6 0x71c34e86990362) (w 0x15943ce81f90716 0x6143e182210ade 0x139c23e808d0d36 0x1a1434383f3040e)))))) (q (q (q (q (q (w 0xc9c12886950c2e 0x13403084f10052 0x19bc014c013005a 0xe2c0b7880c805b) (w 0x1e3c23786e90dce 0x1afc04889fd09b6 0xb401282570d4e 0x10c2012c6890dd6)) (q (w 0xe5c430837b0616 0x1e742b4818b0032 0xbda016c2290ade 0x1e644674033876a) (w 0x90c3b683ed09d6 0x1a7c07280130eae 0x1a52026c0250052 0x4c026802504a2))) (q (q (w 0x1a8407f869880c3 0x334128824709fe 0x25e0268061004a 0x2b602682510049) (w 0xb2046c3e90119 0x13e444c83f50692 0xfb41db87dd13c2 0x1a6434e82a30d82)) (q (w 0x7e424388390592 0x15bc3c9879d0afe 0x23434d87c30452 0x1a8412386870122) (w 0x1a1434b812b09fe 0xa404b80ad0cd2 0x960268061004a 0x2112014c3a51051)))) (q (q (q (w 0x1403e83710066 0xfec4678863106e 0xfb43ca849106a6 0x1db43e882890f9a) (w 0x4c3ab802501ca 0xb62018862800b 0xedc3c7846f0845 0x94425a40338d82)) (q (w 0x1b82022c045000a 0x1f22026c01304a2 0xedc3ca80950922 0x95c16180cd0dca) (w 0x940028045009a 0x98a026c00504a2 0x16f2030c2c3019a 0xedc1fd88cf019e))) (q (q (w 0x18434c861707da 0x13434a87d1052e 0x4c0128005008a 0x11628086aa800b) (w 0x14ba026c87909ad 0x7dc44340618742 0x2561d48950811b 0x1c6c27583ed0e25)) (q (w 0x2b60a587be812f 0x31e0c380c5829a 0x33e11780c98042 0x2b62ee841f0159) (w 0x265204bc4fb012d 0x94436c40d38d82 0x8bc01080c701ab 0x132c0198712818f))))) (q (q (q (q (w 0x5cc2ee808100fe 0x1b0438940338042 0x22cc0bb891081af 0x29c05186510bba) (w 0x1b6206ec02102ae 0x3405980e984a6 0x214c2ee40ff8042 0x37406b843501fe)) (q (w 0x15bc28b80330d1a 0x21c0ab80c70452 0xce11786c30042 0xcc063c0970e31) (w 0x25c40a87188067 0x6b404bc0330e16 0xeec42a40cf819e 0x25c23680c681af))) (q (q (w 0xce019870b019e 0x1ff4388839909ad 0xed41b782d70fea 0x184385871307da) (w 0x5ec14486f1040e 0x1944040807b0032 0x17dc2b7879d0142 0xcc0ab82290f1a)) (q (w 0x6ec11786c3010e 0xfb41da878680c3 0xe8426b407b8e26 0x62403d870b012f) (w 0x20400c81bb00c2 0x842ee80a10ca2 0x55c114878d0bee 0x186043822f0d86)))) (q (q (q (w 0x132a03dc36d09b5 0x1fc04084e70872 0x17740c4846f00f6 0x18438c822f0042) (w 0x6b403d84e68103 0x1c64019808103a2 0x11a4069407b80c2 0x5ec38a896b0e2e)) (q (w 0x1c6403d871b0542 0x8a42b7879d00c2 0x8bc361808702ae 0x842ee80a30066) (w 0xdac2734061818a 0x1094064407b8996 0xa82040c22f00c2 0x5dc0a5843d00f6))) (q (q (w 0xefc2ee84db083e 0x8bc01080a1014e 0x1ee04087150066 0x98c3ca827f053d) (w 0x7340e8807d0e26 0x22cc06e89110166 0x8a4385856f0a2e 0x1c7403d865101ae)) (q (w 0x21c0ab80810e2a 0xcc11786c30042 0x6ea03dc0610d1a 0x60c03ec1d111ce) (w 0x1c6401080b3001a 0xcc117806100f6 0xe641d387108103 0x6406e84d70e16))))))) (q (q (q (q (q (q (w 0x1e342fb856f0a2e 0x1a3403d87190452 0x8bc361815700c2 0x2040198101010e) (w 0x28405640818ca2 0x612040c0210102 0x1ec38c808100fa 0xce117803300c2)) (q (w 0x24438783f30ce5 0x4c33340618132 0x244446a407b8eb6 0x6f4154407d8d56) (w 0x1ec2040c287025e 0x125c20c40a1840e 0x2b610781748147 0x68a062c7a10d55))) (q (q (w 0x139441e40c782c2 0x139c064c7d10876 0x33e26d871307da 0x34e24d819108a1) (w 0x244378828b0ce5 0x3761108229040e 0x10c207fc0410dfd 0x40624781cb065e)) (q (w 0x24dc19689c50efd 0x1c7408783090d82 0x43e3bc86d50e0e 0x1be4059813301e1) (w 0x43c1fd85bd10c6 0xa5c14487cd0522 0x1e54275847d0926 0xed41a9878713d2)))) (q (q (q (w 0xe6420b410f87da 0x1c6432887170e2a 0xbd2089c7110d1a 0x43c29341238f3e) (w 0x1f940e5410f876a 0x4960b081f7044e 0x2095c0b905fd 0x61be837b0172)) (q (w 0x20614380810209 0x4163bf883f0ed5 0x149a097c1f702c5 0xa1427541338156) (w 0x5460438526829b 0x7020adc3dd03c5 0xf4413e827b02a6 0x1eca0a9c4f709f2))) (q (q (w 0x57e24685150a8e 0x190a0b1c555093d 0xc4017886f0af2 0x1874032806300ba) (w 0x13ec126863a805f 0x17627f863e8063 0x1892031c2410c39 0x187431f805d0062)) (q (w 0x243aa85928063 0x17630e800b0006 0x2402e85010bb9 0x242f7800b0006) (w 0x22a02ec00b0006 0x7ec07f863706a6 0x185c08784e70c4e 0x93430c82510bba))))) (q (q (q (q (w 0x17a431a824707da 0x2402e863b04a6 0xbc30e800b0006 0x934312405d8062) (w 0x2c12985e90026 0x172404f87fe80cb 0x16ec00c82070496 0xabc2f886191056)) (q (w 0x18ec280862500c6 0xc4017861d00ca 0x242c9805d0b96 0x242f7800b0006) (w 0x13da001c00b0006 0x111c1824009855a 0xbe22384748017 0x412018c447060d))) (q (q (w 0x117c082405d883a 0x19622e810480c7 0x412045c4630209 0x1194082416d88ce) (w 0x5ce230810482e3 0x4120bac1970209 0x128408241778842 0x5ee180810482f3)) (q (w 0x4120c1c19b0209 0x212408241858fae 0x6264218104830f 0x4120c6c8a70209) (w 0x24c40824197923a 0x67649b81048337 0x4120cfc9830209 0x178408241a78f22)))) (q (q (q (w 0x6b63b981048357 0x412003c0070209 0x111c0a741498292 0x6be24c8104829f) (w 0x4120d9c99b0209 0x1e3c08241b78fba 0x44e2238112820b 0x20fa0dcc44703c9)) (q (w 0xc00741c1888e 0x7261cf84d6801f 0x73602e81730885 0xaaa033c00300cd) (w 0xc3d741d18006 0x766001881883a7 0x21ea0edc0031059 0xc40841df8006))) (q (q (w 0x796001820083c7 0x2c20f6c0030801 0xc05240b18006 0x7c600187c4814b) (w 0x2ca001c0030101 0x124447340218042 0x2ce45685568103 0x1da20ffc2530dc9)) (q (w 0xeec0ce88550716 0x145c3ce87f10e6a 0x2440b089cb0ade 0x197426a8713004a) (w 0x1acc4f5867d03fe 0x54a100c7711002 0x200410082ad050a 0x8e403141538ee2)))))) (q (q (q (q (q (w 0x1cd405988b28403 0x2ce0b081f3040e 0x67406b80750ed1 0xe8c38980250166) (w 0xb6432e84d50d66 0x1dc43b781ff02a6 0x644035810c804b 0x3e416481a91202)) (q (w 0x1c4c46589a712d2 0x145c2bf83d70522 0x1e4c27384e90a32 0x11f424285710ade) (w 0x1a644e081690446 0x136c42a84730ed2 0x18cc3a283bb033a 0x197404881c5040e))) (q (q (w 0xb643e6867d03fe 0x269c07f40b382a6 0x1da207cc7350342 0x1c4c00280f90102) (w 0xb6401280b30ff6 0x1dc40ff865d02a6 0x6a2012c76f09aa 0x1042b7851703ee)) (q (w 0x66a040c1611396 0x94c13081490f6a 0x6140b989a5078e 0x7fc32e40b380ba) (w 0xf1c0db40f98026 0x1d4407c843281ff 0x7dc0634025804a 0x1da43f586b2818f)))) (q (q (q (w 0x72207cc16902c2 0x9ea086c78d0bee 0x3e43b7414983a2 0x7244a1858f0d32) (w 0x21d43a880990032 0x1db207cc0250eda 0x3e607c80250a56 0x1c4a0a9c0251109)) (q (w 0x1dbc0a983e91016 0xbe4224419b81f2 0x17ec4c388b283a3 0x272a0ffc65d0e6a) (w 0x135c04386010ae6 0x1e1c176838d108a 0x80e1a983e90032 0x80c10bc49309cd))) (q (q (w 0x5841f4801903fe 0x13e20ffc6b303ee 0x1edc201802d106e 0x81c297838d0f12) (w 0x1dc40a6881d0dfa 0xfa438981ff042e 0xb6359816106a6 0x227c218838d12dd)) (q (w 0x1a642c7871283ff 0x54c0cd876d005a 0x963b7802501f2 0x132a016c7df09ad) (w 0x90437240f980ba 0x140438980250d9a 0x66e4a2885c82a7 0x1b32101c1a10009))))) (q (q (q (q (w 0x54c3b680250882 0x54e20181e8804b 0x89a0bbc1770f7d 0x11c43d141e98a2a) (w 0x7a62a381e8842f 0x2652076c34b01d9 0x87e27d876d0746 0x92113c39712a9)) (q (w 0x4c3a04025843e 0x940e0874c843f 0x8be1e280248383 0x97438680050e99) (w 0x98432b81a109aa 0x90e12986de847f 0xbaa137c3c10049 0x93436f4271928e))) (q (q (w 0x5cc435874684fb 0x1a4c2af80250d82 0x1d040ce872f047e 0x195c13e870d0026) (w 0x9214fc1c10486 0x8d401242a18d82 0x167c18983970e86 0x98c19b8335053e)) (q (w 0x1cbc020874d043a 0x1c340098741033a 0x8fc34981c104fa 0x135a11ac2430cae) (w 0xe8402083130a6e 0xe141ff874c847f 0x1d0436f83510186 0xe541cd80250e86)))) (q (q (q (w 0x17fc26b8243871a 0x1d2411f86570b36 0x6419a8337046a 0xa7e06186de84fb) (w 0x1d0c1a883ff070a 0x8fc1218656854b 0xcd419b82350e92 0x14bc3a442438032)) (q (w 0x56413842a7846a 0x13041a782a702d2 0x941dc82a506f6 0xce419b835d0e9a) (w 0x62c38f83250c52 0x1d2400c84d70bea 0xa7c1d84271846a 0x1d0442b80250e9a))) (q (q (w 0xe42fa818b04e2 0x90c18984d7061e 0x6411f865704fa 0x8d43a48337066a) (w 0x8d42808748847f 0x9c627d874a8487 0xe5412d89c90cad 0xa1401486f70e86)) (q (w 0x67c275867703a6 0x1d343a5881d07da 0x1a4c0e0801909f6 0x8d43a48025047e) (w 0x1bda014c2430e1a 0x21343d3874d1116 0x17d4300818b0ae6 0xce400c80990392)))))))) (q (q (q (q (q (q (q (w 0xe6c121870d004a 0x8d43a480290e82 0xa412d86568053 0x8fc34982430e1a) (w 0x8fe1f280248053 0x1cbc3a0810f0049 0x13442b410f8052 0xf940f68913071a)) (q (w 0x643a6819f03a6 0xa43978025021e 0x1360e082350e92 0x92087c3b50049) (w 0xedc012413d827a 0x74e1d68024833f 0x920f6c3ed0049 0xfc401242438772))) (q (q (w 0x4ee09d802484b7 0x9209bc1370049 0xffc012427d87de 0xa961fd8024853f) (w 0x92153c3fd0049 0xf0c01242a9868a 0xaf61d580248557 0x92160c3af0049)) (q (w 0xf8c01242c5874a 0xb261f38024858f 0x92168c3f90049 0x4c40124135826a) (w 0x50e0a180248263 0x9209fc13f0049 0x101c01242d3881e 0xb86204802485bf)))) (q (q (q (w 0x92178c40b0049 0x7b405b4025881a 0x2a61de80a8816f 0x273a068c48701a1) (w 0x6409042fd89a2 0xbfe24388a48243 0x1f6a0afc16102bd 0x13602686c7047e)) (q (w 0x87a180c23f09d5 0x96426d86570776 0x1d2411a816d0d8e 0x1c34280804d0e1a) (w 0x91c36f404d809a 0x1cbc01486c70e92 0xa343868501009a 0x1cbc01486c70602))) (q (q (w 0x9a014c1c1009a 0x1dc16f404d83d6 0x13ec3a4407785c2 0x706014874b046a) (w 0x1b1c12a84ff0e19 0x706014874b0382 0x1d22014c02904e1 0x26a014c0290382)) (q (w 0x6fc417409b86a2 0x454078814500ce 0x83c05580af045a 0xdc403b83d5001a) (w 0xd4c16382e1014a 0xf2c1e7836e801b 0xaa40a18024814b 0xa7c1608382822b))))) (q (q (q (q (w 0x192400986aa837f 0x87e123864c8383 0x8d6337809f0dc1 0x9c6129825f0db1) (w 0x722182c5ab0ead 0x106a183c0990f56 0xa4287430f8052 0xc6601485a48627)) (q (w 0x141218fc0290a95 0xa447643258052 0xcbe0148426865b 0x142a19ac0290fa9) (w 0xa416d43378052 0xb5601482d485b7 0x11fa19cc0290f2d 0xa4015433b8052))) (q (q (w 0xae0e984da8053 0x3164e580c50ba1 0x1ea41b0834b11bd 0x19cc04f80c50ae2) (w 0x354346838d07d6 0x239c27383d70e1e 0xd2c1c78360868b 0xd341e68710869b)) (q (w 0x136c236870b0016 0x1a3406285710f52 0x139c1eb870f01aa 0xd164738345030a) (w 0x1841afc0e90ca1 0xd7a030c4e7068a 0x9bc42a43458132 0x1a321b3c70b06c3)))) (q (q (q (w 0xd141b3808101aa 0x1b0c03084910d56 0x67c067406186be 0x186030870f068b) (w 0x7ec0fc80050d79 0x1a8c23782a083f3 0x135400980050eb6 0x1cfc04388e886d7)) (q (w 0x35c0f6819f086e 0x1d6c35e81610542 0xdac26a81f90026 0xdbe1b0873086db) (w 0x12b424a82a509e9 0xdee1b684d503f2 0x1abc0b088b306dd 0xdbe26a81f90026))) (q (q (w 0x67c043843709b5 0xdf60b0822903da 0x10411381530d61 0x35c005837d0d5a) (w 0x15cc2af859906de 0xdb41bd85eb0bca 0x29206bc06106d6 0xb7c27384db0876)) (q (w 0x29619e81ed033e 0x209c294850905b1 0x22405b867900a2 0x72c11480170122) (w 0x155c2b0878d138e 0x1cc419f83411166 0x1abc002816106c2 0x2943ad862b0e42)))))) (q (q (q (q (q (w 0x1840fc801301ae 0xc6200bc51d09aa 0x132a052c2e70b1a 0x24404040d7841a) (w 0xd4c16387868103 0x9bc0e9830282a7 0x54035832c83f3 0x219c0e581390202)) (q (w 0x15bc28b85650f3a 0x19a16cc1690bce 0x1d6209ac1350286 0x91c37041438602) (w 0xcb614b83008633 0xce20a1c4fb0285 0x13ec3ac433d81ce 0x50e0a181cf051a))) (q (q (w 0x50e0a183190ead 0x6140fc826f000d 0xc6611f84e6800f 0x1c3a09dc13b00cd) (w 0x74c1c1434189fe 0x7400d822886d7 0x7627d87848037 0x22c21b6c4710ff1)) (q (w 0xc043c2416b82d6 0x5b44de877886df 0x9bc26d437b88da 0x1b5435e820706f6) (w 0xa1414682910e0e 0x522142c78506de 0xc02a805703c6 0xe14082c901de)))) (q (q (q (w 0x60202bc2e30671 0x27604e82e50416 0x1152077c49f0959 0xc242128149833e) (w 0x5f410b41818f0a 0x90c0f687b682fb 0x45e08b80668417 0x85e09b82a505c1)) (q (w 0xa36431827709f1 0x921b7c2a905a5 0x4421bdc13f0552 0x77c0ed811183d6) (w 0xdf627a84f903b7 0xb821c1c1c50539 0x27c427a807703b6 0xd5400741db8582))) (q (q (w 0x4fc08c8066870f 0x54e0878152827f 0x124a1cdc2c510fd 0x743c143a3838a) (w 0xbbe1778756874b 0x9ca1d4c5b30da9 0xbc2139c4bf096e 0x1a7a1d5c2a5047e)) (q (w 0x143c143ad849e 0x1ea43ce8362875f 0x1a7a1b1c5710ade 0xebc38c43b18492) (w 0xeb61d686630762 0x6da1d7c4fb0cc9 0x94c32441b784de 0x222435c82290122))))) (q (q (q (q (w 0x271435443b18d4e 0x17542b983b10966 0xece35a847d05ea 0x1abc0ce87f10d59) (w 0xed635586490382 0x1d8435783bf0809 0xed407f813905ae 0x179c2b785170f3a)) (q (w 0x12cc33586a90526 0x222435a86b908fa 0x24a417043b78766 0x2444433830b061a) (w 0x2541bb86b101be 0x1d8425e86af077e 0x1ab409c842b05ae 0x6423e83b501fe))) (q (q (w 0x239435c88890d6a 0x15bc0c585170f3a 0xecc1db83b10ad2 0x1af204ac6b909ca) (w 0x94c35340df8406 0x20f207fc6490d72 0x96c10b430b87d2 0xc7c05d85c4842f)) (q (w 0xe5c17d837f05fa 0xc3627f86aa85fb 0x1a9418680170d75 0x1ad40c286a7048e) (w 0x3340e086af033e 0x1fb2186c6b901fe 0x239c04a86a5045a 0x37c34281ed0fa2)))) (q (q (q (w 0x3340e086af033e 0x109435c86ab01fe 0x13fc35d4095861a 0x1ae447280950d56) (w 0x37e06488e6812b 0xdb207fc2c706e1 0x8343df41c1883e 0xc3615284f8845b)) (q (w 0x2521b6c2c512a1 0xa942d04045808a 0x1a9c35e8045012b 0xdfe16382e0808b) (w 0x3210cc41f0431 0x4540ec400d854a 0x45615e829f13e2 0x1baa0ecc16f0861))) (q (q (w 0x642d343b1875a 0x4ee098813a8767 0x1c121dac4910631 0x1de21dbc2810522) (w 0x1c0c1b943a98752 0xee6148804486e7 0x11f424384b10089 0xefe1d184e6877b)) (q (w 0x94c35f43c1847e 0xa0614080448787 0xb1c03b81df09f1 0x252c48a43c5854a) (w 0x134406d853d0316 0x98c1e286c881b7 0x1b0c1018013019a 0x4c364819f09aa))))))) (q (q (q (q (q (q (w 0x25435f43c78d86 0x174c0cc43c7878e 0x134417d818b0bae 0xf1c1e1864a8797) (w 0x13ec36943c38daa 0xc5c16f43c78da2 0x254414f87bd062f 0x1432343cd83da)) (q (w 0x196c009874e879f 0xf861c9872687a3 0xb820fcc1f90309 0x6d423d43e3871a) (w 0xa7c0ed41b5893a 0x46e1e1811a83b7 0x7021f2c2510c99 0xd541c38303034e))) (q (q (w 0x13bc02241c186a2 0xa74037864c86ab 0x71427986670602 0x1be1bc80f3043a) (w 0xa76068879f0141 0x18c1a3823900bd 0x4ec02e817305e2 0x13e427a81eb004e)) (q (w 0x193c14e865f054a 0x1bc322825b104e 0x199c18483790606 0x9c0c2405f89e6) (w 0xadc326406f83d6 0x1bc32f829d064e 0x74c14f89f109ea 0x199c26a805f0cb6)))) (q (q (q (w 0x1be123800680bf 0x191202fc05f1179 0x179c409832709e2 0x175412385730c96) (w 0x191c31881650c9a 0x136c32f8473090e 0x195413781b710aa 0x17e33384d500be)) (q (w 0x196409dc3a311cd 0x239c26d80c900be 0x17e02f8659033e 0x17c064c3b50089) (w 0x114144830086f3 0x42a1f3c05f076b 0x42e1eb825b10fa 0x191442c83630f4d))) (q (q (w 0x139c275847d0536 0x193c02f80450216 0x195416e838d07ce 0x74c32d834b04de) (w 0xde432f819f0cb2 0x96e19680448217 0x7ac08b405f80be 0x13e427a82e100ee)) (q (w 0x192c085823f054a 0xdf202fc66700be 0x198a085c2e100ee 0x17e328805f0a02) (w 0x199c15285a10c99 0xa5c022405f80be 0xa5e24382d8822f 0xd62196c05f0cc9))))) (q (q (q (q (w 0x1f443a7875b022a 0x1c3a08ac39f0522 0x1c4438e870b079a 0xe7c1d0838d022a) (w 0xa460a186c8822b 0x206a099c2430265 0x93c346405b80b6 0x6f402243598db2)) (q (w 0x640868702837b 0x7d601d81f486c7 0x11214ac2950089 0xa3c0224287850e) (w 0x5fe0bf8044851f 0x112144c2890089 0x7140e143798922 0xa6e14d80448387))) (q (q (w 0x11202ac0550089 0x71442342b5856a 0x7960f2804486fb 0x1121d0c1c51221) (w 0x1adc02243cd8fd6 0xfae3e6804487cf 0x1121f6c7a10089 0x14c02243238646)) (q (w 0x2b6056804480a7 0x11203ec1c500f9 0x7144bd43ef8ef6 0xfce400804487e3) (w 0x11200bc1c5002d 0x7141d440038006 0xea61db8044838b 0x1f42022c1150089)))) (q (q (q (w 0x96410f4115822e 0x87c00986d8843f 0xe1a10fc24704aa 0x67c006417f82fe) (w 0x3601e821f0286 0xf6056817f0461 0x64a056c5f306ea 0x6bc2a781b5092e)) (q (w 0xce425d84bf0d1a 0x3140ab815d0a0e 0x23c114801b0446 0x18042fc85d70ae6) (w 0xf6c26b82d70bea 0xd2c2d78391005a 0xde423e87090c46 0x6427d871b09ce))) (q (q (w 0xf52062c5010ce6 0xa941ab89f104ee 0x1c3c04f80c48287 0x19cc0a18711051a) (w 0x1c6c15283010516 0x316280871d09f6 0x50e32a80130e61 0x5840f988f10351)) (q (w 0x1994009875882bb 0x63e0c7868882ff 0xb8c1ec8975085d 0x20244c741938916) (w 0x16d42d885730f3a 0x263a0dac16f091a 0x165426084bd0b7e 0xb7404c816f036a)))))) (q (q (q (q (q (w 0xb5c18a41b5891a 0x6444d985da843f 0x6c17540d381a6 0x166c4aa83110652) (w 0x6e2ab855d0f1a 0x2241a788a101b1 0x51c0b38985066e 0xc4c2c6801b0fe2)) (q (w 0xe5c009812d024e 0x7ec00c804101a6 0x1a0c0cf83c48037 0x93433980130cf2) (w 0x4fa044c6450cde 0x94c337412783d6 0x140434040898112 0x10b2044c6730112))) (q (q (w 0x5da02bc4b700ae 0xd4c07c412d842a 0x22404a866e828f 0x7bc0ca40898d06) (w 0x243c0b1819482ef 0x181c04681d503ba 0x59430085f70abe 0x1404225408d890e)) (q (w 0x4f609e808882c7 0x75638e82410ddd 0x75210ac88d0111 0xf9c044416382c6) (w 0x7dc0b0804e83ab 0x82419d842a809f 0x19040b48225097e 0x58c36a80910e5a)))) (q (q (q (w 0xf7404f81e88463 0xde400b866684ef 0x1b544738253030a 0x20439f401782c6) (w 0xa160b186d5050a 0x27ac4e580910111 0x1d42ea87070ae6 0x60439f819d038a)) (q (w 0x1ec0cf80170ef2 0x26bc3c282530cce 0x1b5416185010f06 0x7fc3bc407582c6) (w 0x239c1d3835108fa 0xe643ad876703da 0xa143c184d70392 0x1cfc0b0801909c2))) (q (q (w 0x17dc2b7879d0102 0x1b5404889cb0f1a 0x9341d2418182c6 0x60603a871d0302) (w 0x1c740c0824b0ccd 0x16c1d2418180ea 0x22403a871d049a 0x5b422a405b8302)) (q (w 0x11f43bc8707138a 0x1f4447380170512 0x94c03d82a1033e 0x58c36a824d0e3a) (w 0x9344d7401780b6 0x8c200bc0170f0a 0x17dc2b986071242 0x135c3bc875b0c02))))) (q (q (q (q (w 0x2441d283cd0fa2 0x92c14080890cce 0x1c7402d80190006 0x1b5400b87830a02) (w 0x5a4183400382c6 0x1f4433387790eb6 0x641dc824b079a 0x81c00e81630daa)) (q (w 0x1e0c280871d00b6 0x760b186d5002e 0x199c1cc80450749 0x74383824b0006) (w 0x5c3c185010e3a 0xeb2001c6ef00b6 0x92438e850104a2 0xe00186a30dde))) (q (q (w 0x70200bc27d0111 0x5d402e81ad1082 0x22200ec1b302e2 0xee4180405b93d6) (w 0x1ee147808880eb 0x37e0cf80df09b5 0x222053c0a70111 0x23ac0444137826e)) (q (w 0x60600c84d682c7 0x1a340d6c2410d11 0x9641e741c18a02 0x6b434680030d3e) (w 0xf3c00141ad8382 0x70626a82550d1a 0x2bc04441c584b2 0x7fe1868002815f)))) (q (q (q (w 0xa118c2a50005 0xf0c368427d89f2 0xa261e88710850b 0x1c2a146c1cf0ead) (w 0x13344bc41438286 0x5bc1cc889e851f 0x1054240842a85d7 0xc563d683728623)) (q (w 0x1b22086c10d0aed 0x138a194c0930122 0x42a19bc3d90916 0x1c6a085c2c7054a) (w 0xe6c001417f82fe 0x1960c180648673 0x820c1c2c90111 0x52c302807f0456))) (q (q (w 0x1fe08380888043 0x1baa083c2b70005 0x90c07f422b848a 0xf2055c0ab06a6) (w 0xa5a01ec3710b3a 0x2400140ff83f6 0x87419482288013 0xa36161828c852f)) (q (w 0xbd421684850149 0x23d439881b70826 0x145c3ce89010fe2 0x14c04482970ade) (w 0x7ec0b484ff0eb2 0x80c00683c3079e 0x1c8406685010eae 0x1b82029c7530006))))))))) (q (q (q (q (q (q (q (q (w 0xca63ab82c984a6 0x1962029c0530cb2 0x2f419a433b8592 0xb0c0e78052817b) (w 0xb0c1a0875880a7 0xca62808328839f 0xb6405b8827064d 0x1404080b78112)) (q (w 0x6dc39883290cb2 0xc39081cf0522 0x1d5c24382c307e2 0xb6602987530a02) (w 0x196434a8297016d 0x1c840e7825304a2 0x5bc161848707e2 0xe2c2ea85730dc2))) (q (q (w 0x14043ab82d90ea6 0x15e2029c29100a6 0x9fc013808303ce 0xadc4cb89f10372) (w 0x2444c28542804f 0x57403487e30626 0x2e405d81df09fe 0x9c19380db03fe)) (q (w 0x10406983970dc2 0xbec00d801903f6 0x109431583610e62 0xc148800500a6) (w 0x1d3c26a82c90cb2 0x14c427c401b8e42 0x6c00581d3053e 0x14c00183610dc2)))) (q (q (q (w 0x1c11c830c8037 0x5cc02e80630406 0xc029801b03f2 0x6e164865909aa) (w 0xa1c0444027851a 0xd74177802080a7 0x25400140218296 0xe0c18080e480d3)) (q (w 0x3cc10e80690e32 0x3dc03680f48107 0x9c009805e80db 0x67c1e28262812b) (w 0xc1618775016f 0x9cc21540bb86f2 0xf5427c80e30546 0x7843ce8353054a))) (q (q (w 0x179c0b485690ade 0x6841f4821d0176 0x11f402f8003000a 0x2ec1f783268177) (w 0x22205dc8e707d2 0x140405d40d387d6 0x2ee0098027019a 0x36e00982c7004d)) (q (w 0xb0c001819f0215 0x14043c08013004e 0xe8c05d40e389fe 0x38c009802711ce) (w 0xdd41c6821e81cb 0x3f42cd82e10756 0x22cc044855d01f6 0x58439d80410102))))) (q (q (q (q (w 0x54c1a987d103da 0x39405b82a510c6 0x68407180bb03e6 0x9c2808003000a) (w 0x87416180cd0026 0x1ecc04f81d4800b 0x26fc11a40b78446 0x2dc02383ed1396)) (q (w 0x2fa05bc0df0036 0x76c0df83d70692 0x21dc05e830e8177 0xe3c17d83cb0146) (w 0xfc01c80bb0dc6 0x13c0d486db0322 0x641618161018e 0x62c0fd800b0006))) (q (q (w 0xe604f861b0bae 0x11dc1c481eb08a5 0xd34371829f13e2 0xde41f684e707ae) (w 0x6c161809f0072 0x250406f80b30016 0x1ea42b4822f0006 0x15bc2b285170ae2)) (q (w 0x22436e8253016e 0x2504129822f042e 0x94c344401b8006 0x17c130801b0073) (w 0x1421f401b800a 0x12d2027c01b007f 0x6e00d804f04a6 0x13e36182eb0e21)))) (q (q (q (w 0xd1a013c0270e1d 0x34115407380e6 0x2de12b81c08167 0x56a05dc2ab06f5) (w 0x95c03740bf813e 0x29616780a480df 0x37203ec00500f9 0xe6402240c7800a)) (q (w 0x376006826a808b 0xbf2000c3810001 0xabc00140df89a2 0x396156800281c7) (w 0xa07ac1790005 0xac400140f7857e 0x3f6159800281f7 0xa085c2bb0005))) (q (q (w 0x13d4001414b8572 0x3ae07580888007 0x2220a9c2930111 0xa0c044415b8532) (w 0x5e6145808882bb 0x22202ac0550111 0xa6c04441318262 0x6fe14a80888373)) (q (w 0x3c2044c1030111 0x3cc0a240f181e6 0x1dc098806681e7 0x5842ad410385c2) (w 0x664388413180fa 0xdaa0a2c3f505a2 0x13413e419985a2 0x203409c404d8006)))))) (q (q (q (q (q (w 0x1a3436181690132 0x24fa0e0c00d01aa 0x35434686c302d2 0xd44ee41cf801a) (w 0x12fc1908063044a 0x10ac0b6817b0822 0x2640b481cf05ea 0x1a34449870b04de)) (q (w 0xb5c00680d50d86 0x4ac16a40638382 0x1e7417a842b065e 0x642b4856f0316) (w 0x4ae1c9889302d2 0xb8c03187110452 0x1c2431181c105ca 0x34361809902d2))) (q (q (w 0xe22031c0d50d1a 0xc11d849503a2 0x1c420b6c2d104fa 0x98c0b684e70dea) (w 0x1ea413781b70826 0x8942b485710bae 0x1c6c1de86f1040e 0x1c2c031847d0906)) (q (w 0x6406680991126 0x1a3400686c302d2 0x9ea031c35f01aa 0x80413e416d87a6) (w 0xac00382310606 0x17406a835d06c2 0xae031871502e6 0x1c520b6c16d0995)))) (q (q (q (w 0x5b20e0c06306c2 0x1bc41098053020e 0x2643c680bf0f4e 0x19441ce800d0d86) (w 0x2fe0e0870b04a6 0x89c051833f01bd 0x1c24388834b05f6 0x74c1c440a38032)) (q (w 0x51406c80b50146 0x17642dc853f0b2e 0x104098839d017e 0x1b0c12986510132) (w 0x1c2c06a868d001a 0x1c6c01581c10016 0x1c5400680610db2 0x32438a406180c6))) (q (q (w 0x14c37840a380c6 0xbec46e812107ba 0x13438883f50696 0x131420880190332) (w 0xac184800b00c2 0x1b0c04c80a30e36 0x53a05fc39d001a 0x1b6437880b5020e)) (q (w 0xd2c17d812107c2 0x104400c81990e22 0xc240058061098a 0x3436180990056) (w 0x2fc06a868d0082 0x2e1af80a30e36 0x2c07481310ca1 0x354346800d0d86))))) (q (q (q (q (w 0x2e031871506ce 0x6e40bc80a10de1 0x1861a985508057 0x67c005802707d2) (w 0x5a4209800b004e 0x2861dd897080c7 0x9c05080cf08a9 0x2c013819f0016)) (q (w 0x2c0cf80268143 0x1c5403186c28147 0x6741dd8855048e 0x284346800b004e) (w 0x2c01381490db2 0x18e0058027068a 0xdda050c2d70615 0x1fb205ac0a7002e))) (q (q (w 0x8c402640bf858e 0x2c05f8026809b 0x28c0c240c98146 0x20c409c40cf809a) (w 0x33c17b40df82d2 0x33c01187ec819f 0xb1c051800b004e 0x672011c00b004e)) (q (w 0x2c0138023009a 0x2c0ce80268047 0x41434640cf809a 0x1b0c05181e902d2) (w 0x1c6c2418087001a 0xcc0e6871500c6 0x13400580270192 0x42401440e98046)))) (q (q (q (w 0x219406c81ef03fa 0x1044598397034a 0xf5c4a887110ca2 0x243c28b85710a8a) (w 0x10ac25f80cf0e16 0x3a4114856f0f3a 0x1c6c24180870146 0x354346816900c6)) (q (w 0x73438a800d0d86 0x2c01380c90066 0x2e1388023009a 0x82c054812d0bb9) (w 0xe54013870b03da 0x13ec26b871b0722 0x64114878d0bee 0x140a011c00b0e32))) (q (q (w 0x18042c48573011e 0xb426b832b05d2 0x9c1a583910b5e 0x1c24311870b0312) (w 0x1c5400587190032 0x16bc1eb80c48053 0x88c10386f10e2a 0x6426b86010ae6)) (q (w 0x3e2019c00b0e32 0x6ec191837906d2 0x81438a8033004e 0x15cc11182070de2) (w 0xa41ca84d70c02 0x56400587190032 0x55c0b4816102ce 0xecc01340238046))))))) (q (q (q (q (q (q (w 0x1e342fb88e70053 0xfb437882070446 0x1c641bc81970e16 0x1c540b081570016) (w 0x2c38c81bb02d2 0xd44014870a8067 0xb441c683850356 0x8a43c685f709ae)) (q (w 0x8c38880c30066 0x1b6400587190032 0x6ec12181510047 0xd52014c00b0e32) (w 0x5a40b087150372 0x227c11883e28067 0x1c640dc84ed08fa 0x1c42031c9ef0016))) (q (q (w 0xe341c882e105a2 0x18a047c00b0e32 0x1bc4062871505fe 0xcc047852f040e) (w 0x4dc27d871b13de 0x8c0148027013e 0x9b2011c00b0e32 0x8e0d080230016)) (q (w 0x35a014c0e304f9 0x3ec033403380ba 0x5bc440406381fa 0x2a616880028147) (w 0x257a011c0230d19 0x18242b980c58b9e 0x1e4c06240c98c1a 0x7e00f807e818b)))) (q (q (q (w 0x2bc0df80170079 0x3560bc84ea819f 0x9e206bc01f0169 0x67c05f40d9837a) (w 0x25c2e6860281d3 0x1408d40978082 0x13ac1d1811681f7 0x9c05887f709ce)) (q (w 0x84400782c30026 0x27a2058c0fb041e 0x84400784c9033e 0x83c1618013004e) (w 0x13ec37540fd81f6 0x83437680fd020b 0x2c606d80b101f6 0x30206dc2d104f9))) (q (q (w 0x9ea060c2c1054e 0x362075c05301d6 0x42c07540d98296 0x34280877481d7) (w 0x2b4087801e81fb 0x7e05780cf002e 0xb340f282a704f9 0x1c5412086e6819f)) (q (w 0xe8c03a40fd81fa 0x8c417041098632 0x18e03182cc8217 0x4d2086c0190219) (w 0x6e40b1411781ea 0x197c12986e68237 0x1c5407e86cf000a 0x14043ba810901fb))))) (q (q (q (q (w 0x3c2084c1090e2a 0x7fa090c2e10232 0x394067412d820e 0x3a605380e8819f) (w 0x4c600b82a90c21 0x3f63ba844f01f9 0x42608484fb0eed 0x5c12180a701ad)) (q (w 0x3f608480fc81af 0x396072815d04f1 0xa040048117019d 0x42615380288013) (w 0x2a208bc18305c1 0x13fc0054145892a 0x52e27f87188293 0x53e27d81498292))) (q (q (w 0xb8407082d10195 0x38600587188197 0x1cea0a8c1b909d5 0x60c03f415984a6) (w 0x21c02ac06700aa 0x8a402980d901d6 0x8141038573064e 0xb7442e80df0baa)) (q (w 0x46c39e405382d2 0x364075805482bb 0x8840438327040a 0x1560b482291076) (w 0xb4403f87d90ec9 0x8bc16982e100e6 0x1ea40c184ed0f02 0x14c23e80550ae2)))) (q (q (q (w 0x4dc059828502ba 0x1560c1810a80a7 0x14c0dc8781045e 0x152029c0fd026e) (w 0x14e09b80530556 0x5c07481510f01 0x14e0a78053004e 0x53c029811b0d41)) (q (w 0x15612986ec80a7 0x1fc0bc80738f02 0x8a441d8087064e 0xc9a03fc1650ae6) (w 0x10a439e80ff01aa 0x12403f85d501a2 0x121c06285630396 0x4dc0c181f302ca))) (q (q (w 0x1fe0ad84ea8093 0xa1412c82150f01 0x60c09b810a810f 0x3f404380490556) (w 0xc9c10380de8093 0x1cc473805b08fa 0x9c12180b505ae 0x21c07e80530092)) (q (w 0xefa024c0e1029e 0x14c02486a113de 0x46c38d4049829e 0x14e0a780490a02) (w 0x3f202dc4af0091 0x4dc4f7808f05fe 0x14044f7807f0d86 0x1b0c2b9802a810f)))))) (q (q (q (q (q (w 0xb5c21885010baa 0x121c12180b50fa2 0x27bc03f8087004e 0x14c0b2804900b6) (w 0x1404346402b81fa 0xae024802b00a7 0x3841ae84ff02fd 0x10c44a2873a8093)) (q (w 0x43c0ab82d703f6 0x24240568663135a 0x2bc0df800d007a 0x124013801701c2) (w 0xfc142403d81fa 0xa1201ec0e1007a 0x27bc02f807f000a 0xac070803d007f))) (q (q (w 0x202dc4fb007b 0x21e267828f121e 0xc1a02dc05b0e35 0x9c00c81690d16) (w 0x13b43e886c308fa 0x27bc0dc804500fe 0xf4015865100b6 0xf601e850101fa)) (q (w 0xcb4002893b0509 0x38401f81490f02 0x16e27d803f8056 0x9f415e81eb0205) (w 0x25c16880a90e16 0x1b0c2438019009e 0x1c6c4f7807f0742 0xf4015865100b6)))) (q (q (q (w 0xfa01ec0fd007e 0x1a1a01ec03d0a02 0x1a343238005035a 0x382015c02b007a) (w 0x49c13e403d89f6 0xfe16880a905c2 0x13e0b489430301 0xaac1c8803f0e21)) (q (w 0x27c436870b009e 0x16e11f816901c2 0x90c011841300c1 0x5a411f805b004e) (w 0x16e01e871b0d86 0x8a027c39f009d 0x1f4423e80c70246 0x244027802711ce))) (q (q (w 0xf438d805b00be 0x13e07086c302d2 0x16e170807701e5 0x10c02c807101dd) (w 0x54197851f0bbe 0x14e40d481dd0862 0x17dc2fe855f0c0e 0x135c44a84170c02)) (q (w 0x121c0b284cf0722 0x16611f803e802b 0x33400a87110582 0x96c1d080e10e12) (w 0xcbc1a184ac802b 0x181c29c808d0252 0x18042fb85fd0a36 0x105c0cd84cf0392))))) (q (q (q (q (w 0x24c28982e3090e 0x16a030c39f02ca 0x9f41c4823f023e 0x1c44168817b057a) (w 0x66c20b870b00c2 0x1c2400a805f073e 0x121c1d0816501c2 0x4cc013401584b6)) (q (w 0x16344a7405b802a 0x243c25e82e70002 0x23340ee84310202 0x159c2af8607025e) (w 0x17d430085f70316 0x133c1cc809709ae 0x2c38487110226 0x3f4243816501c2))) (q (q (w 0xdb418b809a8003 0x41688339058a 0x9c0f6805b00be 0x1c6c12d83a1002a) (w 0x3f4015804f007a 0x5611f82e08003 0x1d8c39d809f01d9 0x94c371404f850a)) (q (w 0x444170405b8ec6 0x8c41f7800304fa 0x14b2030c73d047e 0xcf402b806d017a) (w 0xef431080470b16 0x104c17a818f0322 0xd9416786ed036e 0x146404f809d0ca6)))) (q (q (q (w 0x186c1a585710f52 0x7ec0d1879d11ea 0x5a4409856f0a2e 0x6dc3e084e680af) (w 0x1e7402b83d70dda 0x9940b488130ade 0x27c02d87cf00c2 0x5a440985710f52)) (q (w 0x3dc0334057850a 0xc13e80bb01ea 0xbc3d240618462 0xd403084130062) (w 0x56412981fb10ce 0x1e7402d87cf00ae 0x1ea404f856f0a2e 0x3f40b488130ae2))) (q (q (w 0xbe000802b050a 0xb942a985230085 0x243c09c81d7032a 0xe2c24389c70096) (w 0xbc0f988670346 0x16c3e785650026 0x27c2b785170f3a 0x5a440985710f52)) (q (w 0x4015828501fa 0x8bc155804e805f 0xac07e802f071a 0xc60b48812805f) (w 0x9c27f8501005d 0xf5c01f402f8002 0xb7421684bd06ca 0x15c43d4809f0582)))))))) (q (q (q (q (q (q (w 0xc42b7879d02d2 0xd402c873c806b 0x1baa01ac2850582 0x94060831b09b6) (w 0x9f40f5813f00ce 0xb4405d82c10152 0x104c0a28448804b 0x30c44781ab05f2)) (q (w 0xd401282c105a2 0x6401885690bae 0x140401580fd050a 0x9c000802f09fe) (w 0x19c11f836e804b 0xbe15580f5027e 0x428080b30049 0x17c27e8048804b))) (q (q (w 0x9c0128013065a 0x13fc00040258002 0x81c05080de8063 0x11f412183f30c42) (w 0x1cc47383a311ce 0x94018802b050a 0xae01280ab01fa 0xac01ac5010001)) (q (w 0x13fc07d832c8057 0x401580dd007f 0x3408a87808093 0x91c09d87808097) (w 0x9401f80490096 0xd4000802b0062 0x9601c86468003 0x1a340e283c3000a)))) (q (q (q (w 0x14c34f402b8002 0xd62000c0010056 0xdca015c0010342 0x18042b9811b076a) (w 0xac328839f09ae 0x1b0c00c80e1004e 0xae01e871b04b6 0x7b4121820b0241)) (q (w 0x194402283148063 0xfcc11888630062 0x64070802b01a6 0xf438d825b0d86) (w 0xf41e0871a8057 0x984375402b8056 0xd613083ac8063 0x68401a80310001))) (q (q (w 0x46400a40318002 0xaac1188003005e 0xbe1f28662802b 0x1414280b70761) (w 0x40d08031005e 0x601585010056 0x198a015c25f0911 0xae000802b09e6)) (q (w 0xb4409e82bd022d 0xc64d88688805f 0x93434f88930e75 0x9343ab40318062) (w 0x4ac37140358dc2 0x2704172818d0073 0x20ec29d83d901be 0x120c0b48327008e))))) (q (q (q (q (w 0x1a2430d86db019e 0x26403d813d049a 0x792018c2850062 0xf607182cd0212) (w 0x1ec09e80310dd6 0x3f4000802b006a 0xc631687808057 0x3401ac2410dd5)) (q (w 0x4018802b007f 0x79409880628057 0x67c17082d3054e 0x409e807b002e) (w 0x22418e80ca8063 0x29c06b80b505a6 0x5c000813d0486 0x1ec00f803104d2))) (q (q (w 0xac01e8001027a 0x7e000813d00f6 0xc940fa85250249 0x2640da82e50d22) (w 0xcc418881d90a2e 0x15bc3ce848d0146 0x1cc2015c16f0f62 0x145c01586950b06)) (q (w 0x1ec42b7879d0b22 0xae07e848d02de 0x37c193820501c9 0x148402182dd053a) (w 0x440d880510a52 0x158c0e581c700d6 0x25840628661066e 0x7dc246816f0192)))) (q (q (q (w 0xc602a832c8023 0xc419d80110049 0xa1400f800101fa 0x5bc448802a8023) (w 0xe2012c0fd091a 0x93430d818d136a 0x164430f8193004a 0x15bc3c9879d0c12)) (q (w 0x3f40b7848d0aee 0x4400f80010c5a 0x9343704011850a 0x8dc0008011004b) (w 0x92c00040118002 0x1f9c172812a8057 0x1e7430487630326 0x15bc3c9802f0f52))) (q (q (w 0x224c2bb873b0ae2 0x12340158663060a 0x18e43c087570dd6 0x5bc008869f0e52) (w 0x7c00080fd050a 0x42a008c001007e 0x4409e8017033e 0xb9c06f40178002)) (q (w 0x144294858d0412 0x10401b81cb0666 0x3144b085630076 0x12340b781f70146) (w 0x1e04375824b0cc6 0x5c34f87290c72 0x7c00080fd050a 0x401f801106ba)))))) (q (q (q (q (q (w 0x5a424182768023 0x8dc1428025002f 0x4316800101fa 0x7e00082550022) (w 0x1a7c07e80170509 0x9609a82cc802f 0x1e043ab8035002d 0x5e0088001003e)) (q (w 0x1e200fc2670001 0xb6c37180b901ce 0xf5c36e832706da 0x12fc25e819d0012) (w 0x257428a890f05ae 0x120c4b3842b11ea 0x15a430d856f0f3a 0x24407e81690452))) (q (q (w 0x93412a8285003e 0x4bc05240098002 0x57c0ee832b0102 0x1e74004848d06fa) (w 0x5a4114856f0a2e 0x24407e82a106ba 0x412a8285003e 0x5c12680110d12)) (q (w 0x412686ed0002 0x242c380008013 0x22cc0bb81a4803f 0x5dc480402b8082) (w 0x153c01580a502d6 0x4e448788f5063e 0xf7c2b785170f3a 0x168c04888810452)))) (q (q (q (w 0x1a7c07e8729050a 0x15bc3ce80fd05ea 0x168c14280910452 0x1a7c00086eb0482) (w 0xd74008801f135a 0x260048781002e 0x22008c23106fd 0x1ec166401789f6)) (q (w 0x92c376401f827a 0xae0008017065a 0x1bb2012c2b50049 0xea4012402f802e) (w 0x18042b9870306e6 0x1d9400f839909ae 0x2415382d103ca 0x1b4c00c80e30056))) (q (q (w 0x5c000802f0482 0x7e000802f0052 0x25c21584bd010d 0x5940fb8487025e) (w 0x18042af85f50316 0xe6426b85f70c0e 0xfd41688765099e 0x5c35080fd0e56)) (q (w 0x2600f802b0012 0x5c00480290dd9 0x6841d840098002 0x5e004800104ba) (w 0x2fc37c80f107a9 0x5a00fc2c706a6 0x2412486ed09f6 0xb2c18040098002))))) (q (q (q (q (w 0x7fc0008009002f 0x2604182848003 0x1a7c14280810e75 0x13844e884ea804b) (w 0xae0a380008053 0x2017c1050dd9 0x110c000403185da 0xde4208000806b)) (q (w 0x201cc1a70001 0x7c4000403b85e6 0xfe0d78000807b 0x2020c1730001) (w 0x6240004043830e 0x11e0458000808b 0x2024c05d0001 0x5c4000404b8366))) (q (q (w 0x1460be8000809f 0x2029c0f90001 0x1bc00040558432 0x1e003800080af) (w 0x202cc3790001 0x6c000401d803a 0x601980008037 0xbc1e380490459)) (q (w 0xcc00683c28067 0x198c0028718801b 0x16e04280f08067 0x2e005801b0785) (w 0x21436180f102a5 0x218c0588275023a 0x1f4411887bf04fa 0x6c4be81408037)))) (q (q (q (w 0x47402d405d8092 0x1efc02dc27d10c6 0x1b640a681530462 0x17c3e8805d000a) (w 0xbe024802f03da 0xaa02ec97d0f01 0xa1402e87190162 0xae082802f0cc6)) (q (w 0xd4c422802100a5 0xa2010c031008a 0x78c02d402982a6 0xdc1a980530462) (w 0x840148025009e 0xac10e803300ea 0x12401787810cc6 0x1a4010c10506ba))) (w 0x8c00e8020804b 0x960068005004a 0xeba00ec01d0045 0x25804a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,115461003321446),(1,1949918),(2,4362510361),(3,1121512867662987366),(4,74960263829160124693717021),(5,16711680180),(6,138552760123444),(7,10872832132),(8,14497259680),(9,5704785945),(10,139101711048806),(11,16980123839),(12,974901),(13,9335070431922887229465),(14,7859177767140883693621),(15,8191327263357024845853),(16,1117009817791299686),(17,864783494277496885),(18,9298276022965391794278),(19,14228652116),(22,36574359871307429945311252),(25,1116998270905679925),(26,127558517031076),(28,761199607564877926),(29,972894631594500229),(30,12148056210),(31,107763482263654),(32,16712015974),(33,118210990227558),(35,15638012006),(36,1859686),(37,108863933456486),(38,103),(40,124258304204933),(41,14094319718),(42,14094393507),(43,136903426220134),(44,16980484140),(47,16979787800),(50,8781695138456392818790),(52,1581239),(59,122060556402833),(62,89467594529998776272494617),(74,139102449238081),(106,139102986395676),(109,1761470),(122,16040452198),(131,12819325111),(134,544982287713075225),(140,10805829785),(141,16978903068),(150,1532087),(155,10805780508),(160,12886392953),(161,954873085051469896),(165,136352327770232),(169,139101174472732),(182,1017917982008369330),(186,100616656707686),(188,139100906020892),(189,118210990497894),(191,1135023667216056444),(225,102266259726381),(255,190),(266,16980025372),(269,15168135315),(278,124259109626037),(280,223),(287,2072797),(289,14564368537),(322,12080578612),(324,963886881375977558),(336,16712007893),(350,14564384969),(360,1827031),(367,122060556402896),(376,122060556337312),(385,14362935495),(396,2072812),(403,12483231802),(433,4464494904245188010009),(470,136351723749416),(594,109413689352324),(597,1657456068538499120),(611,16912924793),(668,3481969),(687,3547433),(723,1693419988264329289),(1049,15168430258),(1061,1387141124380270633),(1170,15168086163),(1271,16980353052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x9401080690065 0x8b400d400d801a 0x84006805f0092 0x14034801c8037) (w 0x84006805f0036 0x1402082a0800b 0x15401d800e800b 0x4da006c3530436)) (q (w 0x8c40068119003e 0x1402482430022 0x361ab8052800b 0x464f7815309d5) (w 0x5e263801703fd 0x1b0a00dc9ef01a9 0x1404011401d8a02 0x8602c8318803f))) (q (q (w 0x5e37580170281 0x3d4032402580d2 0x14425240298092 0x9427d817e8057) (w 0x13f4361402f800a 0x93c012801f0da6 0xba018c017005e 0xbe00b8031048a)) (q (w 0x84c083817902d9 0xe40aa40318092 0x70c029835b001e 0x5d402580510056) (w 0x46c01480310046 0xbc00b8049008e 0x36c119800c801f 0x1f4346804b0606)))) (q (q (q (w 0x169c300855f0236 0x14013800f0286 0x6400b802f00be 0x4340ab803e801f) (w 0xd2401682d70046 0xd8c378821300a6 0xe7c04c8019001e 0x17c01280270d86)) (q (w 0x140178017012a 0x93c00f801c801f 0x3e0128017001e 0x660078215005d) (w 0x7601a89250079 0xb4415e823d0711 0xa24021817b01b6 0xe7c049802d099e))) (q (q (w 0x54002802700be 0x11c00c801d05ae 0x41a482410092 0x600b800f005e) (w 0xf2416f8077068d 0x4106800d1066 0x1240078005002e 0x3c122802f047e)) (q (w 0x940a54001802e 0x84006c0010f02 0xbc429c84aa801f 0x212c118856f0006) (w 0x6c273832708fa 0x444f78033026e 0x22001c1f7050a 0x340078003025a))))) (q (q (w 0xe00b8001075a 0x1c6400982450cc5 0x140008757004a 0x1a000c0170006) (w 0x4002800b04ba 0xe000800500ae 0xc000824d0015 0x1340008003048e)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h48 h52 h56 h58 h63 h64 h92 h109 h120 h122 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1210,Z2418,Z3864⟩,⟨(R u65 Z422 65),Z1528,Z2760,Z3977⟩,⟨Z697,Z1799,(R u64 (R u56 Z3282 56) 64),Z4060⟩,⟨Z910,Z2195,Z3617,Z4165⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2529 121),Z3908⟩,⟨Z470,Z1552,Z2850,Z3997⟩,⟨(R u71 Z749 71),Z1868,Z3353,Z4085⟩,⟨Z970,Z2243,Z3661,Z970⟩⟩,⟨⟨Z161,(R u92 Z1421 92),(R Z2589 u122 122),(R Z3937 u63 63)⟩,⟨Z526,Z1600,(R u57 Z2928 57),Z4018⟩,⟨Z803,(R u56 Z2030 56),Z3434,Z4114⟩,⟨(R (R Z1072 u69 69) u117 117),Z2266,Z3745,(R (R Z1072 u69 69) u117 117)⟩⟩,⟨⟨(R u71 Z321 71),(R u92 Z1440 92),Z2675,Z3955⟩,⟨Z594,Z1728,Z3158,(R Z4041 u27 27)⟩,⟨Z875,(R Z2140 u58 58),Z3528,Z4142⟩,⟨(R u71 Z1163 71),(R (R Z2353 u45 45) u48 48),Z3823,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1244 57),(R Z2484 u128 128),Z3876⟩,⟨Z443,Z1535,(R u56 Z2769 56),(R Z3982 u27 27)⟩,⟨(R u7 Z710 7),Z1818,Z3321,Z4065⟩,⟨Z915,(R Z2221 u123 123),Z3632,Z915⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2562 u52 52) u58 58),Z3917⟩,⟨Z481,Z1581,(R u56 Z2862 56),Z4001⟩,⟨Z769,(R u37 Z1906 37),Z3375,Z4097⟩,⟨(R (R Z996 u28 28) u52 52),Z2252,Z3670,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨Z247,(R u92 Z1425 92),(R Z2615 u52 52),Z3941⟩,⟨Z541,(R (R Z1627 u28 28) u30 30),(R u121 Z2944 121),Z4025⟩,⟨(R u65 Z840 65),Z2064,Z3446,Z4126⟩,⟨(R Z1100 u30 30),Z2273,Z3756,(R Z1100 u30 30)⟩⟩,⟨⟨Z334,(R u92 Z1444 92),Z2682,Z3960⟩,⟨(R (R Z621 u5 5) u45 45),Z1735,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4045 u27 27)⟩,⟨Z879,Z2148,Z3563,(R Z4147 u48 48)⟩,⟨(R u71 Z1174 71),(R u109 Z2361 109),Z3830,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z1271 121),Z2488,Z3896⟩,⟨Z452,Z1541,Z2797,Z3987⟩,⟨(R u7 Z723 7),(R Z1842 u52 52),Z3328,Z4071⟩,⟨Z924,Z2226,Z3644,Z924⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1339 u122 122),(R (R Z2567 u52 52) u58 58),Z3924⟩,⟨Z486,Z1588,(R u57 Z2920 57),Z4009⟩,⟨Z788,(R u37 Z1913 37),Z3385,Z4105⟩,⟨Z1023,Z2257,Z3712,Z1023⟩⟩,⟨⟨(R Z269 u5 5),(R u92 Z1429 92),(R Z2619 u52 52),Z3945⟩,⟨Z551,(R u37 (R u1 Z1672 1) 37),(R u57 Z3013 57),Z4031⟩,⟨(R u65 Z853 65),(R u121 Z2093 121),Z3501,(R Z4133 u48 48)⟩,⟨Z1120,(R u109 (R u101 Z2317 101) 109),Z3780,Z1120⟩⟩,⟨⟨(R u7 Z341 7),(R Z1469 u30 30),Z2689,Z3964⟩,⟨(R Z646 u69 69),Z1754,(R (R Z3210 u122 122) u128 128),Z4050⟩,⟨Z884,(R Z2166 u122 122),Z3569,(R (R Z4152 u48 48) u63 63)⟩,⟨(R u56 Z1191 56),Z2371,Z3854,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z1279 121),(R u57 Z2499 57),Z3904⟩,⟨Z456,Z1545,(R u56 Z2810 56),(R Z3992 u48 48)⟩,⟨(R u71 Z740 71),Z1846,Z3337,Z4076⟩,⟨Z958,Z2233,Z3654,Z958⟩⟩,⟨⟨Z157,(R u92 Z1372 92),Z2574,Z3933⟩,⟨Z497,Z1594,(R u57 Z2924 57),Z4014⟩,⟨Z798,(R u37 (R u7 Z1973 7) 37),Z3408,Z4109⟩,⟨Z1032,Z2262,Z3718,Z1032⟩⟩,⟨⟨(R u7 Z305 7),(R u92 Z1436 92),Z2633,Z3951⟩,⟨(R Z570 u28 28),Z1723,(R u92 Z3098 92),(R Z4035 u27 27)⟩,⟨Z866,(R u121 Z2106 121),Z3510,Z4138⟩,⟨(R u7 Z1143 7),Z2346,Z3786,(R u7 Z1143 7)⟩⟩,⟨⟨Z410,(R Z1495 u125 125),(R u37 Z2719 37),Z3971⟩,⟨(R Z678 u30 30),Z1765,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4056⟩,⟨Z899,Z2170,Z3613,(R Z4157 u63 63)⟩,⟨(R u56 Z1197 56),(R u109 Z2409 109),Z3860,(R u56 Z1197 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1222,(R u109 Z2420 109),Z3866⟩,⟨(R u65 Z424 65),Z1529,(R u56 Z2764 56),(R Z3979 u63 63)⟩,⟨Z701,(R (R Z1813 u97 97) u103 103),Z3317,Z4062⟩,⟨Z911,(R Z2217 u123 123),Z3618,(R Z4166 u63 63)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2537 u97 97) u117 117),Z3909⟩,⟨Z473,Z1553,(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z3998 u63 63)⟩,⟨Z758,Z1870,Z3357,Z4087⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2244 u48 48),Z3663,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨Z163,(R u92 Z1422 92),(R Z2591 u122 122),(R Z3938 u63 63)⟩,⟨Z529,Z1606,(R (R u57 Z2929 57) u58 58),Z4019⟩,⟨Z804,(R Z2033 u48 48),Z3436,Z4116⟩,⟨(R (R Z1073 u69 69) u117 117),Z2267,Z3746,(R (R Z1073 u69 69) u117 117)⟩⟩,⟨⟨(R u71 Z327 71),(R u92 Z1441 92),Z2676,Z3957⟩,⟨Z599,Z1729,(R (R Z3183 u30 30) u58 58),(R Z4042 u27 27)⟩,⟨Z876,(R Z2141 u58 58),Z3530,Z4144⟩,⟨(R u71 Z1167 71),(R u109 Z2356 109),Z3825,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1245 57),(R Z2485 u128 128),Z3877⟩,⟨Z444,Z1536,Z2770,Z3983⟩,⟨(R u7 Z713 7),Z1822,Z3322,Z4067⟩,⟨Z916,(R Z2222 u123 123),Z3633,Z916⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1322,(R (R Z2563 u52 52) u58 58),Z3921⟩,⟨Z482,Z1582,(R u64 (R u56 Z2874 56) 64),Z4002⟩,⟨Z770,(R u37 Z1910 37),Z3380,Z4099⟩,⟨(R u92 Z998 92),Z2254,Z3690,(R u92 Z998 92)⟩⟩,⟨⟨Z261,(R u92 Z1426 92),(R Z2616 u52 52),Z3942⟩,⟨Z545,(R u92 Z1633 92),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4026⟩,⟨(R u65 Z845 65),(R u57 Z2067 57),Z3456,Z4128⟩,⟨(R Z1102 u30 30),(R u109 (R u101 Z2304 101) 109),Z3763,(R Z1102 u30 30)⟩⟩,⟨⟨(R u7 Z335 7),(R u92 Z1445 92),Z2683,Z3961⟩,⟨Z628,Z1737,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4047 u27 27)⟩,⟨Z880,Z2150,Z3564,(R Z4148 u48 48)⟩,⟨(R u71 Z1175 71),(R u109 Z2365 109),Z3832,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1274 121),(R u57 Z2490 57),Z3898⟩,⟨Z453,Z1542,(R (R (R Z2802 u102 102) u117 117) u120 120),Z3988⟩,⟨(R u7 Z725 7),(R Z1843 u52 52),Z3331,(R Z4072 u48 48)⟩,⟨(R Z938 u27 27),Z2227,Z3645,(R Z938 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u92 Z1368 92),Z2570,(R Z3925 u48 48)⟩,⟨Z487,Z1589,(R u57 Z2921 57),(R Z4010 u48 48)⟩,⟨Z791,(R u37 Z1914 37),Z3386,Z4106⟩,⟨Z1025,Z2259,Z3713,Z1025⟩⟩,⟨⟨(R Z270 u5 5),(R u92 Z1430 92),Z2621,Z3946⟩,⟨Z564,(R u37 (R u1 Z1677 1) 37),(R (R Z3024 u27 27) u63 63),Z4032⟩,⟨(R u65 Z854 65),(R u121 (R u109 Z2096 109) 121),Z3505,Z4134⟩,⟨Z1129,(R u109 (R u101 Z2320 101) 109),Z3782,Z1129⟩⟩,⟨⟨(R u71 Z364 71),(R Z1470 u30 30),Z2693,Z3965⟩,⟨Z652,Z1758,Z3257,Z4051⟩,⟨Z894,(R Z2167 u122 122),Z3570,Z4153⟩,⟨Z1193,Z2374,Z3857,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1280 121),(R u57 Z2503 57),(R Z3905 u27 27)⟩,⟨Z457,Z1546,(R u56 Z2813 56),Z3993⟩,⟨(R u71 Z742 71),Z1850,Z3339,Z4077⟩,⟨Z961,Z2237,Z3656,Z961⟩⟩,⟨⟨Z158,(R u92 Z1373 92),Z2579,Z3934⟩,⟨Z500,Z1595,(R u57 Z2925 57),Z4015⟩,⟨Z799,(R u37 (R u7 Z1974 7) 37),Z3427,Z4111⟩,⟨Z1038,Z2263,Z3722,Z1038⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u92 Z1437 92),(R Z2641 u123 123),Z3952⟩,⟨(R Z571 u28 28),Z1724,(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4036 u27 27)⟩,⟨Z868,(R u121 (R u109 Z2109 109) 121),Z3512,(R Z4139 u63 63)⟩,⟨(R u7 Z1146 7),Z2347,Z3792,(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z415 65),(R Z1496 u125 125),Z2722,Z3972⟩,⟨Z681,Z1773,(R u64 (R u56 Z3275 56) 64),Z4057⟩,⟨Z903,Z2191,Z3614,Z4159⟩,⟨(R u56 Z1200 56),(R u109 Z2411 109),Z3861,(R u56 Z1200 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1235,Z2463,Z3868⟩,⟨(R u65 Z430 65),Z1530,(R u56 Z2765 56),Z3980⟩,⟨Z702,(R (R Z1814 u97 97) u103 103),Z3318,Z4063⟩,⟨Z912,(R Z2219 u123 123),Z3619,(R Z4167 u63 63)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1312 u28 28) u58 58),Z2541,Z3910⟩,⟨Z476,Z1555,(R (R (R Z2856 u103 103) u117 117) u120 120),Z3999⟩,⟨Z759,(R u37 Z1873 37),Z3372,(R Z4089 u48 48)⟩,⟨(R (R Z994 u28 28) u52 52),Z2250,Z3665,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨Z164,(R u92 Z1423 92),(R Z2592 u122 122),Z3939⟩,⟨Z535,(R u64 Z1615 64),(R u121 Z2942 121),Z4022⟩,⟨Z805,Z2055,Z3437,(R Z4118 u48 48)⟩,⟨Z1076,Z2268,Z3752,Z1076⟩⟩,⟨⟨(R u71 Z328 71),(R u92 Z1442 92),Z2677,Z3958⟩,⟨Z602,Z1732,Z3204,(R (R Z4043 u27 27) u48 48)⟩,⟨Z877,(R Z2142 u58 58),Z3531,Z4145⟩,⟨(R u71 Z1171 71),(R u109 Z2358 109),Z3828,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1265 121),(R Z2486 u128 128),Z3879⟩,⟨Z446,Z1539,Z2771,Z3984⟩,⟨(R u7 Z719 7),Z1833,Z3324,Z4068⟩,⟨Z917,Z2223,Z3635,Z917⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u92 Z1326 92),(R (R Z2565 u52 52) u58 58),Z3922⟩,⟨Z484,Z1583,(R u56 (R Z2882 u52 52) 56),Z4005⟩,⟨Z775,(R u37 Z1911 37),Z3382,(R Z4101 u63 63)⟩,⟨(R u92 Z1011 92),Z2255,Z3707,(R u92 Z1011 92)⟩⟩,⟨⟨Z264,(R u92 Z1427 92),(R Z2617 u52 52),(R Z3943 u27 27)⟩,⟨Z546,(R Z1656 u128 128),(R u57 Z3001 57),(R Z4027 u48 48)⟩,⟨(R u65 Z847 65),(R u57 Z2074 57),Z3458,(R Z4130 u63 63)⟩,⟨Z1107,(R u109 (R u101 Z2307 101) 109),Z3776,Z1107⟩⟩,⟨⟨(R u7 Z336 7),(R u92 Z1446 92),Z2687,Z3962⟩,⟨(R u109 Z632 109),Z1752,(R (R Z3208 u125 125) u128 128),(R Z4048 u27 27)⟩,⟨Z881,Z2156,Z3566,(R Z4150 u48 48)⟩,⟨Z1182,Z2367,Z3833,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1276 121),(R u57 Z2493 57),Z3899⟩,⟨Z454,Z1543,Z2806,Z3990⟩,⟨(R u71 Z733 71),(R Z1844 u52 52),Z3333,Z4073⟩,⟨(R Z943 u27 27),Z2231,Z3651,(R Z943 u27 27)⟩⟩,⟨⟨Z141,(R u92 Z1369 92),Z2571,(R Z3926 u48 48)⟩,⟨Z493,Z1590,(R u57 Z2922 57),Z4011⟩,⟨Z794,(R u37 (R u7 Z1962 7) 37),Z3390,(R Z4107 u48 48)⟩,⟨Z1027,Z2260,Z3715,Z1027⟩⟩,⟨⟨Z287,(R u92 Z1433 92),Z2626,Z3948⟩,⟨(R Z567 u28 28),(R u37 (R u1 Z1678 1) 37),Z3052,(R Z4033 u63 63)⟩,⟨Z859,(R u121 Z2100 121),Z3506,Z4135⟩,⟨(R u7 Z1139 7),(R (R u109 Z2325 109) u125 125),Z3783,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1474,(R Z2695 u120 120),Z3968⟩,⟨(R Z675 u30 30),(R (R Z1760 u97 97) u102 102),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4053⟩,⟨Z895,(R Z2168 u122 122),Z3589,Z4155⟩,⟨Z1194,Z2382,Z3858,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1288,(R u121 Z2516 121),(R Z3906 u27 27)⟩,⟨Z458,Z1547,Z2819,Z3994⟩,⟨(R u71 Z745 71),Z1857,Z3351,(R Z4078 u63 63)⟩,⟨Z964,Z2238,Z3658,Z964⟩⟩,⟨⟨Z159,Z1384,Z2580,Z3935⟩,⟨Z506,Z1597,(R u57 Z2926 57),(R Z4016 u63 63)⟩,⟨Z800,Z2011,Z3432,Z4112⟩,⟨Z1051,Z2264,Z3724,Z1051⟩⟩,⟨⟨(R u71 Z319 71),(R u92 Z1438 92),(R Z2642 u123 123),(R Z3953 u48 48)⟩,⟨(R Z572 u28 28),Z1726,(R u57 Z3112 57),(R Z4038 u27 27)⟩,⟨Z869,Z2117,Z3514,(R Z4140 u48 48)⟩,⟨(R u7 Z1148 7),Z2348,Z3805,(R u7 Z1148 7)⟩⟩,⟨⟨(R u65 Z418 65),(R Z1497 u125 125),Z2753,(R Z3973 u48 48)⟩,⟨Z684,Z1787,(R u64 Z3277 64),(R Z4058 u48 48)⟩,⟨Z906,Z2193,Z3615,Z4160⟩,⟨(R u56 Z1201 56),(R u109 Z2412 109),Z3862,(R u56 Z1201 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1242 57),(R Z2482 u128 128),Z3875⟩,⟨Z440,Z1534,(R u56 Z2766 56),Z3981⟩,⟨Z704,(R (R Z1817 u97 97) u103 103),Z3319,(R Z4064 u63 63)⟩,⟨Z914,(R Z2220 u123 123),Z3620,Z914⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1313 u30 30) u58 58),Z2560,Z3916⟩,⟨Z479,(R (R Z1579 u27 27) u63 63),(R u64 (R u56 Z2861 56) 64),(R Z4000 u27 27)⟩,⟨Z764,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3373,Z4091⟩,⟨(R (R Z995 u28 28) u52 52),Z2251,Z3666,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z186,(R u92 Z1424 92),Z2594,Z3940⟩,⟨Z540,(R u64 Z1616 64),(R u121 Z2943 121),Z4023⟩,⟨(R u1 Z814 1),(R (R (R Z2060 u102 102) u103 103) u120 120),Z3439,Z4120⟩,⟨(R Z1098 u30 30),Z2269,Z3753,(R Z1098 u30 30)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R u92 Z1443 92),Z2681,(R Z3959 u63 63)⟩,⟨Z605,Z1734,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4044 u27 27)⟩,⟨Z878,Z2145,Z3534,(R Z4146 u63 63)⟩,⟨(R u71 Z1172 71),(R u109 Z2359 109),Z3829,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u121 Z1270 121),(R Z2487 u128 128),Z3881⟩,⟨Z450,Z1540,Z2772,Z3985⟩,⟨(R u7 Z722 7),(R Z1839 u52 52),Z3327,Z4070⟩,⟨Z921,Z2225,Z3641,Z921⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u92 Z1328 92),(R Z2566 u58 58),Z3923⟩,⟨Z485,Z1586,(R u57 Z2919 57),Z4008⟩,⟨Z787,(R u37 Z1912 37),Z3384,Z4103⟩,⟨Z1019,Z2256,Z3708,Z1019⟩⟩,⟨⟨Z267,(R u92 Z1428 92),(R Z2618 u52 52),Z3944⟩,⟨Z547,(R u37 (R u1 Z1666 1) 37),(R u57 Z3002 57),Z4028⟩,⟨(R u65 Z849 65),(R u57 Z2080 57),Z3500,Z4132⟩,⟨Z1117,(R u109 (R u101 Z2313 101) 109),Z3778,Z1117⟩⟩,⟨⟨(R u7 Z340 7),Z1447,Z2688,(R Z3963 u27 27)⟩,⟨(R u109 Z635 109),Z1753,(R (R Z3209 u122 122) u125 125),(R (R Z4049 u27 27) u63 63)⟩,⟨Z882,(R Z2164 u122 122),Z3568,(R Z4151 u48 48)⟩,⟨(R u56 Z1189 56),Z2368,Z3853,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 Z1277 121),(R u57 Z2497 57),Z3900⟩,⟨Z455,Z1544,(R u56 Z2807 56),Z3991⟩,⟨(R u71 Z739 71),Z1845,Z3335,Z4074⟩,⟨Z952,Z2232,Z3653,Z952⟩⟩,⟨⟨Z155,(R u92 Z1370 92),Z2573,Z3928⟩,⟨Z494,Z1592,(R u57 Z2923 57),Z4012⟩,⟨Z797,(R u37 (R u7 Z1971 7) 37),Z3401,Z4108⟩,⟨Z1028,Z2261,Z3716,Z1028⟩⟩,⟨⟨Z290,(R u92 Z1435 92),Z2632,Z3949⟩,⟨(R Z569 u28 28),Z1712,(R (R (R Z3076 u28 28) u52 52) u58 58),(R Z4034 u27 27)⟩,⟨Z864,(R u121 (R u109 Z2102 109) 121),Z3509,Z4137⟩,⟨(R u7 Z1141 7),Z2329,Z3784,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z369 71),Z1476,(R Z2696 u120 120),Z3969⟩,⟨(R Z677 u30 30),(R (R Z1761 u97 97) u102 102),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4054⟩,⟨Z897,(R Z2169 u122 122),Z3610,Z4156⟩,⟨(R u56 Z1195 56),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3859,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1309 u28 28) u30 30),(R u121 Z2523 121),Z3907⟩,⟨Z459,Z1549,(R Z2832 u63 63),Z3996⟩,⟨(R u71 Z748 71),Z1866,Z3352,Z4081⟩,⟨Z966,Z2239,Z3660,Z966⟩⟩,⟨⟨Z160,(R Z1393 u123 123),(R Z2588 u122 122),Z3936⟩,⟨(R Z519 u27 27),Z1598,(R u57 Z2927 57),(R Z4017 u27 27)⟩,⟨Z802,(R u56 Z2023 56),Z3433,(R Z4113 u63 63)⟩,⟨Z1060,Z2265,Z3726,Z1060⟩⟩,⟨⟨(R u71 Z320 71),(R u92 Z1439 92),(R Z2644 u123 123),Z3954⟩,⟨(R u92 Z584 92),Z1727,(R u57 Z3123 57),(R Z4039 u27 27)⟩,⟨Z873,Z2128,Z3515,Z4141⟩,⟨(R u7 Z1149 7),Z2349,Z3820,(R u7 Z1149 7)⟩⟩,⟨⟨(R u65 Z421 65),(R Z1499 u125 125),(R u56 Z2754 56),Z3974⟩,⟨Z690,Z1788,(R u64 (R u56 Z3279 56) 64),Z4059⟩,⟨Z907,Z2194,Z3616,(R Z4161 u63 63)⟩,⟨(R u56 Z1202 56),Z2414,Z3863,(R u56 Z1202 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
