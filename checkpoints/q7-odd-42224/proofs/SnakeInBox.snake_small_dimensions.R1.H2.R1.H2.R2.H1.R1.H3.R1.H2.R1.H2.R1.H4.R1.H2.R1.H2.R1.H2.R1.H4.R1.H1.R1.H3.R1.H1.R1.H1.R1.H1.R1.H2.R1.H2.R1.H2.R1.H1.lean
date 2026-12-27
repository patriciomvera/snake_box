import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2196008 : Store4 := (node (node (node (node (node (lf 286725) (lf 11879702695) (lf 15504007331) (lf 286725)) (node (lf 5570207763) (lf 4362575931) (lf 2023635) (lf 5570207763)) (node (lf 837756402579759250) (lf 179227241021511) (lf 3162383) (lf 837756402579759250)) (node (lf 6644080675) (lf 9076798001593970114710) (lf 116559507521576) (lf 6644080675))) (node (node (lf 10000343173) (lf 12953460905) (lf 9076870068535266394310) (lf 10000343173)) (node (lf 46730922074117) (lf 69823350956087) (lf 17114783975) (lf 46730922074117)) (node (lf 8117414157133615890572) (lf 8560262138234951729288) (lf 3227943) (lf 8117414157133615890572)) (node (lf 11275640964) (lf 1810643) (lf 11275640964) (lf 11275640964))) (node (node (lf 110511187435657) (lf 34638307680295) (lf 7047028777) (lf 110511187435657)) (node (lf 47832446984211) (lf 140200551866543) (lf 572024230804963390) (lf 47832446984211)) (node (lf 1318945) (lf 15101206673) (lf 3178833) (lf 1318945)) (node (lf 1035923583082487970) (lf 15101304989) (lf 1035923583082487970) (lf 1035923583082487970))) (node (node (lf 5435957261) (lf 12886392984) (lf 16040911023) (lf 5435957261)) (node (lf 13745371906056) (lf 12953559201) (lf 3187075) (lf 13745371906056)) (node (lf 87046200935750735069642768) (lf 50583239802900) (lf 3342703) (lf 87046200935750735069642768)) (node (lf 3288686629) (lf 53332622934096) (lf 3288686629) (lf 3288686629)))) (node (node (node (lf 1335443) (lf 16040583343) (lf 6577225764) (lf 1335443)) (node (lf 5570256915) (lf 1423172670715281436) (lf 1728691) (lf 5570256915)) (node (lf 51131384602653) (lf 15436677319) (lf 3293455) (lf 51131384602653)) (node (lf 12013854883) (lf 123709622509769) (lf 1572928) (lf 12013854883))) (node (node (lf 13221666949) (lf 3691405347) (lf 9076870068535266164902) (lf 13221666949)) (node (lf 117108257235091) (lf 69823216705591) (lf 16577781943) (lf 117108257235091)) (node (lf 4228112411) (lf 5436448837) (lf 3277119) (lf 4228112411)) (node (lf 56628003282983) (lf 122060556353690) (lf 56628003282983) (lf 56628003282983))) (node (node (lf 1946296333) (lf 531458844581576742) (lf 15638012073) (lf 1946296333)) (node (lf 10256777044239291965458) (lf 7084410014100092207262) (lf 1153061708850118846) (lf 10256777044239291965458)) (node (lf 53330676293663) (lf 5839151123) (lf 3195229) (lf 53330676293663)) (node (lf 468396903785332744) (lf 53332690001951) (lf 468396903785332744) (lf 468396903785332744))) (node (node (lf 3288604689) (lf 4501284810151336230954) (lf 1958065) (lf 3288604689)) (node (lf 10805780629) (lf 5704851525) (lf 3260675) (lf 10805780629)) (node (lf 123705863954585) (lf 990910679573217428) (lf 92369177608216) (lf 123705863954585)) (node (lf 4093943821) (lf 53332488618016) (lf 4093943821) (lf 4093943821)))) (node (node (node (lf 4630585349) (lf 4362477615) (lf 61029808136231) (lf 4630585349)) (node (lf 10403111059) (lf 105565801365660) (lf 974935) (lf 10403111059)) (node (lf 3394471143134332141588) (lf 44535120453641) (lf 3277077) (lf 3394471143134332141588)) (node (lf 2751766563) (lf 123709622493337) (lf 1835104) (lf 2751766563))) (node (node (lf 40134925950981) (lf 11289668611578869858322) (lf 7047274569) (lf 40134925950981)) (node (lf 117108525670533) (lf 69823216672799) (lf 8255266875) (lf 117108525670533)) (node (lf 10805829787) (lf 1712209) (lf 3211591) (lf 10805829787)) (node (lf 10846928735012546469922) (lf 53332555702301) (lf 10846928735012546469922) (lf 10846928735012546469922))) (node (node (lf 253969) (lf 12819292311) (lf 549499634860179498) (lf 253969)) (node (lf 118209782145171) (lf 35738356162593) (lf 17249067233) (lf 118209782145171)) (node (lf 35736342732817) (lf 14295916691) (lf 3211615) (lf 35736342732817)) (node (lf 8560081976655523119240) (lf 15101321431) (lf 8560081976655523119240) (lf 8560081976655523119240))) (node (node (lf 10805715085) (lf 4501284809600976371738) (lf 1007715) (lf 10805715085)) (node (lf 1269787) (lf 11953868503918762827780) (lf 3350935) (lf 1269787)) (node (lf 123705863938201) (lf 531476438915366982) (lf 1277980) (lf 123705863938201)) (node (lf 32988167700492) (lf 9445746397715736690848) (lf 32988167700492) (lf 32988167700492)))) (node (node (node (lf 2483200005) (lf 4362477585) (lf 131407143526599) (lf 2483200005)) (node (lf 46730922074131) (lf 35738356244511) (lf 8523800631) (lf 46730922074131)) (node (lf 6936696433977169445004) (lf 468418346611146760) (lf 3326231) (lf 6936696433977169445004)) (node (lf 2751766533) (lf 1008925627905638552) (lf 105565599039546) (lf 2751766533))) (node (node (lf 9740061028098951421956) (lf 12550824099) (lf 57731273269289) (lf 9740061028098951421956)) (node (lf 47830433718291) (lf 140200686117023) (lf 69827243663423) (lf 47830433718291)) (node (lf 12819095707) (lf 1513254010118275088) (lf 3195211) (lf 12819095707)) (node (lf 127005875314855) (lf 1843421) (lf 127005875314855) (lf 127005875314855))) (node (node (lf 1433745) (lf 12953510041) (lf 69826438291503) (lf 1433745)) (node (lf 963870386419859607) (lf 292768064666468384) (lf 2105569) (lf 963870386419859607)) (node (lf 53328528744465) (lf 1744981) (lf 3211631) (lf 53328528744465)) (node (lf 7181131819) (lf 14967038111) (lf 7181131819) (lf 7181131819))) (node (node (lf 14027071633) (lf 855787295844221082) (lf 811059) (lf 14027071633)) (node (lf 102815008792731) (lf 14228693124) (lf 3326217) (lf 102815008792731)) (node (lf 123708011454617) (lf 9076798002144061571270) (lf 126454307012636) (lf 123708011454617)) (node (lf 7449468971) (lf 876643) (lf 7449468971) (lf 7449468971))))) (node (node (node (node (lf 141839281831940) (lf 11745452199) (lf 6980124740) (lf 141839281831940)) (node (lf 1812127763) (lf 35738222026781) (lf 2023603) (lf 1812127763)) (node (lf 1286173) (lf 179227241136199) (lf 3211535) (lf 1286173)) (node (lf 3422871587) (lf 123709622509781) (lf 117659019165736) (lf 3422871587))) (node (node (lf 13221568645) (lf 11879653521) (lf 9076870068535266394278) (lf 13221568645)) (node (lf 46731190509573) (lf 69823350956079) (lf 17114783959) (lf 46731190509573)) (node (lf 2214846487) (lf 8560262142083443769480) (lf 3309863) (lf 2214846487)) (node (lf 1368103) (lf 1810587) (lf 1368103) (lf 1368103))) (node (node (lf 110512261177481) (lf 34638307680279) (lf 15638257865) (lf 110512261177481)) (node (lf 47832447049751) (lf 140200551866527) (lf 572024230268092478) (lf 47832447049751)) (node (lf 18144022470681) (lf 1728595) (lf 3342673) (lf 18144022470681)) (node (lf 1384489) (lf 14832803997) (lf 1384489) (lf 1384489))) (node (node (lf 2214731785) (lf 12215189656) (lf 17114718383) (lf 2214731785)) (node (lf 17593863946248) (lf 9445602264933595480224) (lf 3195139) (lf 17593863946248)) (node (lf 88521357631641) (lf 46734747664404) (lf 3252619) (lf 88521357631641)) (node (lf 4093992997) (lf 436900847076114464) (lf 4093992997) (lf 4093992997)))) (node (node (node (lf 10872832132) (lf 8781505959783715651750) (lf 6979878948) (lf 10872832132)) (node (lf 10134659219) (lf 12953559227) (lf 135255098540210) (lf 10134659219)) (node (lf 51131384569877) (lf 1646665) (lf 3326223) (lf 51131384569877)) (node (lf 8338730055520019054755) (lf 123709622509721) (lf 1638472) (lf 8338730055520019054755))) (node (node (lf 7231862348606289805445) (lf 3691405331) (lf 9076870067985174806694) (lf 7231862348606289805445)) (node (lf 86321931657349) (lf 69823216705583) (lf 16577650871) (lf 86321931657349)) (node (lf 4228112407) (lf 6241787981) (lf 3350935) (lf 4228112407)) (node (lf 56628540153895) (lf 1810525) (lf 56628540153895) (lf 56628540153895))) (node (node (lf 1946263557) (lf 531458844581576726) (lf 7449960547) (lf 1946263557)) (node (lf 100615985504407) (lf 9371810785588751483038) (lf 1153061708849987774) (lf 100615985504407)) (node (lf 18143888220177) (lf 1522263958689046546) (lf 3244381) (lf 18143888220177)) (node (lf 468400752277372936) (lf 69825498701855) (lf 468400752277372936) (lf 468400752277372936))) (node (node (lf 5436219409) (lf 4501284810151336230938) (lf 1153052362061512880) (lf 5436219409)) (node (lf 14563877013) (lf 4899512325) (lf 3285391) (lf 14563877013)) (node (lf 123708011454623) (lf 990909030104334484) (lf 1245208) (lf 123708011454623)) (node (lf 32988570402852) (lf 9445746397716005191888) (lf 32988570402852) (lf 32988570402852)))) (node (node (node (lf 1409392645) (lf 35737416622121) (lf 4353927054535982596166) (lf 1409392645)) (node (lf 7748434236364146507923) (lf 1564735) (lf 974903) (lf 7748434236364146507923)) (node (lf 3394471143134332092428) (lf 44535120437257) (lf 3211543) (lf 3394471143134332092428)) (node (lf 303139) (lf 119311307448473) (lf 1884262) (lf 303139))) (node (node (lf 22541666230281) (lf 12550856883) (lf 7047274537) (lf 22541666230281)) (node (lf 702645114753925252) (lf 96114251522628260181950494) (lf 1810621) (lf 702645114753925252)) (node (lf 10805829783) (lf 53331750395977) (lf 3227975) (lf 10805829783)) (node (lf 10847144907794660253730) (lf 51132995575837) (lf 10847144907794660253730) (lf 10847144907794660253730))) (node (node (lf 385055) (lf 12282290327) (lf 1957999) (lf 385055)) (node (lf 118209782210711) (lf 35738221944865) (lf 17249067201) (lf 118209782210711)) (node (lf 53328528777233) (lf 1761491) (lf 3277151) (lf 53328528777233)) (node (lf 3959808043) (lf 17114603743) (lf 3959808043) (lf 3959808043))) (node (node (lf 11879456909) (lf 105016045559963) (lf 1007699) (lf 11879456909)) (node (lf 32437673631771) (lf 117111478853765) (lf 3178761) (lf 32437673631771)) (node (lf 123705863938193) (lf 531476438915366934) (lf 102265050841116) (lf 123705863938193)) (node (lf 32988570353676) (lf 9445746396616225063072) (lf 32988570353676) (lf 32988570353676)))) (node (node (node (lf 4630683653) (lf 35737416572945) (lf 131407143526567) (lf 4630683653)) (node (lf 46731190509587) (lf 69823350956091) (lf 7986798679) (lf 46731190509587)) (node (lf 8117414157133615939732) (lf 119310502125765) (lf 3195163) (lf 8117414157133615939732)) (node (lf 303109) (lf 977398781112287384) (lf 109964048269376) (lf 303109))) (node (node (lf 9740205143287027277828) (lf 12550824083) (lf 860233) (lf 9740205143287027277828)) (node (lf 30238650343447) (lf 105015911309487) (lf 69826438225983) (lf 30238650343447)) (node (lf 12819095703) (lf 1513262256791060496) (lf 3244363) (lf 12819095703)) (node (lf 127005875298467) (lf 1810645) (lf 127005875298467) (lf 127005875298467))) (node (node (lf 11678236816) (lf 12282306713) (lf 1648378493627318318) (lf 11678236816)) (node (lf 1253401) (lf 35738289045536) (lf 2105537) (lf 1253401)) (node (lf 53330676293657) (lf 51132995624981) (lf 3244399) (lf 53330676293657)) (node (lf 102816082649251) (lf 1144037465621446814) (lf 102816082649251) (lf 102816082649251))) (node (node (lf 7674638256168252833928) (lf 846779546229620890) (lf 679987) (lf 7674638256168252833928)) (node (lf 102814874558611) (lf 1630279) (lf 3178765) (lf 102814874558611)) (node (lf 123708011454609) (lf 9076798002144061571222) (lf 1376296) (lf 123708011454609)) (node (lf 4228243495) (lf 811043) (lf 4228243495) (lf 4228243495))))) (node (node (node (node (lf 1204357) (lf 12819226795) (lf 6980124708) (lf 1204357)) (node (lf 3422740499) (lf 4094124061) (lf 1859795) (lf 3422740499)) (node (lf 33537319477269) (lf 127008023060679) (lf 3244303) (lf 33537319477269)) (node (lf 3615787041520735256611) (lf 119311441764553) (lf 1490998) (lf 3615787041520735256611))) (node (node (lf 11074117765) (lf 12953460881) (lf 8781695141208057757862) (lf 11074117765)) (node (lf 10182728842672787832836) (lf 69823350956063) (lf 17114783927) (lf 10182728842672787832836)) (node (lf 4228128799) (lf 876621) (lf 3309875) (lf 4228128799)) (node (lf 30239321546787) (lf 1827027) (lf 30239321546787) (lf 30239321546787))) (node (node (lf 110512261243017) (lf 34638307581975) (lf 15638257833) (lf 110512261243017)) (node (lf 10256632915856673923090) (lf 140200551833775) (lf 572022031244836926) (lf 10256632915856673923090)) (node (lf 35736342749213) (lf 5839167571) (lf 3342675) (lf 35736342749213)) (node (lf 26940786647049) (lf 1826911) (lf 26940786647049) (lf 26940786647049))) (node (node (lf 3288473609) (lf 12886278296) (lf 2105583) (lf 3288473609)) (node (lf 17593863929864) (lf 1613893) (lf 3227907) (lf 17593863929864)) (node (lf 123705863954589) (lf 50583239688212) (lf 3187075) (lf 123705863954589)) (node (lf 4094042149) (lf 53332622934048) (lf 4094042149) (lf 4094042149)))) (node (node (node (lf 872488965) (lf 1450033) (lf 1892455) (lf 872488965)) (node (lf 10403094675) (lf 12685107357) (lf 1040503) (lf 10403094675)) (node (lf 2213753419977885646860) (lf 44535120453701) (lf 3195157) (lf 2213753419977885646860)) (node (lf 1351717) (lf 119311441666201) (lf 1736788) (lf 1351717))) (node (node (lf 1122313) (lf 3959840803) (lf 1908841) (lf 1122313)) (node (lf 117108525703317) (lf 69823216705567) (lf 8523833451) (lf 117108525703317)) (node (lf 6375596055) (lf 6241755205) (lf 3178821) (lf 6375596055)) (node (lf 56628540137507) (lf 53332555767885) (lf 56628540137507) (lf 56628540137507))) (node (node (lf 9887797112474236461060) (lf 531454995955236886) (lf 8255299691) (lf 9887797112474236461060)) (node (lf 118209782161559) (lf 1581121) (lf 1153061708313116862) (lf 118209782161559)) (node (lf 35736342732825) (lf 14430150867) (lf 3277149) (lf 35736342732825)) (node (lf 468400752277356552) (lf 1576312652513853470) (lf 468400752277356552) (lf 468400752277356552))) (node (node (lf 2951695242168969035784) (lf 4501284810151336165402) (lf 1007735) (lf 2951695242168969035784)) (node (lf 14563942553) (lf 5704884293) (lf 3293443) (lf 14563942553)) (node (lf 88521223381137) (lf 1761367) (lf 116558433779736) (lf 88521223381137)) (node (lf 26391097933836) (lf 9445746397716005191840) (lf 26391097933836) (lf 26391097933836)))) (node (node (node (lf 2483134469) (lf 4362477609) (lf 4353927054535982596134) (lf 2483134469)) (node (lf 1220629) (lf 35738356244535) (lf 8523800679) (lf 1220629)) (node (lf 103914654638235) (lf 468418346611163204) (lf 3227927) (lf 103914654638235)) (node (lf 2751766533) (lf 123709622395033) (lf 2080894) (lf 2751766533))) (node (node (lf 40134926016521) (lf 12282388643) (lf 7047274569) (lf 40134926016521)) (node (lf 1237015) (lf 106115691372719) (lf 17181671612) (lf 1237015)) (node (lf 12819112095) (lf 53331750395921) (lf 3342663) (lf 12819112095)) (node (lf 10847144912193109418018) (lf 1567305453124812828) (lf 10847144912193109418018) (lf 10847144912193109418018))) (node (node (lf 148437157003280) (lf 9076653868811560468630) (lf 69826438324327) (lf 148437157003280)) (node (lf 819742003801809042) (lf 35738289143856) (lf 17249067233) (lf 819742003801809042)) (node (lf 53330676293661) (lf 14430134419) (lf 3318163) (lf 53330676293661)) (node (lf 7181033515) (lf 15101321375) (lf 7181033515) (lf 7181033515))) (node (node (lf 14026940557) (lf 105015911211163) (lf 1007667) (lf 14026940557)) (node (lf 32437539397651) (lf 14228717765) (lf 3211529) (lf 32437539397651)) (node (lf 106113677861009) (lf 531472590289027094) (lf 109961632350236) (lf 106113677861009)) (node (lf 4228259887) (lf 1859683) (lf 4228259887) (lf 4228259887)))) (node (node (node (lf 4630814725) (lf 11879702697) (lf 135805726941383) (lf 4630814725)) (node (lf 15944596496389) (lf 35738356211759) (lf 7986798647) (lf 15944596496389)) (node (lf 8117414157133615939724) (lf 8560262142083443769540) (lf 3178785) (lf 8117414157133615939724)) (node (lf 92370051022980) (lf 1008925627905540248) (lf 117660629778496) (lf 92370051022980))) (node (node (lf 9740205152083120300036) (lf 837769598262853778) (lf 860201) (lf 9740205152083120300036)) (node (lf 47832447000599) (lf 105015911309471) (lf 572024230805094494) (lf 47832447000599)) (node (lf 14966579351) (lf 15101206729) (lf 3260747) (lf 14966579351)) (node (lf 127005875364007) (lf 14832803997) (lf 127005875364007) (lf 127005875364007))) (node (node (lf 1187857) (lf 12953395353) (lf 1648386740300103726) (lf 1187857)) (node (lf 18143619751945) (lf 35738154827808) (lf 17248821441) (lf 18143619751945)) (node (lf 53330676293649) (lf 46734814781461) (lf 3285391) (lf 53330676293649)) (node (lf 11678343330) (lf 1843297) (lf 11678343330) (lf 11678343330))) (node (node (lf 1543675923) (lf 855786745484361882) (lf 549504032302579762) (lf 1543675923)) (node (lf 12550643867) (lf 56630687899719) (lf 3195149) (lf 12550643867)) (node (lf 7084274890716363292816) (lf 9076770979996205891734) (lf 102265856147496) (lf 7084274890716363292816)) (node (lf 7449468967) (lf 7181492323) (lf 7449468967) (lf 7449468967))))) (node (node (node (node (lf 1335429) (lf 12819226791) (lf 57181181870116) (lf 1335429)) (node (lf 5570224147) (lf 4362575901) (lf 1859763) (lf 5570224147)) (node (lf 51129505521685) (lf 14362935495) (lf 3260687) (lf 51129505521685)) (node (lf 11476983971) (lf 119311441764505) (lf 1523770) (lf 11476983971))) (node (node (lf 13221601413) (lf 3959873587) (lf 9076843046387410583718) (lf 13221601413)) (node (lf 86321931657363) (lf 34638576148511) (lf 16577781975) (lf 86321931657363)) (node (lf 6375612447) (lf 22146793548) (lf 3195197) (lf 6375612447)) (node (lf 30239724216359) (lf 1826971) (lf 30239724216359) (lf 30239724216359))) (node (node (lf 756688309946753156) (lf 279253416822489110) (lf 128108608430249) (lf 756688309946753156)) (node (lf 10256777031044749778962) (lf 140200551833759) (lf 1153061708850118878) (lf 10256777031044749778962)) (node (lf 35736342749209) (lf 5704933395) (lf 3178845) (lf 35736342749209)) (node (lf 468400752277372964) (lf 69825498701911) (lf 468400752277372964) (lf 468400752277372964))) (node (node (lf 5435957257) (lf 1531963) (lf 1958097) (lf 5435957257)) (node (lf 10268893333) (lf 5167980613) (lf 3252619) (lf 10268893333)) (node (lf 106113677910169) (lf 990910679573217476) (lf 3219847) (lf 106113677910169)) (node (lf 3288637453) (lf 53332622835744) (lf 3288637453) (lf 3288637453)))) (node (node (node (lf 2483101701) (lf 3288719401) (lf 61029808365639) (lf 2483101701)) (node (lf 12013707411) (lf 12953559197) (lf 974951) (lf 12013707411)) (node (lf 3394345040695296950284) (lf 40136939708425) (lf 3227925) (lf 3394345040695296950284)) (node (lf 2751766563) (lf 123709622493385) (lf 1753174) (lf 2751766563))) (node (node (lf 22541666164741) (lf 3959840787) (lf 860263) (lf 22541666164741)) (node (lf 117108257235077) (lf 69823216672815) (lf 8523833403) (lf 117108257235077)) (node (lf 6375858207) (lf 5167947789) (lf 3227973) (lf 6375858207)) (node (lf 56628540203047) (lf 53332555767837) (lf 56628540203047) (lf 56628540203047))) (node (node (lf 86321394720901) (lf 531458844581478422) (lf 7449960491) (lf 86321394720901)) (node (lf 118208171532435) (lf 35738356260897) (lf 2105599) (lf 118208171532435)) (node (lf 53328528777241) (lf 1745107) (lf 3342685) (lf 53328528777241)) (node (lf 11342766217) (lf 1576329145188270110) (lf 11342766217) (lf 11342766217))) (node (node (lf 9731940489) (lf 4501275802401721630746) (lf 974899) (lf 9731940489)) (node (lf 7969714099905612644488) (lf 5704818693) (lf 3326211) (lf 7969714099905612644488)) (node (lf 106113677893785) (lf 47834326425623) (lf 92369446043676) (lf 106113677893785)) (node (lf 32988570402828) (lf 9445746397716005126304) (lf 32988570402828) (lf 32988570402828)))) (node (node (node (lf 4630618117) (lf 3288670225) (lf 4353900032388126785574) (lf 4630618117)) (node (lf 15944596496403) (lf 35738356244527) (lf 8523800663) (lf 15944596496403)) (node (lf 103914654638229) (lf 468414498119122952) (lf 3277079) (lf 103914654638229)) (node (lf 335909) (lf 1008925627905638600) (lf 105565330604086) (lf 335909))) (node (node (lf 40134926082057) (lf 12282388627) (lf 7047274537) (lf 40134926082057)) (node (lf 30238247673875) (lf 140200686117039) (lf 2089087) (lf 30238247673875)) (node (lf 10671579287) (lf 53331750363153) (lf 3162443) (lf 10671579287)) (node (lf 127005338443943) (lf 1567303803253391388) (lf 127005338443943) (lf 127005338443943))) (node (node (lf 1302673) (lf 12953510057) (lf 61030076833839) (lf 1302673)) (node (lf 963857191877664914) (lf 35738289143840) (lf 17249067201) (lf 963857191877664914)) (node (lf 35736342700049) (lf 1728659) (lf 3342687) (lf 35736342700049)) (node (lf 3959775267) (lf 17114587351) (lf 3959775267) (lf 3959775267))) (node (node (lf 10805715081) (lf 855787295844221098) (lf 811091) (lf 10805715081)) (node (lf 1270046982769172498) (lf 13423386756) (lf 3227913) (lf 1270046982769172498)) (node (lf 123705863905425) (lf 531476438915268630) (lf 123155772080156) (lf 123705863905425)) (node (lf 7449485359) (lf 843875) (lf 7449485359) (lf 7449485359)))) (node (node (node (lf 2508919334607006007301) (lf 12953460911) (lf 131407143297191) (lf 2508919334607006007301)) (node (lf 46731190542357) (lf 35738356211743) (lf 7986667575) (lf 46731190542357)) (node (lf 8117414155484147122316) (lf 8560226109437932765320) (lf 3211559) (lf 8117414155484147122316)) (node (lf 11275640994) (lf 1827037) (lf 11275640994) (lf 11275640994))) (node (node (lf 84122371432581) (lf 1499191) (lf 7047028777) (lf 84122371432581)) (node (lf 30238650327059) (lf 140200551866551) (lf 572024230805094462) (lf 30238650327059)) (node (lf 14966841503) (lf 14027399313) (lf 3342667) (lf 14966841503)) (node (lf 819750800968704162) (lf 1810589) (lf 819750800968704162) (lf 819750800968704162))) (node (node (lf 2214731789) (lf 12886393000) (lf 17114718439) (lf 2214731789)) (node (lf 17593863946260) (lf 12953575613) (lf 3162371) (lf 17593863946260)) (node (lf 87045020344130017658339344) (lf 50583239802948) (lf 3309935) (lf 87045020344130017658339344)) (node (lf 12483649698) (lf 53332689952801) (lf 12483649698) (lf 12483649698))) (node (node (lf 3422724115) (lf 1548349) (lf 2023651) (lf 3422724115)) (node (lf 12550627475) (lf 179226167279687) (lf 3326221) (lf 12550627475)) (node (lf 2617548835) (lf 9076798002144061472918) (lf 109962437656616) (lf 2617548835)) (node (lf 7449600047) (lf 6913024035) (lf 7449600047) (lf 7449600047))))))
set_option maxRecDepth 524288 in
private def p2196008 : Prog := (q (q (ReplayFast.packedGroup 6 0xb6a33ac2e9081518b610a862c8ce7053c06f4671853e19be0a482d68b8f080c2e3466d847603ec13c45c7830e0772111c2230b8d19ae293853a8cc70d9c330c3690cbf00a417b4655805e02740724237846a08dc0054651845208ac271462d832e17c2303c497078e12f22fac09f029a17d22f1c44b08f915161fc85a88a7b048c09683e489ff0fe420141d3844e02ec0e944e18a760fec272449184260a8c16a4423888612a420081bb08450d761fd866281bb03742bd42a785260b5a107c4a70bc507e60a382d683db07f40e541d3854e092a06ec0dd0b1904fe1e284c081bb15ac32a858701ba10f4246813f01420264257819708160d7420282ed07f2151209fc13f050a123432881970bf60bb417781d2829700cc0a580e483a7065c24684af0bda10142f0847908ee0fe429285450a0603d415581f8827f123432881970bf6101417682ef08ee0fe409f865e831f085c0e3413f8c5a149429f850309fe083c0e9804d03d9037609f843d0142026404f8571096a09fc1478589052e14f410a829901b904fe21e84b5027e16520abc491098904fe0ab8607032e164409f83d30b160cf41f741578cc20a0410a819705ba07340f985fb029a00bc19784e081bb0b740ab80dd0a0607340c784e28c0f16241478571032e181c321466982b60b72333c4930b09195632a85868ccb0ac415785028cc7064420246618066055c0724283850616b232fc361076b151c1da45c3838e003c0e543ff87fe105a2a9c32b06520d922a2c53f09de08b42a2454786c20cb41b143b589d615341da43cd8a02141c2a38553079a0d142e18361065a0ed232ac6550cbb133c2ca465b828e0a6416b429784260a5c16a4651895e049c32880de8cab195432cc29b0a7917ae1a283470bd60322328c4af025a1942093c125024e130232bc4af0796194232ac4db0b11194e14d84c0836b14840da4651855a1302327c0f1078a0ea2301c29b0c0509be07a826e89c307cc0f5804d03b2138427d464d85460a94276464b867213842a04649895e0a6c2ed46478116035a322c15b029a15da321c09f075e0d82320c4af0bb518fe17484068c7b13bc31dc3ad0a7d176e24b85da8c7313b429383008c6f127431ac1ab086618ce1fb8416827f10fc17485fa827304e409f83a88c630f2c2dd462d8066056407245e1842e01240f94271868e0d820fcc4af097e09c40fc844f0acf01542af845a8acb12141bc453d842a14f2285c1a5031e0722181c50b0605158e0cb81cc8abb12641244555847608e400545338a6609e22a4c3f908f915161fd847c884b109423f84288a6703fc005452b893e18b2277c52b09dd1466295851889ff14ac27f44f98a5613e202ac55500a9000e2aa800289d3157427445218ac6148228ac5630a29143e2b1850e8a4f158c29945258ace1782271c56709c514362b385488a13159c29345058ace143227ec56709f914062b28500869715141a542318a4a08c202ac50900a91406280805489db141402a400389da000a274c4e9000513be27780028b43127c2d045ab886616aa30ac34f0c2917b621785ec8bcf089c2f3462f87ee1052210c4a7060a1082316c345017a0dca190c3050641141e28380548bd7000c2f5851289c7138c001462b8356072229cc47908090c9e193845b0a72159c2ac41898312122a314c35d06bd147628e805482bf01540af851d8a02159428e437f894e0c141bf45078aba141a313c44308be11aa312c34506bd0d7623b835d080d0b1e1d0839f06f10b1616282c700b5188e239835e8c430d141ba44df8aca137c001452f8ac614ba27bc56309ed187e1a9837c8c3b0a5416b453f8a7e0c9a30dc48106cd18661e183688c2f0d341c283688c2b0eec1d44321808a0c82309c47306c1184605d80b709cd180617486008c1f02f424f824a8c1b0bf420b45038a060152305c21505b918260aa82dc8c0f11dc2024605868a0d82301c2830c0514ee29d83268c07053416b460187ee100a2ffc15b01bd17f61d785f68bf7101c23b83628bf30ba42e145f785d20d922fac03701c914f614082d489d70c9c275853c8be700dc07045f1886606ac0e34529835610e40e441a1877617c20cfc19f000e0682159c0550566141c2ae85288be30d3c1b5453782820b5a112c34f06cd087e112821f00b513862708537064d17be066830506f917b61fb84048bd7159c27144c5868a0dca261c31700ce0c52236c4c508da130a134c4af04d117a623784750981179e24c82a90495179607c82bd04f1178e18283808bc314e419342c385820b0c02d45df815a0f0c1a683688bbb0a3413c45db878e13022e7c27904f604d42e745d9851a12d22ebc3c30bab0a3c25a45d3878205c42e8c33d072a0fca15cc2b70572016a2e7c20500b5173618284a706f9172e1d781128b93129426445c7843a016a2e2c34f06d1170e1a283628b830ebc1b2451b8ace146a2dfc25d0b1110261fb84088b7b0aa426045bb80aa0c9c28185670a7116e61e184b48b6f0ebc0aa83e48b6b04dc04880d48b67053416e45b180aa00f4280856509e5142e29a84f180aa13c428545af82b60b5a2d6c15505ad16ae1fb85a9832e1012273c00300aa138c2b3850289cb000c27384e48b4f0d4c1c045a580060c9c27285630a75168e0b9816500b5168606183c9053e167e1b9847b0495) (q (ReplayFast.packedGroup 6 0x4fc037c2e906c500fe2bd818b06aa00fa020c5b7075e0f141bd837f0686162c174835e807f15c4068836d078e08cc28c8025047e036c14680ed0b26163426280b5042a00fc0b6804101de0b5403781210756024a020c16d01de0104037858b024211041d581ec81a303442b842bb819a17bc1d2837e81a300942c7828d0466179406682bb01a2016c0b680328a9f0cac2dd4547850e182a248c06b07cd0aee24882bb033d04fe1a18473027e0dea15dc2bd0576016c35f86c88a3316ac2bd4495846a0b5a248c0cd09560c2430f402584b600920b0c2d705aa01a4108816088b3138c28f81b08667058c3624283850605542b842838b1e0f1c1f283af0ae1084e25f849508aa18c20e0c4af0ca5067e11980ea833b018c0e6404f8d1211f2012c5890b22165401280cd016a013c2c9858f078e0ddc0ab82fd0b1a0e4c2c54025804a1642062c4910a3100962ca8025018a08cc0ce40c58af617dc01280c50af6062c076c3c3015a03b414980ea81db163c1e385db0ce611b425680ed0282067a076c2db065603b410982fd064d067e14680fd0235031601280c5033b062c33540c5804a0e5c185804f047e036c07582930af616342c785db078e0d14256846d02ae03b40a4815d018a11642c940c58d12141c2a3851701890466053854e81db0b6c19583e70436192a075c0fd0bb9024e15283c70c0a055c1f280c502ba14543264025804a08cc0cf40258af600940758283012609fc1998570812712ac08c809281d703b40758033033d024e12a818704ed00ce14680fd01250096027838d004a0a0c18484ab00660a4c12a81c1040609f41d385a682330a4c019c60900570a1c2b8402581d6013c1c680ed070e067c184803309560a342f2811905760094005802b00b50096012819c8233095413b820303810096146802501fa0462335c5830c9215f2304c21505a9013e12d804e8a9f02ac005404f809e16220a9c1530d4514d62a783b6809f013c2c8451988960b7416b821b0c99112e0a2815109d9013e206823f01b6013c185838d072616542bd858f0b1a0f1c1a2862902ae0c0429885350a4e146422586570292057430484910c71195e1958524889712b430385db08960a94341847c8c530f1c3434329878e176c339862507c212b418083290cd518261a28149059e03142ed85470a7712b429d42838b0e15c414d8282809f013c2bd85f78ae20d561438333842a1822169c4ed0c9a084c16d41ed878e1a941f083e506660b4c0a482cf0bb619cc2368689062207b2027c3550b2a013c2fb85870b1a0e1c324858e8bef013c11985e50b1a0e1c1ed83df81fa1852027c04f06ab0a342ca819f831615ea027c59501d6013a07dc4af0b0d013e0278359072e08d407d857a831719642c340fb86da1034248843d0b16161c17484af0536195c26082d505ae01a41ef86cc809f03b41ac8397019a08cc07d804f0802067c0c5428185d218a42fb40fb846603ea027c233001600fc02783bf024109d60a483e4846b0a042c3418b8376062c11a8275012500fe06885e500b500ae01f804f0055034625481bd05760952049c3bf023500ce1aa80d101260e9c01944c388021b0a18bc317098600e2366c30306291b2e1d583e48d9305b40774175867e189a0b3c17502ce016a363c3d7098d177e1c385de8d8b05b402d46c38376109a360c29308a60f1426646bf8082016a1b4c36906360daa35ec4cf096916e62ab83ce86cf0a342dc402986ce00a41b4467b86a619ea195c3e506560f9a07dc35501f51aee14a82d48d7313bc29a46b785ca102a085c10b020a0f9235ac3c70b6d1ace0a080dc8d1f0bf41b845658d1e140a128c565085503ee07d866d04a2024a358c15d09e11576113855c8d5f0dbc20b46ad8a4a0844355c2190a051a9e11580b7049911be21e857a849f04ac06f4247849e11bc123469981ce08d20dac1b50c991576154855c84e302641384693878212d233fc2e90a59047607e811c8ac703f413c42f580fa038a015c2f50055147601d84f90a69058628e8160887f10fc2b1467b81fa0ea22f7c4ab0bdd19ce24b86988b3f127c2cf463f893e19ea300c49b0cfd121624286aa8bdf0e342f7443188621802019c4ab0d4d00be019802f0d2514ce1fb84310c7d081605e867281ff03fc11d8009000a14cc102827a8cff19fc1ba46ab86ce0da4014808b001517f604f85fc8c6710c431946a985ee0daa353c35501a20e02352c33702ba0fa2351c33707cd183621883f70c191a8619b83188d3f0b9c17585a48d330f1c2ed847306e102460488698892b12541518459097d081610281dc8d3b118c264469b8932199428183cb09811a6609b80d68d2f0f4c265402380460be234ac48d05421302214c4a7088e0c142144357850a09aa046c357011a0ea2296c36308ee100a270c3f909c1137e26f852d05e1139e022832289ab1354263406380ce018c1f341a7834e069427346938ca2140a348c47b06e9188624e80bd05fa1882347c0990142138a346c2d505ba19c414e815d0b751a2e15182a50b75031603e80c486fb0b942014235846a12a40dd825486f30df41bc813d0116035227dc50109f60132344c4ad0b751a1e1a283708d0b17a41244683810a0312340c34d06cd19fe23b84128cfb0eec1b4467b817a183c23d83728cf30eec25a467782b6) (ReplayFast.packedGroup 6 0x1ba051c58d004b009405184d900de08d2051c0a301da031401283dd091a0b5c091816081470a1c06280c90ad600941ee80a3020a162a083c593060a163a082c4d905ae05041dc85d081470ba408282d7020e028a076c0ed0b09032601284d9042a032416a40ed8ad6031401280ed027f096c2bd40a3828a0544174843b08620844225830309ee0c5418b82510146154a076c43d078615c4076813f0b15041e17485f9020e1892082c2d505b604140848364818b163415085850536161c11982930ad606d406280ea81db13642e940c58616096c2bd846f050e031427b81fb01da065c10a82ef007607320dac233052606d4075c0eb0ae106d614382d30b160ba412d857b01db07ec06284f70542065c10a80ed080e071c1fd81b4804b123425b82cd004a000c2b642d3887a10ec12d857e85030f1c31f4271878a1b2a079c4af01e60f2c2f4835684bf0e042da83a884a314042a0833a843702f4348860e83f7086c0fd41b5854606d205fc031017d03b621b83f701da065c10a85470a6607340a8803a824f12a40dc82548247048c0938475049508c624e8433097103be14680ee843b126c306420b89461b1a101c4a90985034e069805a83f7054416e41df8ca2092a0cfc14d013e037a087c4ad08e6067a064c27f01330ee425a406f805600b61e085d880470c740118322802f077c10540038b2212dc1668025019215ac0ad825f0536000c2c3827f051a0b742b881e7013e172a001c4b7059a09c42bd80250ad6056c064818d05260a6c15082a3054a161c2c2823304f209dc07880170ae2179400180df01ca00b400781930bd601bc2c585b100ba016c10e820308920742001c4b7059a032413882930536161c1508585004a15ac119827901e2005c2b883a70132028408783ad06b6064c27084e5000608c429d847c821f0a6c2c3815b04a1005e0ad809f075e043c2e0801703f509c625b82cd004a070c132425f82b616bc0f282da83f7056c0d640c9896e0b34064419f876a184a0a5c43b0805048610a843e819303240fd859102b6048413f82d70536161c1468571013e0ebc2e08113002e06b2090c59103f603240ad81210ae2027c1d785c101ca00440d641218b2207ec064815b0296048414982a1053616140cf858684a30f941e382130b1d04862bd858b0b220b5c12883ab0bda04842c78235089217b425a859308ca10a421080fd0b8e121c13d42518b220b5c1f283c5078e163c11a8213877e19ea0a5c59100a20ba421d84070bf60fec1fc80a1013218f2064c1fb0b22056c064821304fe182a064c15b013e0ebc32185f502961ad42db80df04e209d41a1858b05a6163c1e280b50a4e145410782ff019218d42c942138b2207ec2b8821305260a8414d85850b0e08cc2b14213842a19da0fdc0250ad506ee0fd8414835b0d941f480e500ce154c1898339007a13e42a1411d80c6038a077c3bf0239031e33886ad0d1900960128594817f00d40d340258b2200942c440a7869e19f2027c4ef06950096012804f017e031c2c282a1014e16b42b840a7809e02fc05340c7814e00aa05fc0250b0a02fc063815505420b5a063c287017f15c402780ad070e00942c2858f0a2219240a080330b0d02a63308680809f1634054804f0b7d014621d8280809f11041948051009e163a028c2a1078e03bc342404f8542066405480db04be031c1d681bb0492092c028807d068e02fc1b182e5009e164c2238320809f0fdc0d7804e80a302d41b683a50b2606b402882ef033610220ddc2a108ea17a410983c504a2164a063c36d0542066404980db04ea031c11581ba818f0924063824a837711ec114836106be0bbc0dd4275879609d2077c2a1078e144427485a10c5211b40ae82fd01dd01ae0ae82db00d60fa2194c58d015216fc2208329072e0c2c2c784e985420f1c090862908da17a42088248865311041c6825f86da036c194858b05d2097c0c9819b00a20d1c03e836286530a8412584790b1610ec1748402818f031c1b08473098a12fc28b81fd0a0d031e03e80c70a26145c2828507014a07f400d832880a313bc27484e30a2e031c02980510a7a1a6c256863a812705540494401880208e42454511878e0a8434a847508e612b412485a106e211b41f381fd08220cd622d83270ac20cd427844c5868a0d1c06344b9835618ba0ccc15d04320b6a076c19901d90dfe0e585c300750946182837f016a0942248c513018d094625382470496068c23a85e9097e0f142298250874b0dfc1d285cc888300942c240ef83fa03ba215c3b10d110f0e10a828705a90d560a486b08653188c25f42bb804e0bda141c6b70341097e21d867483db1ae418041bb89d21444052418b80d2124209fc1970ce9048631485db060212b41948531075a1492077c69508da12b42b340ed85de101a068c47d09721052054c25f004b165412d8591004a1622053c0ad0786171201fc063039500962bd803f0a32009405680af0152164c2b8800b02aa1a641498093850e0b5a012c025007e146404982830b19024e2c680ab014e164c2c783c7095218a417d800b0d3210040dd82930856114c2364025807e14642558025015e02a41a682370016122c020c4010b2500960c5858d019a12ac28c80250126164c0208570812708cc06684ab007e025428c802501d60a4c2c982bb0b16))) (q (q (ReplayFast.packedGroup 6 0xf9a00cc15f076e0f92009c06100020abc15882a905420f1c24980bd04860dcc1bb811d049a11cc1a486650c72015430385090abe030c0d385f3013a0064009845b0512113c0f840c3878e02f4249837705f60004121824d034601841b984730c0e114c0f682af0562047402a852308ee06cc0bf842d0809018600083c70926018405e824306e60ddc12684730822181a030c001078e124c03081ab086e030c068824388f6090c1b940d181a20932061c3c708ee030c1b840d18d5e0342061c471081e181a030c001054200e62b585bf0af5000614083c70926167c2ed846d0bd2030c0608473095a114c1248371034607f417d841103da0cd421683e100c2140402a80510d1213cc291832d063202fc01c8001036501861e384930bb611b4256859f018617a412481fd08e60dc4208833507c2068c22982fb03da10b4156806306320cb4193405f80be01841f342ad878e176c2368473095a0dc418085270ab6116a01fc3c7007e062e1e3818a817702f405d84ed0c22149c15643c18ca2077c12480b7034a138a114c4e509c2064411481a503090ece21d82e9080619fc20584ff08ee0fec00c809b06be13bc1d9853e87730eec054417382e6016a1dac4670999013e027847c867b066c175840681eb03d42d242cb8426075c1654299853219ba0bdc33d06c905ae0b5817b00b5010e02181d080cb03f40324397860a05ec0b58396845b07ec11643a5804a1632059c103016502a61a680a885730cbc15c407986da01e41b2439d87ee10bc2014399871e198a1cbc05b043e084c2354179867605e41b14051893e01420acc43902b10e5624d868e820b125c082404d80ae01320a3c499028d09c626b827087230f741cc438f87ba0e721c5c3dd07b50e261f8859087070fbc2c8436d87da16421b2c3eb0b210d8e1f9859082ef05dc2c8417b82f616420b2c1650b2105a60b4859082d705ac2c8435b87a216421abc3b90b2105e60bc859086970e0c2c843418716164219ec3890b210cee1ca8590865f0d042c84329867a1642190c3d50b210c761e9859082e305c42c8417382e6164218bc3910b210c5626c8590861313442c8430589ba1642181c38f0b210b4e25d83e485931024294830f0c6d00260048007016505d62f68174823707e410d837880cb01942e7811a845b075c263413b870a08b206ac0d5026704ec09982e281c302f42f340b98172038215bc34d03f2122a100c201037d0ab617f83fe80d3112419f8068854707dc0fa81b903d509c623182b70999049e093859284d310042c9417582ea164a101c2030b25083e107859284a3108c2c9424f8c4e164a116c5cd0b2506f60de8592836f06dc2c94223883e164a10dc3050b25084e2308592841710642c941b98372164a0fdc4a10b2507e6253859283ef11142c941f58952164a0f9c4430b2507b6212859283d7109c2c941d788be164a0dac41d0b25067e20d859282c310341844159806e18aa08ec159023905462f6801d0805051e25785bc828702ec0a180de828b11fc265402580060092079c2ad01e504ae19b83e0824b0dcc1b880b903d90286247843505fa0282013c02705f1048e0f9832f0815028605e80a10c021b041bb410f867e11aa082c3c706ed03160aa828705b9026604f820480a30dcc1b880c30c7100b625e846d03ea1a22015c29f03f1000e0018595005a09fc082802b018a1912015c099020a00b401582db041a09fc14381e50aee133c35e83ab07d217b402883310af2189c2ba4099805a09fc2688098820b00b413f83bf0d7900be108802e80e307942024065823e01c408d402d805a0192076c05b05861a72016c02d029a03b2016c4cf005a16440ad80ed80560b5a016c571005a12941e083d301da1352016c571005616140168587044e0f041e980ed0416183c2c740ed88c6119c2d183ee8143127c10d4083826a0b22034c043063d019600185948057000c0158594805f019410a85b0805700bc0158293005e09fc167808301da16442418068810700bc11a8293005e09fc2b14069899e1af413884ca805f000c041802f014216440ad82dd099e07d40348585094a0a4c26584c9078a114c0c582b30a06195c25881d907f21142050c02f0b0a129414984d10d2d00be0418295053a0a7c24f80bd0b0e04142508593021e16440ad82dd0c4217fc07180a100ca00bc2d8410f89a200b40cf8570820b020c05e829302ae0f1426784ca81ef0f14295402f835600bc12640ed89a21a4a064c3d70425020e149858f0946133c1eb84ca80df04941274069825604bc0ab404d8446032200ac1ef03d60054026400380de123400183dd010603b42c3829b095e196c16a82d7097e01a40fb810501d61592076c0830c06161a075c22d03ae09a2041c06f091a000c04180eb05aa0b5c0348141028e08441ee8571020a025401940eb81060a4c1508585046603aa041c26701da01bc0a6809f033e0b5c16e80e5016a0a4c15282a300ca043c11981270246020c281851b01ed048e04f810d03ce17b42c9410f85421612082c48d021e0f3426040ed80de1234001835901da036c08281230ade15f41e0829b0a6e0372091c6590ae60f04359860a820b053430182dd042a15f2076c48d00061364076802d0ae103b62bd814d00de182a064c04300f5031626c809880df08d4246800309b2) (ReplayFast.packedGroup 6 0x1aa044c4f10a85010e2248175031a010a043c32903e60e5a00dc01b0495021618183bb0d51020612d858480ff115c0ea845080db0ca40bc406b86520c241b240638876162a02fc3bb06520d6c1b2405d858a132a029c1970af500d61fb8063006a182c10e843b00a50156031860b08760fdc01a821d00ba014e16e821900a6015202ec01505ae017c1848063091e182c21d84310b1a0bf41fb841308a600d410e8015077617b4201819305ca017405082d70ad60a4c18b861b0991017617e848f0826114c2c280550b92017416240638862163c00a830b0b1a0d2c1dc405f8542165201ac43b0679005600a80350125014e0c985ec806b014c1088015050e0554247843b0a8e052c17582e707ee00d4338812f02520f9c1868633082617b40c981e703621164086851f00fe02040358524806b0fdc21d848f02960bac0298211043213b42908503002a05542a3805f006a13c42ab828705ce16ec2f6819303ce06c4272816505420f3c1f3830d082601ac04080890219017e1fb843b091e014c10c821109e2155c00a8155029618cc10e8415061a0f9c25d83ce80a7031400ac43b002a084402981970352071a029c48f0876052c174812d002a08441fb811d05b6056c02982eb025615ac12d8585035e091c12480850ca2124200ac14b07ee10ec247801508261054186830f0242017c28f80870bda064c0d8806302d207a416d806d017e140a031c08705ba19c4355405f891e10ec1fb814b05d20b9c096801508260c3402f852508a217b40f181e10cd2051a02fc50d0a4a12b41db83e907c205241aa85b8806b060c32881b0802b052c173843b091e00540cb8545042a071c21f8411006a0c4c08583e7029216ea00ac14b05ce0ba400a816900be14942758559010e153422e82db076e054a02fc14b05d204b4247843b05ce00540b482eb07ee11542f6819303d2017c28f8551010e0b6c05f8503079e018a05fc12f053e0f9c18680be810f05240ae850280bf115428684e3076e1a9402f82cf02920d5427685570a420f3c04383e080bf0f9416d812f09e216e200ac48f08760fdc0a582e905ce055c2278455025a0bac2f6819300be13f428683b70d4a00540b5814902be0f920b5c6a509c6115427884ed0aae14841e783e507c20b44043c30d017e19440ef808700d5017e28f855102d60f3c281805f04320574031c33700c601b20b5c48f029219c405f830d07ce057e09782d682af149427581570ab2153410c845d076e09d42dd412d891e10ec10e83f705fa104c0fe814b05ce0ba40b58545091e10ec1fb814b05d20b9c17e8413043a07f40b585ed03260bac0af816902e60f24096850d09c60edc1a486a500d608ac02a412d83fa147c28181b10d4a05741db82db0a96090409684e482e70bf4247839506ee0d2427184590b4209140cc850282d71494275853f0ab215341aa845d076e0b4c339416983ca17b20afc43b043a0fdc0a582eb05ce057c10c816502fe17b20b2c48f05fa104c0fe80550b42031c28184e30ca204b61a4806a80ab123c17e841303fa02fc22c8523069201541ba812d0d1d057e247843b043a0fdc17e841303fa052c17582e705d2055c22785ed03de064c0af8459069201ac042837482bf168416e815d09f5055e29284eb0a7e15642a6835508ba0edc16c81538d4a1a2a0a5c3f70295051e2b585710b1a177c2c7412b8b0615a42b785df0b0104760ff81ba82170fdc319841303fa18c422e85250ab104260b28172820b1614000858e817716d41c040a5844e0aa4257826b0c9e051a03ec14f0caa10f424981ab046218dc35382ff0a620f04271865103fe0644126818f017501ae22685e28037000c035853d09da143c28a84c506be0d8400d807d0149034616b8141001900ce01980ab0aa9030e18286788183135c138816b070502fe209841703fa06c204ec3c5078e0eec181831506520d92041c3bb069e198a030c3bb0449013619f804c80a304dc1d4403f86420e0a01dc31d06ae0e0a018c47908e209aa012c58d004a1652016c17702d2016a00fc3510015007615f85628033131c26582c505860824041401384320844276400f87060db4194839a801b0c0c1948362800300342bd800105421624009825d0ad5003621e800d078e124c009806100020abc007803f00c609140d2815706e60ddc23983490c0e006429885590602116c0a9812b0d420c9429a801d09dd00660ca84e2801f0f1c12182af05620a84332801f001e0dcc1b880c1048a00642e181cb09c60c440c083e107ce11f4215815e801f01542af84ed08e60d24303801908b60c94227800f039606540d3400f8692003c114401f85620abc28084f30cca0f1c31c8051020a0d24122837f003307140ca850b09c5003624983c70002090c0098061055e0ac415080bf0cca140402a850d09e615042af801f049a07240e380c1005a18e4028803b0d0e11cc006860708b60c942278019067202740f8402d878e01542af803109c600b41b8847308ee181c0c2844f08b500b61e3836f06220f841f3815f07621a2429285e30059007e00082af05620f1c24980bf00aa157c0098061048a055c1b9837708e60d24303863908b60c94227801e817f0f1c0c5819c803f000415782b105420f1c05f81cd031619940d3850d0032012c0f8810b003e0c3404ec3e10212)) (q (ReplayFast.packedGroup 6 0x161c1a7800904fe02942c2808501e612342c58063004a0aac12b857b032e15142f0840b05ce16ea014c00901e6095c1c983850af611bc2b5858f032e15142f08641029e0274155854e801f024430a813d00fd002e1dd834f0b16002c03186630b0a08cc0048015001e0fd4014838f04b616a42bd4029859a0d2c1c3856b02b600c41498029016a037c04a837d06d500c60ad85af00e20b6a005c3bb069e0a8400480010b1e00c42c5801503f2024c1348087010603fc050800b01120682018c0090002163c1c2806105ca0e741c283bb015e00c408540af87760d3c0078585001200dc000858f03f2185c15b838506f202bc2aa400f83ea003a050c2bb0cbe0282006c00d0b8902c615e807e81570d3408d80a68153040c14840a382060402050c11f0ae102260588570810f0a342b84085851e15c2041c0fd0ae101fe25b838a80f3131c2ca407589921652039c3d70b2901b60eb859480d7134c2ca406583f6165202fc4a30b2901661fb81508097123425e401d875e0072021c3fd00fd00ce0888113009603d200ec09f029e044a00dc58d003a161c11a8299000615ac00d83ad00660574021825b0cce161435d8227052a031c009824b017e145426240438af611bc14b85450b75006e11a85870532000c2b5803302aa057400d825b0af611bc10a8197052e151409185ba8037199c2c286bb044e0a54108801a8067000c2b5861d0c1604fc2c2401d8b1a000c00e8571075e05542db83e9078a028c2ca80c501260ecc10c8211052604bc28084cf0a82132c0a2833909060bb402f401d80d61634001856b00660a340518595003a0b04021401d8b1a000c2b5801d066603ba00ec06b0b1a000c2b5803300b2007402b80f90bba028c161859480b31634001856b00660a3402c80a30b2a0b0c021c2770cda076c005401d80b601d4039858d000615ac019828d01461654064806501fa00742c78095023209ec2c285f9030e162c267824f008618b42bd406b8b1a000c2b580ab051a00cc032405f8c4a0d7c2c783430219017627685bb09ca0764117826e80ab009c18f40538426081c0f6403f81120ce201bc5850002041a018c041090900b61df8570801f08cc245400d877a15c2004c00d001200dc018400986ae0c54194800906b605ea004c00f005a095c004402d801a1634194831506ae0034016856b006e15c400c858f0b0a02f406f814101ee0e0a00cc09f0b19003e016800d062a0d5c0048019007e003a00cc0190b2a00b42b5800d0b1a0c2c01b8571091a0f14237809f0a5a163c2bd851905de0d141ae8124807f14640434037862a0d5c2ea8008805b0c541ab80090baa15c418a8357001201b4006802c806315c4016c58d0766162a006c009062a0d5c006806d062e020a006c00d062a0d5c1a5805f0151003618a8009003216542b580c30516175c2b8800d06060c1c2c3858b0b1e10ec0708585005a0b9c175803104ae15ea018c5a9006e0284270402d8806102c0958052801b0c541ab80090186020c170800c804b12bc07584c1078a1854078826b006209b4117840303b21a7a004c31506ae00642ca8009004a0d3c33c827f0b121614150802d0ad6029402a82d6805b162400c859500121614150831506ae009433c827f062e034404140098032165401685890032165400483170ad60c5433c827f06060d3c1ab848d007e10bc02e829b095e070416a83c5075203c4136826b03c214e201fc06b001201e418b8085007e00a203cc317069e024403c83210c2900fe00483170ad60c541ab806b06060c1c33c827f05260b5c16a8141029a08542b883670af607dc0dc81ed08ce00fc165408580d600241818307062e121c151826480f30c5c32380d7000a021202ec03b00ab05342b883670b0d00ee02a858a8053049c1324009862a0d5c01d80db004a0d3c33c80830b8a00a413f8329001a08dc1b28141022e0c841d38291001205f402c81dd04fa0a4c16b8588804b0064012403b8ad6006418a835700760ca4094805d01d2171201dc595010600ea035c35b06a612ac035856b019a0d041bd406b803201e4035835706b60d4c1d4831506da045425a407981b60d5c1ad835307520c54060836d026201e2060c01900d501e61b6807902f901ae1a58025804a162202ec5950077028c2c4402d874a162200cc31d06ae006418a80c105720ed200cc02d003201ac041813b0b1900b618a831d0459006618e831500320cbc194802d04c20c5c2c580ed0b1900b6252805c80330c5401d8019062a132c2668463094a00b413040198b12006418a8109000615ac0bb803a8213006402c83150076042409a858d0cf209cc30a41358b1a0a4433c4019862a00642c6867907760c5c1c1813502fa045430a4019862a08b400c80030ad60cec09dc4310b15006616282c305260c542cc8597044e0d5c1c180190902128c35e859d0c1e0ea42b58115067615c41d9859a81db0c54218822c806708ec11c800b01da00ca096c4990b0903b609d816d02c604b424184cf01d904ee0b78588825b05c40b180ab0912036c2ca80a30c320e1c1c583de82570fd41fb82a282530d8c1cf8388815b02b42b8412185ea039208ec4050806066c0c984de821b128c245410b869a04ea05fc4b10a9102e6034805a8143025c05c409b868e026c1b04065877e0192035c357063a) (ReplayFast.packedGroup 6 0x12000c0058589001e00042c285190006002c12b85888003001c2b58003001616240078005000200342bd819702b201f2006c0030016162400781c30bda000c000800b0b12003c2468005000e15ac1fb84db0326066c006858d0cf20a2c2c384af0bce089c05b804e801b053c1d7809f0359001e001800b0b12003c003858504b61462003c0db0006002c2c4800f085e0004003857b032e06ac31b85f108120b240e482ff042e004428e40078006036c00581c300710016001800b0b12021426d8090800700140078002800b16ac001857b04ae00240018007001a16142b5814f00d617b40c9819b0026161c14586790b1a00641d785fd0132026c072814309c60012009c009091e001c001800d0ad610bc2f6819b03260fdc201858500d6074c009858d0cf2000c0048007001a15ac247842f07ee100c2f68193033616140e980130b1a0b9400a84b3069e00a200ac1a100c202541c282050b1d004e142814f075e007404f82ed0066184c024804300b90036042806b0121001e28c825d0005001627a8551007a0f3c03383e280071624004801b06b2001414381550cba000c2b58679004a02a4108821904ce007c1498023002a0fdc2178007056601bc097809706560472003c2110056009a001c65d00120014143815500060a9c011400380060204249800900360d64002828702aa00541fb842f00760b5c16e804508920a7414f820d0432004c278852f0ac217b40c6819b03a2100c0d182f1082a0c9422e40058b12002400280030386006c32e8021046a15ac2c3815b0cb60b7416b82110432004c1498017004610bc02c80350bda064c2d8812109c900162c48009003602b4001865d00420684172800d05ee0014003834f010208fc11e802d00c6100a006c0ad07260032014c00902c20e6402f807301761852001c57b001200bc2c4800302b608542c682dd077609fc014402f8b12085400480c5005d008e0328022805f065c2c48009087a006c2b580ad050500b61fa83f700ca122a014c65d0969009e10c85ed0326066c308802f01c5009614385b2804701b403a4017852a161a005c48d074a005c031858b0016161c11a829b004900861dd80870969005e00483a5004215ac0ad80170b0e0a6c24a40178616005c0ad83bb070a185c340809505ca037c05a839d0215005e0ad858f078e00041f3832b0b0a08cc00b808701061854058827880430e941c9802102aa008c12d85470af5008e1d2858505420e4c0498021815a003200fc0930011005e062809303160844152803e801f005c26d800f00da019403c839f0969005e007806509b601b416f8074801f003c016828b0062136c00f821f0112016c00b81f30012041410d81ed0346161c2ae8584802f06f412882b5002d007e020802d010a0024010813d026e007c30a8353020a032c052402180460d3c1a98020804700c4011807100430104016828b001200dc010402387b2083a010c10504b20b8406e400f88ce003a00fc13d00a1003e020802d010a00c40f980090046009c0258047070a00a401080a103ea080c00f8237001e122c0cf82df04a90086179831f00420682014c031004600240f9802d010a0104013804b008e0a2c13f81b504160c6c1a781a10916023c0598007047a00a42c34047814e01841a782f301660234045808f021601fc02b8139008e0c8c13181b504460952025c02300620e4c053825901ce042c0504027804600b40208085051600c40f9802700960e4c273404b8062095c01b8385015500de12b80a0804f095c0da820b069e09741b4848b011e02cc003823c804700c4004804b04ae00dc018804b005a084c02081f30012008c013825d00a5009e03482e1004e0132025c02d08d2084c2298041010a0a2c01881f30012027402b80af004601541c8835301ba01dc18f82f9000a028c1d483c50b0e12bc025405580ae059c35f805500f502be0048031005a02bc042409d813a02be10d810504b202962b580190b1a0ebc052409d8046014c1c682590209014e02d839103f20d4c1ec805304bd0106259802d805a00c40208037001100b601880410436027426d82590ad612d41d5802d00321634052c6050b1d010602081f503f20286082800880a7034c1074041813a00c40f984db096a0eac01683a1073e0284052804100a602bc129820e815f002426d82590ad6053c25a83ab072202e2029c03109b607cc00481bf0402014c10982e308d60504057404180820622052c0a109b612d41cf83a1013a00c40f98257036e02941c084db096a00b41d5800904ba073c1c8832306620fa40a7856a8173008c057c33107d1029611080a5015e04cc02d40af80ae097406c40a584420b1c1c680a48143136c25a839f0742027401881f3001207b4109846908ce008c050825704ba0e4410780a581aa001406782f90171028601884db013a07cc0f68467004612d41cf83a1005a002405082590ad60e440a7820f016a006406f40a18062136c0f981ed096a0e8c0f584870082084c0ee827b08d2114c052829301f60282052c2e302ce098a050c12d097d027626d8678806300c42c6858b09b60ecc0428091805a12d2044c1f3021d01c61dd84db096a0a2c2c3808504fe0d3c05285850062095c014857b08de01840cb86b680630eec26d84b50516))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2196008 : (runProg 5 (evenMask 217) (s2196008,get4 s2196008 0) p2196008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  intro h26 h28 h44 h58 h60 h64 h90 h92 h118 h120 h122 h126 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u22 := (R (R (R Z3999 u26 26) u86 86) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u50 := (R (R (R Z4028 u26 26) u90 90) u114 114)
  have u109 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103) u117 117)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u126 (R u121 (R u109 Z3137 109) 121) 126)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2196008 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1161 71),(R u121 Z2529 121),(R u1 Z6 1)⟩,⟨(R u1 Z396 1),(R u22 Z1502 22),(R u121 Z2937 121),(R u1 Z396 1)⟩,⟨(R Z646 u69 69),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3382,(R Z646 u69 69)⟩,⟨(R u1 Z821 1),Z2222,Z3990,(R u1 Z821 1)⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1226 120),Z2641,(R u65 Z63 65)⟩,⟨Z455,Z1560,(R u121 Z3036 121),Z455⟩,⟨Z704,Z1868,Z3501,Z704⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R u109 (R u101 Z2307 101) 109),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩⟩,⟨⟨Z185,Z1352,(R u60 Z2667 60),Z185⟩,⟨Z509,Z1594,(R (R Z3234 u64 64) u191 191),Z509⟩,⟨Z758,(R u120 Z2057 120),Z3689,Z758⟩,⟨(R Z966 u67 67),(R u126 Z2371 126),(R Z966 u67 67),(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z338 7),(R (R u92 (R Z1443 u90 90) 92) u124 124),(R u120 Z2839 120),(R u7 Z338 7)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u92 Z1644 92),Z3318,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z780,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3825,Z780⟩,⟨(R u22 Z1077 22),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u22 Z1077 22),(R u22 Z1077 22)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1175 71),(R (R (R (R u50 Z2566 50) u54 54) u58 58) u178 178),(R u65 Z31 65)⟩,⟨(R u1 Z405 1),(R (R Z1523 u26 26) u62 62),(R u121 Z2944 121),(R u1 Z405 1)⟩,⟨Z668,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3388,Z668⟩,⟨(R u65 Z851 65),Z2254,(R (R Z4019 u26 26) u90 90),(R u65 Z851 65)⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1250 57),Z2645,(R u65 Z70 65)⟩,⟨Z470,Z1566,(R u121 Z3040 121),Z470⟩,⟨(R u7 Z719 7),(R u37 Z1906 37),Z3610,(R u7 Z719 7)⟩,⟨Z924,(R (R u109 Z2325 109) u125 125),Z924,Z924⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z1363 u28 28) u155 155),(R u120 Z2692 120),(R u22 Z261 22)⟩,⟨(R Z519 u3 3),Z1600,(R Z3259 u125 125),(R Z519 u3 3)⟩,⟨Z768,(R u57 Z2080 57),Z3743,Z768⟩,⟨(R (R Z994 u28 28) u148 148),Z2389,(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1469 u157 157),(R u120 (R u118 Z2889 118) 120),(R u7 Z342 7)⟩,⟨(R u92 Z584 92),(R u50 Z1726 50),Z3323,(R u92 Z584 92)⟩,⟨Z791,(R Z2166 u122 122),Z3940,Z791⟩,⟨(R u22 Z1093 22),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u22 Z1093 22),(R u22 Z1093 22)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u22 Z1184 22),Z2613,(R u1 Z39 1)⟩,⟨(R u65 Z424 65),(R (R Z1547 u86 86) u90 90),(R u60 (R u57 Z3002 57) 60),(R u65 Z424 65)⟩,⟨(R Z675 u142 142),Z1825,Z3417,(R Z675 u142 142)⟩,⟨(R u50 Z868 50),Z2262,(R (R Z4027 u26 26) u90 90),(R u50 Z868 50)⟩⟩,⟨⟨Z157,(R Z1256 u26 26),(R u50 Z2650 50),Z157⟩,⟨Z484,Z1572,(R u57 Z3123 57),Z484⟩,⟨(R u71 Z733 71),Z2011,Z3644,(R u71 Z733 71)⟩,⟨(R Z938 u3 3),Z2344,(R Z938 u3 3),(R Z938 u3 3)⟩⟩,⟨⟨(R u7 Z304 7),(R u92 Z1373 92),(R (R Z2722 u54 54) u181 181),(R u7 Z304 7)⟩,⟨Z535,Z1614,(R u126 Z3293 126),Z535⟩,⟨Z772,(R u121 Z2100 121),Z3752,Z772⟩,⟨Z1019,(R u109 Z2409 109),Z1019,Z1019⟩⟩,⟨⟨(R u71 Z362 71),(R Z1473 u157 157),(R u57 Z2923 57),(R u71 Z362 71)⟩,⟨Z599,(R Z1734 u33 33),Z3328,Z599⟩,⟨Z797,(R (R Z2191 u44 44) u171 171),(R (R Z3962 u26 26) u90 90),Z797⟩,⟨(R (R (R u22 Z1101 22) u54 54) u150 150),Z2486,(R (R (R u22 Z1101 22) u54 54) u150 150),(R (R (R u22 Z1101 22) u54 54) u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u22 Z1196 22),Z2632,(R u1 Z43 1)⟩,⟨Z444,Z1556,(R u57 Z3012 57),Z444⟩,⟨Z699,(R (R Z1844 u44 44) u164 164),Z3430,Z699⟩,⟨(R u50 Z880 50),(R Z2272 u124 124),Z4050,(R u50 Z880 50)⟩⟩,⟨⟨(R Z162 u3 3),(R u121 Z1279 121),Z2657,(R Z162 u3 3)⟩,⟨Z497,Z1589,Z3226,Z497⟩,⟨(R u71 Z745 71),(R (R Z2034 u39 39) u56 56),Z3663,(R u71 Z745 71)⟩,⟨Z952,(R u126 (R u109 Z2358 109) 126),Z952,Z952⟩⟩,⟨⟨(R u71 Z321 71),(R u92 Z1426 92),Z2824,(R u71 Z321 71)⟩,⟨(R Z544 u67 67),(R (R Z1630 u64 64) u160 160),(R u126 (R u120 Z3304 120) 126),(R Z544 u67 67)⟩,⟨Z776,Z2117,Z3820,Z776⟩,⟨(R u22 Z1032 22),(R u109 Z2421 109),(R u22 Z1032 22),(R u22 Z1032 22)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1496 u125 125),(R u57 Z2927 57),(R u71 Z369 71)⟩,⟨Z628,(R (R (R Z1763 u97 97) u102 102) u114 114),Z3359,Z628⟩,⟨Z803,Z2217,Z3975,Z803⟩,⟨(R u7 Z1145 7),(R u57 (R u50 Z2493 50) 57),(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1167 71),(R (R (R (R u50 Z2562 50) u54 54) u58 58) u178 178),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u1 Z398 1),Z1503,(R u121 Z2938 121),(R u1 Z398 1)⟩,⟨Z652,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3384,Z652⟩,⟨(R u1 Z825 1),Z2250,Z3991,(R u1 Z825 1)⟩⟩,⟨⟨(R u65 Z65 65),(R u120 Z1227 120),Z2642,(R u65 Z65 65)⟩,⟨Z458,Z1562,(R u121 Z3037 121),Z458⟩,⟨(R u7 Z710 7),Z1869,Z3505,(R u7 Z710 7)⟩,⟨Z917,(R u109 (R u101 Z2311 101) 109),Z917,Z917⟩⟩,⟨⟨Z186,Z1353,(R u120 Z2679 120),Z186⟩,⟨Z512,Z1595,(R (R Z3235 u64 64) u191 191),Z512⟩,⟨Z759,Z2064,Z3696,Z759⟩,⟨Z970,(R u126 Z2374 126),Z970,Z970⟩⟩,⟨⟨(R u7 Z339 7),(R (R u92 (R Z1444 u90 90) 92) u124 124),(R u120 Z2841 120),(R u7 Z339 7)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1656,Z3319,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z785,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3854,Z785⟩,⟨(R u22 Z1081 22),(R (R Z2457 u44 44) u176 176),(R u22 Z1081 22),(R u22 Z1081 22)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1177,(R (R (R (R u50 Z2567 50) u54 54) u58 58) u178 178),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u65 Z415 65),(R u126 Z1530 126),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u65 Z415 65)⟩,⟨Z671,Z1818,Z3390,Z671⟩,⟨Z859,Z2256,(R (R Z4022 u26 26) u90 90),Z859⟩⟩,⟨⟨Z87,(R u57 Z1251 57),Z2646,Z87⟩,⟨Z477,Z1568,(R u121 Z3041 121),Z477⟩,⟨(R u7 Z722 7),(R u37 Z1907 37),Z3613,(R u7 Z722 7)⟩,⟨Z926,Z2329,Z926,Z926⟩⟩,⟨⟨(R u22 Z264 22),(R (R Z1364 u28 28) u155 155),(R u37 Z2712 37),(R u22 Z264 22)⟩,⟨Z525,Z1603,(R Z3260 u125 125),Z525⟩,⟨Z769,(R (R Z2086 u33 33) u45 45),Z3745,Z769⟩,⟨(R (R Z995 u28 28) u148 148),Z2392,(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1470 u157 157),(R u120 Z2910 120),(R u7 Z344 7)⟩,⟨(R u92 Z588 92),(R u50 Z1728 50),Z3324,(R u92 Z588 92)⟩,⟨Z794,(R Z2168 u122 122),(R (R Z3942 u26 26) u90 90),Z794⟩,⟨(R (R (R u22 Z1098 22) u54 54) u150 150),Z2482,(R (R (R u22 Z1098 22) u54 54) u150 150),(R (R (R u22 Z1098 22) u54 54) u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1187,(R Z2615 u179 179),(R u1 Z40 1)⟩,⟨Z436,Z1553,(R u60 (R u57 Z3003 57) 60),Z436⟩,⟨(R Z678 u142 142),Z1831,Z3424,(R Z678 u142 142)⟩,⟨(R u50 (R u22 Z871 22) 50),Z2264,(R (R Z4029 u26 26) u90 90),(R u50 (R u22 Z871 22) 50)⟩⟩,⟨⟨Z158,(R u121 Z1274 121),(R u50 Z2651 50),Z158⟩,⟨(R Z487 u90 90),Z1579,(R u126 (R u118 Z3204 118) 126),(R Z487 u90 90)⟩,⟨(R u71 Z736 71),Z2022,Z3645,(R u71 Z736 71)⟩,⟨(R Z940 u3 3),Z2347,(R Z940 u3 3),(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z314 7),(R u92 Z1375 92),Z2806,(R u7 Z314 7)⟩,⟨Z538,Z1620,(R u126 Z3294 126),Z538⟩,⟨Z773,(R u121 (R u109 Z2102 109) 121),Z3754,Z773⟩,⟨(R u22 Z1025 22),(R u109 Z2411 109),(R u22 Z1025 22),(R u22 Z1025 22)⟩⟩,⟨⟨(R u71 Z363 71),Z1476,(R u57 Z2924 57),(R u71 Z363 71)⟩,⟨Z602,Z1753,Z3351,Z602⟩,⟨Z799,(R (R Z2193 u44 44) u171 171),Z3964,Z799⟩,⟨(R (R (R u22 Z1102 22) u54 54) u150 150),Z2487,(R (R (R u22 Z1102 22) u54 54) u150 150),(R (R (R u22 Z1102 22) u54 54) u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1199,Z2633,(R u1 Z44 1)⟩,⟨Z447,Z1557,(R u57 Z3013 57),Z447⟩,⟨Z701,Z1846,Z3443,Z701⟩,⟨(R u50 (R u22 Z883 22) 50),(R Z2273 u124 124),Z4067,(R u50 (R u22 Z883 22) 50)⟩⟩,⟨⟨(R Z163 u3 3),(R u121 Z1280 121),(R u60 (R u50 Z2661 50) 60),(R Z163 u3 3)⟩,⟨Z499,Z1590,Z3231,Z499⟩,⟨(R u71 Z748 71),(R (R Z2035 u39 39) u56 56),Z3665,(R u71 Z748 71)⟩,⟨Z958,(R u126 (R u109 Z2361 109) 126),Z958,Z958⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u92 Z1428 92),(R (R Z2829 u39 39) u56 56),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z546,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u126 (R u120 Z3305 120) 126),Z546⟩,⟨Z777,Z2124,Z3821,Z777⟩,⟨Z1060,(R Z2433 u103 103),Z1060,Z1060⟩⟩,⟨⟨Z386,(R Z1498 u125 125),(R u57 Z2928 57),Z386⟩,⟨Z631,Z1765,Z3372,Z631⟩,⟨Z804,Z2219,(R (R Z3981 u26 26) u90 90),Z804⟩,⟨(R u7 Z1146 7),(R u57 (R u50 Z2497 50) 57),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1169 71),(R (R (R (R u50 Z2563 50) u54 54) u58 58) u178 178),(R u65 Z21 65)⟩,⟨(R u1 Z401 1),(R u22 Z1508 22),(R u121 Z2942 121),(R u1 Z401 1)⟩,⟨Z664,Z1799,Z3385,Z664⟩,⟨(R Z833 u145 145),Z2251,(R (R Z4017 u26 26) u90 90),(R Z833 u145 145)⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1228 120),Z2643,(R u65 Z67 65)⟩,⟨(R Z461 u26 26),Z1563,(R u121 Z3038 121),(R Z461 u26 26)⟩,⟨(R u7 Z713 7),(R u37 Z1876 37),Z3560,(R u7 Z713 7)⟩,⟨Z919,(R u109 (R u101 Z2313 101) 109),Z919,Z919⟩⟩,⟨⟨Z187,Z1358,(R u120 Z2680 120),Z187⟩,⟨(R Z514 u3 3),Z1597,(R (R Z3236 u64 64) u191 191),(R Z514 u3 3)⟩,⟨Z761,(R u57 Z2067 57),Z3706,Z761⟩,⟨Z982,Z2382,Z982,Z982⟩⟩,⟨⟨(R u7 Z340 7),(R (R u92 (R Z1446 u90 90) 92) u124 124),(R u120 (R u118 Z2887 118) 120),(R u7 Z340 7)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1712,Z3321,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z788,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3866,Z788⟩,⟨(R u22 Z1087 22),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u22 Z1087 22),(R u22 Z1087 22)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1182,Z2594,(R u1 Z36 1)⟩,⟨(R u65 Z418 65),(R u126 Z1536 126),(R u60 (R u57 Z3000 57) 60),(R u65 Z418 65)⟩,⟨(R Z673 u142 142),Z1819,Z3413,(R Z673 u142 142)⟩,⟨Z864,Z2258,(R (R Z4025 u26 26) u90 90),Z864⟩⟩,⟨⟨Z141,(R u57 Z1253 57),Z2647,Z141⟩,⟨Z479,Z1569,(R u57 Z3116 57),Z479⟩,⟨(R u7 Z723 7),(R u37 Z1910 37),Z3632,(R u7 Z723 7)⟩,⟨Z932,Z2340,Z932,Z932⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1365 u28 28) u155 155),(R u37 Z2714 37),(R Z269 u5 5)⟩,⟨Z529,Z1606,(R Z3261 u125 125),Z529⟩,⟨Z770,(R u121 Z2093 121),Z3746,Z770⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2404 u39 39) u45 45),(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R Z360 u136 136),(R Z1471 u157 157),(R u57 Z2919 57),(R Z360 u136 136)⟩,⟨(R u92 Z591 92),(R u50 Z1729 50),Z3325,(R u92 Z591 92)⟩,⟨Z795,Z2170,Z3951,Z795⟩,⟨(R (R (R u22 Z1099 22) u54 54) u150 150),Z2484,(R (R (R u22 Z1099 22) u54 54) u150 150),(R (R (R u22 Z1099 22) u54 54) u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u22 Z1193 22),(R Z2616 u179 179),(R u1 Z41 1)⟩,⟨Z440,Z1554,(R u57 Z3010 57),Z440⟩,⟨Z681,(R (R Z1839 u44 44) u164 164),Z3425,Z681⟩,⟨(R u22 Z876 22),Z2267,(R (R Z4033 u26 26) u90 90),(R u22 Z876 22)⟩⟩,⟨⟨Z160,(R u121 Z1276 121),(R u60 Z2655 60),Z160⟩,⟨Z493,Z1584,(R u126 (R (R Z3207 u122 122) u125 125) 126),Z493⟩,⟨(R u71 Z739 71),Z2026,Z3651,(R u71 Z739 71)⟩,⟨(R Z943 u3 3),(R (R Z2353 u45 45) u62 62),(R Z943 u3 3),(R Z943 u3 3)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1393,Z2817,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z540 u67 67),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z3298 120),(R Z540 u67 67)⟩,⟨Z774,(R u121 Z2106 121),Z3756,Z774⟩,⟨(R u22 Z1027 22),(R u109 Z2412 109),(R u22 Z1027 22),(R u22 Z1027 22)⟩⟩,⟨⟨(R u71 Z364 71),Z1487,(R u57 Z2925 57),(R u71 Z364 71)⟩,⟨Z605,(R (R (R Z1759 u97 97) u102 102) u114 114),Z3352,Z605⟩,⟨Z801,(R (R Z2194 u44 44) u171 171),Z3968,Z801⟩,⟨(R u7 Z1137 7),Z2488,(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z1215 120),Z2637,(R u1 Z45 1)⟩,⟨Z451,Z1558,(R u57 Z3014 57),Z451⟩,⟨Z702,Z1865,Z3469,Z702⟩,⟨(R (R Z911 u86 86) u90 90),(R Z2274 u124 124),Z4071,(R (R Z911 u86 86) u90 90)⟩⟩,⟨⟨(R Z164 u3 3),(R Z1282 u90 90),(R u60 (R u50 Z2662 50) 60),(R Z164 u3 3)⟩,⟨Z503,Z1591,(R (R Z3232 u64 64) u191 191),Z503⟩,⟨(R u71 Z749 71),(R u120 Z2054 120),Z3666,(R u71 Z749 71)⟩,⟨Z961,(R u109 Z2362 109),Z961,Z961⟩⟩,⟨⟨Z334,(R u92 Z1437 92),(R (R Z2830 u39 39) u56 56),Z334⟩,⟨Z557,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u126 Z3306 126),Z557⟩,⟨Z778,Z2126,Z3823,Z778⟩,⟨(R (R (R Z1072 u69 69) u86 86) u117 117),Z2435,(R (R (R Z1072 u69 69) u86 86) u117 117),(R (R (R Z1072 u69 69) u86 86) u117 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z1499 u125 125),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u1 Z389 1)⟩,⟨(R u109 Z635 109),Z1773,Z3373,(R u109 Z635 109)⟩,⟨Z805,Z2220,Z3983,Z805⟩,⟨(R u7 Z1148 7),(R u57 Z2499 57),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1172 71),(R (R (R u50 Z2565 50) u58 58) u178 178),(R u65 Z22 65)⟩,⟨(R u1 Z402 1),(R u22 Z1514 22),(R u121 Z2943 121),(R u1 Z402 1)⟩,⟨Z665,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3386,Z665⟩,⟨(R u65 Z849 65),Z2253,(R (R Z4018 u26 26) u90 90),(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1248 57),Z2644,(R u65 Z68 65)⟩,⟨Z467,Z1565,(R u121 Z3039 121),Z467⟩,⟨(R u7 Z714 7),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45),Z3599,(R u7 Z714 7)⟩,⟨Z922,(R u109 (R u101 Z2317 101) 109),Z922,Z922⟩⟩,⟨⟨(R Z188 u67 67),(R (R Z1362 u28 28) u155 155),Z2683,(R Z188 u67 67)⟩,⟨(R Z515 u3 3),Z1598,(R Z3258 u125 125),(R Z515 u3 3)⟩,⟨Z764,(R u57 Z2074 57),Z3742,Z764⟩,⟨(R (R Z992 u28 28) u148 148),Z2388,(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z341 7),Z1447,(R u120 (R u118 Z2888 118) 120),(R u7 Z341 7)⟩,⟨(R u92 Z575 92),(R u50 Z1724 50),Z3322,(R u92 Z575 92)⟩,⟨Z790,(R Z2164 u122 122),Z3868,Z790⟩,⟨(R u22 Z1088 22),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u22 Z1088 22),(R u22 Z1088 22)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u22 Z1183 22),Z2606,(R u1 Z38 1)⟩,⟨(R u65 Z421 65),(R u126 Z1542 126),(R u60 (R u57 Z3001 57) 60),(R u65 Z421 65)⟩,⟨(R Z674 u142 142),Z1822,Z3415,(R Z674 u142 142)⟩,⟨(R u22 Z865 22),Z2260,(R (R Z4026 u26 26) u90 90),(R u22 Z865 22)⟩⟩,⟨⟨Z155,(R u57 Z1254 57),(R u60 (R u50 Z2649 50) 60),Z155⟩,⟨Z481,Z1571,(R u57 Z3118 57),Z481⟩,⟨(R u7 Z725 7),(R u37 Z1912 37),Z3635,(R u7 Z725 7)⟩,⟨Z935,Z2342,Z935,Z935⟩⟩,⟨⟨Z284,(R (R Z1366 u28 28) u155 155),(R u37 Z2716 37),Z284⟩,⟨Z532,Z1609,(R u126 (R u120 Z3292 120) 126),Z532⟩,⟨Z771,(R u121 (R u109 Z2096 109) 121),Z3749,Z771⟩,⟨(R u92 Z1004 92),(R (R Z2408 u39 39) u45 45),(R u92 Z1004 92),(R u92 Z1004 92)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1472 u157 157),(R u57 Z2922 57),(R u71 Z361 71)⟩,⟨Z594,(R u50 Z1732 50),Z3327,Z594⟩,⟨Z796,Z2185,Z3960,Z796⟩,⟨(R (R (R u22 Z1100 22) u54 54) u150 150),Z2485,(R (R (R u22 Z1100 22) u54 54) u150 150),(R (R (R u22 Z1100 22) u54 54) u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u22 Z1194 22),(R Z2618 u179 179),(R u1 Z42 1)⟩,⟨Z441,Z1555,(R u57 Z3011 57),Z441⟩,⟨Z690,(R (R Z1842 u44 44) u164 164),Z3427,Z690⟩,⟨(R u50 (R u22 Z877 22) 50),(R Z2270 u124 124),Z4035,(R u50 (R u22 Z877 22) 50)⟩⟩,⟨⟨Z161,(R u121 Z1277 121),(R u60 Z2656 60),Z161⟩,⟨Z496,Z1588,Z3211,Z496⟩,⟨(R u71 Z742 71),Z2029,Z3661,(R u71 Z742 71)⟩,⟨Z950,(R (R Z2354 u45 45) u62 62),Z950,Z950⟩⟩,⟨⟨(R u71 Z320 71),(R u92 Z1425 92),Z2819,(R u71 Z320 71)⟩,⟨(R Z541 u67 67),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z3299 120),(R Z541 u67 67)⟩,⟨Z775,(R u121 (R u109 Z2109 109) 121),Z3757,Z775⟩,⟨(R u22 Z1028 22),(R u109 Z2420 109),(R u22 Z1028 22),(R u22 Z1028 22)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1495 u125 125),(R u57 Z2926 57),(R u71 Z365 71)⟩,⟨(R (R Z625 u5 5) u45 45),(R (R (R Z1761 u97 97) u102 102) u114 114),Z3353,(R (R Z625 u5 5) u45 45)⟩,⟨Z802,(R (R Z2195 u44 44) u171 171),Z3973,Z802⟩,⟨(R u7 Z1139 7),(R u57 (R u50 Z2490 50) 57),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u120 Z1217 120),Z2639,(R Z61 u130 130)⟩,⟨Z453,Z1559,(R u57 Z3015 57),Z453⟩,⟨Z703,Z1867,Z3500,Z703⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),(R u109 (R u101 Z2304 101) 109),(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩⟩,⟨⟨Z178,Z1341,(R u50 Z2663 50),Z178⟩,⟨Z505,Z1592,(R (R Z3233 u64 64) u191 191),Z505⟩,⟨(R u71 Z751 71),(R u120 Z2056 120),Z3670,(R u71 Z751 71)⟩,⟨(R Z964 u67 67),(R u126 (R u109 Z2365 109) 126),(R Z964 u67 67),(R Z964 u67 67)⟩⟩,⟨⟨(R u7 Z336 7),(R (R u92 (R Z1442 u90 90) 92) u124 124),(R u120 Z2837 120),(R u7 Z336 7)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u92 Z1633 92),Z3317,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z779,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3824,Z779⟩,⟨(R (R (R Z1074 u69 69) u86 86) u117 117),Z2444,(R (R (R Z1074 u69 69) u86 86) u117 117),(R (R (R Z1074 u69 69) u86 86) u117 117)⟩⟩,⟨⟨(R u1 Z395 1),Z1500,(R u121 Z2936 121),(R u1 Z395 1)⟩,⟨(R u109 Z644 109),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3380,(R u109 Z644 109)⟩,⟨(R u1 Z814 1),Z2221,Z3987,(R u1 Z814 1)⟩,⟨(R u7 Z1149 7),(R u57 Z2503 57),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2196008 ok2196008)
