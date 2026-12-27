import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2374563 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15369281699) (lf 1044949476249731208) (lf 16040943787)) (node (node (lf 647199) (lf 102265050841116) (lf 647199) (lf 647199)) (lf 15906250925) (lf 51132995510293) (lf 17181909224)) (node (node (lf 47830836387863) (lf 13893058618) (lf 47830836387863) (lf 47830836387863)) (lf 104465886920854) (lf 123709890978005) (lf 3244303)) (node (node (lf 6375858207) (lf 126458065109076) (lf 6375858207) (lf 6375858207)) (lf 141300197744801) (lf 13134568226422340206660) (lf 3195211))) (node (node (node (lf 2483200005) (lf 12214255623) (lf 2483200005) (lf 2483200005)) (lf 56628540137507) (lf 5436448837) (lf 130307430383788)) (node (node (lf 2214731785) (lf 102265856147496) (lf 2214731785) (lf 2214731785)) (lf 12819226791) (lf 48934106587159) (lf 2089087)) (node (node (lf 1253401) (lf 125357211287616) (lf 1253401) (lf 1253401)) (lf 1532077) (lf 105784551419033653416149022) (lf 3326235)) (node (node (lf 53328528777241) (lf 139653412798566) (lf 53328528777241) (lf 53328528777241)) (lf 55530236715013) (lf 108203214782563847118798886) (lf 3539287))) (node (node (node (lf 581639) (lf 14362402902) (lf 581639) (lf 581639)) (lf 1384489) (lf 647239) (lf 7449976913)) (node (node (lf 10134659219) (lf 12886310976) (lf 10134659219) (lf 10134659219)) (lf 864788446912544912) (lf 53332287348809) (lf 1148555359906676926)) (node (node (lf 88520954929301) (lf 15435874371) (lf 88520954929301) (lf 88520954929301)) (lf 69823350956063) (lf 53332287299617) (lf 3309867)) (node (lf 106113677861009) (lf 56630687899719) (lf 57731273498697) (lf 3424613))) (node (node (node (lf 92919001325701) (lf 105563317338136) (lf 92919001325701) (lf 92919001325701)) (lf 792726454291169416) (lf 123709085524113) (lf 679987)) (node (node (lf 117108525670547) (lf 13087719478) (lf 117108525670547) (lf 117108525670547)) (lf 1466517) (lf 16846151899) (lf 3416479)) (node (node (lf 18143888236565) (lf 14228774996) (lf 18143888236565) (lf 18143888236565)) (lf 7084410014100092207262) (lf 1859683) (lf 3440961)) (node (lf 12013838499) (lf 48933703852041) (lf 136904835899561) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (lf 15369314469) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 1302673) (lf 109961632350236) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 12544200348022960848916) (lf 17114816747)) (node (node (lf 84023517546408279781031942) (lf 125356808634426) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 31339772715033) (lf 121510330736797) (lf 3391763)) (node (node (lf 10671579287) (lf 125358687682646) (lf 10671579287) (lf 10671579287)) (lf 581699) (lf 125909316706469) (lf 3178833))) (node (node (node (lf 11074084997) (lf 12885426183) (lf 11074084997) (lf 11074084997)) (lf 88859811120685952352403462) (lf 5167947789) (lf 7449960495)) (node (node (lf 82209907429036952849055752) (lf 109962437656616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622121) (lf 103367511432038939215151126) (lf 1720444884563640382)) (node (node (lf 31338296188951) (lf 13422362691) (lf 31338296188951) (lf 31338296188951)) (lf 1581213) (lf 140202833862871) (lf 3178785)) (node (lf 53328528744465) (lf 117111747322053) (lf 131407277777123) (lf 3277151))) (node (node (node (lf 1630343) (lf 15301927012) (lf 1630343) (lf 1630343)) (lf 57728186064937) (lf 1695943) (lf 7315529777)) (node (node (lf 1220629) (lf 1409103) (lf 1220629) (lf 1220629)) (lf 3691405347) (lf 53332287332377) (lf 141304291852512)) (node (node (lf 720660063086346376) (lf 17046683715) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823216705567) (lf 12986944728738332016672) (lf 3473719)) (node (lf 8265006124671624773784) (lf 127008023060679) (lf 57731273269289) (lf 3359079))) (node (node (node (lf 110511187435657) (lf 10201194520) (lf 110511187435657) (lf 110511187435657)) (lf 1044931881915941000) (lf 5839167571) (lf 2056371)) (node (node (lf 117108525703317) (lf 116560447045686) (lf 117108525703317) (lf 117108525703317)) (lf 34638307581975) (lf 6510321755) (lf 3514795)) (node (node (lf 10478164982626875768844) (lf 15034081376) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 35738356228129) (lf 7181492323) (lf 3547567)) (node (lf 15235080355) (lf 99135754527527676485877768) (lf 1117020816129425576) (lf 3424627)))) (node (node (node (node (lf 1597587) (lf 10200743943) (lf 1597587) (lf 1597587)) (lf 125905692565637) (lf 1925325) (lf 893029)) (node (node (lf 1433735) (lf 117658213859356) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 117112149942421) (lf 16846119099)) (node (node (lf 118208171548823) (lf 12885450816) (lf 118208171548823) (lf 118208171548823)) (lf 1414164371814629418) (lf 53332690034775) (lf 3227927)) (node (node (lf 14966841503) (lf 125359358771296) (lf 14966841503) (lf 14966841503)) (lf 1630403) (lf 1062977070778040484) (lf 3473749))) (node (node (node (lf 11074183301) (lf 1597575) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 15906513101) (lf 69826438324327)) (node (node (lf 14026940553) (lf 117659019165736) (lf 14026940553) (lf 14026940553)) (lf 4362477609) (lf 122060220809414) (lf 141304358985919)) (node (node (lf 48929945329673) (lf 14227767363) (lf 48929945329673) (lf 48929945329673)) (lf 35738356244535) (lf 8265145767599913156766) (lf 3227943)) (node (lf 88521357631641) (lf 117111478853765) (lf 131407143526599) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 2031751) (lf 22541666230281) (lf 22541666230281)) (lf 89464347826477860678582280) (lf 5436448841) (lf 1657385143260282928)) (node (node (lf 46731190542357) (lf 15033794656) (lf 46731190542357) (lf 46731190542357)) (lf 1499315) (lf 6376104027) (lf 3187075)) (node (node (lf 87971199090824) (lf 116561655005256) (lf 87971199090824) (lf 87971199090824)) (lf 106115691372703) (lf 141302345490593) (lf 3326265)) (node (lf 2617548835) (lf 1646665) (lf 7047028777) (lf 3539303))) (node (node (node (lf 7379382255801213173892) (lf 123155503644696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1342130966160039970) (lf 5839151123) (lf 137454121795762)) (node (node (lf 10537312389) (lf 126456051843126) (lf 10537312389) (lf 10537312389)) (lf 93696104703966975552176150) (lf 53332555767837) (lf 3227913)) (node (node (lf 8117288054694580748428) (lf 15436734566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1441187619047669808) (lf 15772459235) (lf 3342663)) (node (lf 55528088969251) (lf 128106595147913) (lf 7449976939) (lf 3187075)))) (node (node (node (node (lf 872488965) (lf 11274616839) (lf 872488965) (lf 872488965)) (lf 56627600613411) (lf 1925315) (lf 130307900350637)) (node (node (lf 927837191354318982) (lf 16644276252) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 117112082825364) (lf 3113052)) (node (node (lf 118209782210711) (lf 13893107776) (lf 118209782210711) (lf 118209782210711)) (lf 12819325099) (lf 69825498701855) (lf 3473689)) (node (node (lf 35736342749209) (lf 126459138850916) (lf 35736342749209) (lf 35736342749209)) (lf 46734412161093) (lf 1892455) (lf 3408215))) (node (node (node (lf 1105927) (lf 1695879) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 15906611405) (lf 140203773452463)) (node (node (lf 1543675923) (lf 16644374568) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 999917328870719638) (lf 1153061709118554334)) (node (node (lf 84628054252200188107210772) (lf 15033172035) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738356211759) (lf 53332690051105) (lf 3457321)) (node (lf 88521223381137) (lf 7822338331541218279556) (lf 1071984270166769830) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 92369177608216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447402149) (lf 5436416017) (lf 974931)) (node (node (lf 86321931657363) (lf 17047060606) (lf 86321931657363) (lf 86321931657363)) (lf 12550856883) (lf 14967087323) (lf 3285391)) (node (node (lf 10404368998033204142098) (lf 126457259802696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200551866551) (lf 1013431976714698912) (lf 3277119)) (node (lf 3422904355) (lf 44535120453641) (lf 136904835915977) (lf 3375473))) (node (node (node (lf 1207006482650996740) (lf 139648178307096) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1053944579064430763) (lf 14698602707) (lf 7986798679)) (node (node (lf 1237015) (lf 12482797626) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 6241820749) (lf 3244301)) (node (node (lf 4228112411) (lf 17047347326) (lf 4228112411) (lf 4228112411)) (lf 1441187618644951072) (lf 15772442787) (lf 3457353)) (node (lf 11342749859) (lf 936859236700815496) (lf 16040960235) (lf 3416479))))) (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (lf 11611218085) (lf 647245) (lf 15772442795)) (node (node (lf 647215) (lf 105563585773596) (lf 647215) (lf 647215)) (lf 15906218125) (lf 12544200349672429731908) (lf 2097401)) (node (node (lf 47832447000599) (lf 116560715481146) (lf 47832447000599) (lf 47832447000599)) (lf 855784546461073558) (lf 121510733455517) (lf 3260687)) (node (node (lf 10805829783) (lf 16644735060) (lf 10805829783) (lf 10805829783)) (lf 17248559265) (lf 13134568226422340206628) (lf 3244363))) (node (node (node (lf 4630814725) (lf 12214919222) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 6241787981) (lf 1957999)) (node (node (lf 3288473609) (lf 105564391079976) (lf 3288473609) (lf 3288473609)) (lf 16040452263) (lf 52232641470487) (lf 69826975227967)) (node (node (lf 13745439023113) (lf 126456722931776) (lf 13745439023113) (lf 13745439023113)) (lf 1532061) (lf 105785658228184424664121374) (lf 3391773)) (node (node (lf 35736342732817) (lf 17047683198) (lf 35736342732817) (lf 35736342732817)) (lf 55531042086981) (lf 108203214755541699262988326) (lf 3490139))) (node (node (node (lf 1122439) (lf 15033171975) (lf 1122439) (lf 1122439)) (lf 26940786663461) (lf 778319) (lf 7449976881)) (node (node (lf 10403111059) (lf 1409091) (lf 10403111059) (lf 10403111059)) (lf 864788446912512144) (lf 53332287348761) (lf 141304358969569)) (node (node (lf 84122774184073) (lf 15436636262) (lf 84122774184073) (lf 84122774184073)) (lf 34638576148511) (lf 12986944728738600517712) (lf 3359031)) (node (lf 123705863905425) (lf 98530627489893313900199942) (lf 57731273498665) (lf 3457381))) (node (node (node (lf 110511187370117) (lf 10201096216) (lf 110511187370117) (lf 110511187370117)) (lf 1044931881915957412) (lf 1008921229322191048) (lf 1666396739890462770)) (node (node (lf 14295408787) (lf 109963377180726) (lf 14295408787) (lf 14295408787)) (lf 1351829) (lf 9224371956933029675162) (lf 3424517)) (node (node (lf 51129505521691) (lf 14362001487) (lf 51129505521691) (lf 51129505521691)) (lf 9371810785588751483038) (lf 6913040483) (lf 3473729)) (node (lf 15235063971) (lf 99135754527527676485877828) (lf 128108474212521) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 1695949) (lf 7315742821)) (node (node (lf 1433745) (lf 10469629980) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 12544200349672429617172) (lf 17114816731)) (node (node (lf 100615582834835) (lf 126456320278586) (lf 100615582834835) (lf 100615582834835)) (lf 35737953443865) (lf 1008927827197264028) (lf 3490067)) (node (node (lf 12819095707) (lf 126458199326806) (lf 12819095707) (lf 12819095707)) (lf 680003) (lf 130307766132933) (lf 3375445))) (node (node (node (lf 13221568645) (lf 12886007872) (lf 13221568645) (lf 13221568645)) (lf 100616656707747) (lf 7315628109) (lf 8523735143)) (node (node (lf 10805715085) (lf 11274936360) (lf 10805715085) (lf 10805715085)) (lf 3288719401) (lf 103367511405016791359471638) (lf 1720444884563509310)) (node (node (lf 18143619751945) (lf 13423370312) (lf 18143619751945) (lf 18143619751945)) (lf 1417373) (lf 123710025162911) (lf 3178789)) (node (lf 53330676293657) (lf 125907840344261) (lf 131407277777095) (lf 3318163))) (node (node (node (lf 1122313) (lf 15435874311) (lf 1122313) (lf 1122313)) (lf 89464347826477860678582308) (lf 1827023) (lf 7047094321)) (node (node (lf 46730922074131) (lf 1695916) (lf 46730922074131) (lf 46730922074131)) (lf 3691405331) (lf 48933972287513) (lf 141304291655872)) (node (node (lf 87971199107220) (lf 17047249022) (lf 87971199107220) (lf 87971199107220)) (lf 69823216672799) (lf 12986944727638820388896) (lf 3506487)) (node (lf 8265006124671624773776) (lf 7896134315035445444742) (lf 7047258185) (lf 3408231))) (node (node (node (lf 110512261177481) (lf 13892780056) (lf 110512261177481) (lf 110512261177481)) (lf 1400875) (lf 6107603027) (lf 1859795)) (node (node (lf 10268876933) (lf 117659958689846) (lf 10268876933) (lf 10268876933)) (lf 93694038668630720082395158) (lf 6241869909) (lf 3547567)) (node (node (lf 10805813403) (lf 15301640271) (lf 10805813403) (lf 10805813403)) (lf 35738356162593) (lf 6913024035) (lf 3178821)) (node (lf 15235113123) (lf 99135754527527676485861384) (lf 1049465172316979368) (lf 3539315)))) (node (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (lf 15369281669) (lf 1794255) (lf 7315693645)) (node (node (lf 1433759) (lf 123155772080156) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 121510330671253) (lf 1144052309766652090)) (node (node (lf 118209782161559) (lf 13087801408) (lf 118209782161559) (lf 118209782161559)) (lf 1414164371814629402) (lf 69825498701915) (lf 3375385)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 1728707) (lf 1044961022799544484) (lf 3490133))) (node (node (node (lf 13221666949) (lf 13422362631) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 14832738501) (lf 69826438291503)) (node (node (lf 11879587985) (lf 123156577386536) (lf 11879587985) (lf 11879587985)) (lf 3288670225) (lf 122060220809366) (lf 141304358887615)) (node (node (lf 48930482233353) (lf 14228676692) (lf 48930482233353) (lf 48930482233353)) (lf 35738356244527) (lf 9371954918371161129118) (lf 3375401)) (node (lf 123705863954589) (lf 125907571875973) (lf 1071984270166999238) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 17046683655) (lf 40133852274697) (lf 40133852274697)) (lf 89464347826477860678565896) (lf 6510223437) (lf 1657385142991847472)) (node (node (lf 46730922074117) (lf 15302230116) (lf 46730922074117) (lf 46730922074117)) (lf 1532083) (lf 6376087635) (lf 3195139)) (node (node (lf 32437673631771) (lf 117661166649416) (lf 32437673631771) (lf 32437673631771)) (lf 140200686117047) (lf 141302345474209) (lf 3359035)) (node (lf 2885984291) (lf 44535120453701) (lf 136904835916005) (lf 3211631))) (node (node (node (lf 7379454313395251101828) (lf 125354526933016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 96218878664867) (lf 14430150867) (lf 8523800679)) (node (node (lf 14295474325) (lf 16644489270) (lf 14295474325) (lf 14295474325)) (lf 93696104730989123407757334) (lf 6510321741) (lf 3293449)) (node (node (lf 4228128799) (lf 2031695) (lf 4228128799) (lf 4228128799)) (lf 1441187619047669792) (lf 15369789603) (lf 3375433)) (node (lf 55528088969221) (lf 128106595131529) (lf 7315742763) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 11275395112) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 1925339) (lf 130307497500845)) (node (node (lf 1187857) (lf 139648446742556) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 990909030104334484) (lf 25502253148)) (node (node (lf 6715326495144419672198) (lf 116561118134336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16845889723) (lf 69825364451415) (lf 3490073)) (node (node (lf 53328528793625) (lf 16644866148) (lf 53328528793625) (lf 53328528793625)) (lf 55530505183301) (lf 56631493189671) (lf 3424599))) (node (node (node (lf 73735) (lf 14227767303) (lf 73735) (lf 73735)) (lf 6715398561535624495238) (lf 14832738445) (lf 1076488969238724782)) (node (node (lf 1812127763) (lf 139649252048936) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 53332287348821) (lf 1153061709118554302)) (node (node (lf 84628054252196339615170568) (lf 15033983072) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35738356211743) (lf 53332690018337) (lf 3506473)) (node (lf 106113677893785) (lf 8412634141899923931268) (lf 1071983720075411622) (lf 3539297))) (node (node (node (lf 79791760605864921497911300) (lf 11543969816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318121824393) (lf 6510223377) (lf 974899)) (node (node (lf 10268876947) (lf 102266795671606) (lf 10268876947) (lf 10268876947)) (lf 12282388643) (lf 14832853203) (lf 3293443)) (node (node (lf 87421711769747) (lf 16644636744) (lf 87421711769747) (lf 87421711769747)) (lf 140200551866543) (lf 1153045214564941984) (lf 3350935)) (node (lf 6644129827) (lf 48933703852101) (lf 136904835915945) (lf 3408241))) (node (node (node (lf 1207006483456303108) (lf 92369446043676) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 1053944579064422562) (lf 14430134419) (lf 7986798647)) (node (node (lf 30238247673875) (lf 13087752250) (lf 30238247673875) (lf 30238247673875)) (lf 104465887019174) (lf 6241820701) (lf 3326221)) (node (node (lf 6375596059) (lf 117661971955796) (lf 6375596059) (lf 6375596059)) (lf 12953575601) (lf 8634112179769926238370) (lf 3490121)) (node (lf 125905424130211) (lf 8560226109437932765320) (lf 16846266603) (lf 3441021))))) (node (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 745551) (lf 16846250155)) (node (node (lf 9961593105864873607174) (lf 10469531676) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707655931444491223180) (lf 12544200349672429731860) (lf 2040040)) (node (node (lf 47832446984211) (lf 117660227125306) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558569) (lf 123709890928845) (lf 3326223)) (node (node (lf 12819112095) (lf 139652204838996) (lf 12819112095) (lf 12819112095)) (lf 1153027620231053472) (lf 13134550210374361710628) (lf 3260747))) (node (node (node (lf 78582687194285503361908741) (lf 12482723847) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88858040197222780681601030) (lf 5436448781) (lf 7449960551)) (node (node (lf 5436088337) (lf 11274838056) (lf 5436088337) (lf 5436088337)) (lf 16040583343) (lf 52232641372183) (lf 69826438225983)) (node (node (lf 31337759301653) (lf 16644571200) (lf 31337759301653) (lf 31337759301653)) (lf 12550774941) (lf 105785658223678075989245982) (lf 3490077)) (node (lf 53330676293661) (lf 55531042021381) (lf 108203214782563847118569510) (lf 3277149))) (node (node (node (lf 1237127) (lf 15033491552) (lf 1237127) (lf 1237127)) (lf 22542605918217) (lf 909391) (lf 7449944113)) (node (node (lf 14161207443) (lf 1597612) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 48934106505241) (lf 141304358969537)) (node (node (lf 88520954929289) (lf 2031683) (lf 88520954929289) (lf 88520954929289)) (lf 69823216705591) (lf 12986944728738600517664) (lf 3408183)) (node (lf 123708011454617) (lf 98531217785703672605851654) (lf 7047274569) (lf 3506533))) (node (node (node (lf 110512261111941) (lf 13087473688) (lf 110512261111941) (lf 110512261111941)) (lf 1044928033423917192) (lf 1008921229322190992) (lf 2056419)) (node (node (lf 86321931657349) (lf 12214460470) (lf 86321931657349) (lf 86321931657349)) (lf 11946721428) (lf 1810525) (lf 3449251)) (node (node (lf 51129237069845) (lf 14362992726) (lf 51129237069845) (lf 51129237069845)) (lf 1581121) (lf 7181475939) (lf 3506497)) (node (lf 11476983971) (lf 99135754491495030974873608) (lf 136904835670185) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (lf 11611185285) (lf 1679555) (lf 893035)) (node (node (lf 1695889) (lf 13892812828) (lf 1695889) (lf 1695889)) (lf 3154468903) (lf 121510330785989) (lf 17114816699)) (node (node (lf 118207768879251) (lf 16644522042) (lf 118207768879251) (lf 118207768879251)) (lf 1405154423445192728) (lf 995415378645057692) (lf 3195157)) (node (node (lf 12819095703) (lf 16644751446) (lf 12819095703) (lf 12819095703)) (lf 811075) (lf 128108474179749) (lf 3391829))) (node (node (node (lf 10000375941) (lf 1597447) (lf 10000375941) (lf 10000375941)) (lf 127004935774371) (lf 14027432133) (lf 7449927727)) (node (node (lf 10805715081) (lf 13892911144) (lf 10805715081) (lf 10805715081)) (lf 4362477615) (lf 103367511432038939215052822) (lf 1720444884026638398)) (node (node (lf 31338296188949) (lf 1695811) (lf 31338296188949) (lf 31338296188949)) (lf 105565599924380) (lf 140202833862815) (lf 3309861)) (node (lf 53330676293649) (lf 112713432342661) (lf 131407277777063) (lf 3342687))) (node (node (node (lf 22541666164741) (lf 15436144742) (lf 22541666164741) (lf 22541666164741)) (lf 89464347790445215167578120) (lf 1958095) (lf 1657385143260479568)) (node (node (lf 46731190509587) (lf 14228488276) (lf 46731190509587) (lf 46731190509587)) (lf 3959840803) (lf 53332287234073) (lf 141303889002688)) (node (node (lf 84122707067016) (lf 13422420040) (lf 84122707067016) (lf 84122707067016)) (lf 96114251522628260181950494) (lf 141302345490653) (lf 3522871)) (node (lf 8265006124671490523280) (lf 8486430125394151096454) (lf 7047258153) (lf 3424615))) (node (node (node (lf 110512261243017) (lf 116558433779736) (lf 110512261243017) (lf 110512261243017)) (lf 58827831894059) (lf 5704933395) (lf 1859763)) (node (node (lf 117108257235077) (lf 123157516910646) (lf 117108257235077) (lf 117108257235077)) (lf 93696104730989123407855654) (lf 6241869853) (lf 3383707)) (node (node (lf 14832345243) (lf 15302516836) (lf 14832345243) (lf 14832345243)) (lf 35737953509409) (lf 7181459491) (lf 3211591)) (node (lf 8338730055520019054755) (lf 128106595147973) (lf 1117020816129196200) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 10469212167) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412490009117514285188) (lf 1925327) (lf 893005)) (node (node (lf 1695903) (lf 125354795368476) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 120960574963908) (lf 25502253148)) (node (node (lf 100615985488019) (lf 109964048269376) (lf 100615985488019) (lf 100615985488019)) (lf 1414164371814563866) (lf 69825498701911) (lf 3408153)) (node (node (lf 18144022470681) (lf 16644833376) (lf 18144022470681) (lf 18144022470681)) (lf 1859779) (lf 1062975421309026468) (lf 3539285))) (node (node (node (lf 13221798021) (lf 13422878792) (lf 13221798021) (lf 13221798021)) (lf 100617059360931) (lf 15906480325) (lf 110621361574202983892762670)) (node (node (lf 14027071633) (lf 125355600674856) (lf 14027071633) (lf 14027071633)) (lf 4362477585) (lf 118211594469526) (lf 141304358756543)) (node (node (lf 84626873552489231146975240) (lf 14362001475) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35738356244511) (lf 9371950412022486253726) (lf 3408169)) (node (lf 106113677910169) (lf 125908377247941) (lf 1071984270166999206) (lf 3473761))) (node (node (node (lf 40134926016521) (lf 17046757502) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824421) (lf 6510223433) (lf 1657384043480219696)) (node (node (lf 46731190509573) (lf 15436447846) (lf 46731190509573) (lf 46731190509573)) (lf 1466531) (lf 6376087579) (lf 3227907)) (node (node (lf 32437539397651) (lf 123158724870216) (lf 32437539397651) (lf 32437539397651)) (lf 105015911309487) (lf 141302345375905) (lf 3391803)) (node (lf 2886000675) (lf 48933703852103) (lf 128108608659657) (lf 3285391))) (node (node (node (lf 1155085) (lf 126454038577176) (lf 1155085) (lf 1155085)) (lf 129204227498147) (lf 14698586323) (lf 8523800663)) (node (node (lf 14295408773) (lf 139650191573046) (lf 14295408773) (lf 14295408773)) (lf 93696104730988573316399126) (lf 53332555702301) (lf 3178765)) (node (node (lf 6375612447) (lf 2031823) (lf 6375612447) (lf 6375612447)) (lf 1441187619047604256) (lf 15772475619) (lf 3408201)) (node (lf 1315073083908046852) (lf 128107132035209) (lf 7449960547) (lf 3375485)))) (node (node (node (node (lf 2483101701) (lf 1409031) (lf 2483101701) (lf 2483101701)) (lf 56628003282983) (lf 1053962173398220994) (lf 130307833233612)) (node (node (lf 1140957193) (lf 11544100904) (lf 1140957193) (lf 1140957193)) (lf 11745452199) (lf 120960574849172) (lf 25502253148)) (node (node (lf 7895918115861830975622) (lf 117660629778496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9224227823600260169882) (lf 69825364451359) (lf 3522841)) (node (node (lf 53330676293663) (lf 139653278580836) (lf 53330676293663) (lf 53330676293663)) (lf 55531042054213) (lf 61029808136231) (lf 3473751))) (node (node (node (lf 188423) (lf 14228185172) (lf 188423) (lf 188423)) (lf 8486285992611741450374) (lf 1695823) (lf 1144045712696787118)) (node (node (lf 5570256915) (lf 12215222326) (lf 5570256915) (lf 5570256915)) (lf 97318390276241) (lf 48934106603593) (lf 1153061709118423230)) (node (node (lf 84628054252200188107210760) (lf 15301640259) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 69823350956087) (lf 53332555800657) (lf 3522857)) (node (lf 123705863938201) (lf 8412670172895966150788) (lf 1908841) (lf 3375461))) (node (node (node (lf 84122371432581) (lf 100065759117336) (lf 84122371432581) (lf 84122371432581)) (lf 128104447402121) (lf 101553310987325458780586000) (lf 811091)) (node (node (lf 117108257235091) (lf 105565330604086) (lf 117108257235091) (lf 117108257235091)) (lf 12282388627) (lf 16846135515) (lf 3326211)) (node (node (lf 981886983952621714) (lf 139651399532616) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200551833775) (lf 1153045214564843680) (lf 3375425)) (node (lf 11208532131) (lf 44535120437257) (lf 128108608430249) (lf 3441009))) (node (node (node (lf 918820095555379332) (lf 11544002588) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879686315) (lf 1744981) (lf 7986667575)) (node (node (lf 47830433718291) (lf 109963645616186) (lf 47830433718291) (lf 47830433718291)) (lf 104465887019158) (lf 6241755165) (lf 3162383)) (node (node (lf 4228112407) (lf 123159530176596) (lf 4228112407) (lf 4228112407)) (lf 17248559295) (lf 1876069) (lf 3539273)) (node (lf 11611185315) (lf 1044945627757707400) (lf 16040943843) (lf 3473789))))) (node (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (lf 11342749829) (lf 876623) (lf 9224444023324234498218)) (node (node (lf 1187975) (lf 13087506460) (lf 1187975) (lf 1187975)) (lf 3288719399) (lf 12544182333624451366932) (lf 17181909224)) (node (node (lf 84023517438318590189256710) (lf 123157785346106) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953558553) (lf 123709890928797) (lf 3490065)) (node (node (lf 14966595743) (lf 123159664394326) (lf 14966595743) (lf 14966595743)) (lf 565315) (lf 13134568226422339960868) (lf 3342667))) (node (node (node (lf 10000343173) (lf 12483354682) (lf 10000343173) (lf 10000343173)) (lf 88859811084653856798556166) (lf 6241755205) (lf 8523735147)) (node (node (lf 5436219409) (lf 13087604776) (lf 5436219409) (lf 5436219409)) (lf 1450033) (lf 103367511432038939215151174) (lf 1720444884563640414)) (node (node (lf 18143619768329) (lf 139650862661696) (lf 18143619768329) (lf 18143619768329)) (lf 1581229) (lf 123710025195735) (lf 3522845)) (node (lf 35736342700049) (lf 97926090784102505085681668) (lf 108203214782563297027211302) (lf 3211615))) (node (node (node (lf 1368199) (lf 15301640199) (lf 1368199) (lf 1368199)) (lf 31339370061861) (lf 1712335) (lf 7449747505)) (node (node (lf 7748434236364146507923) (lf 13423181896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 53332287332425) (lf 141303956119745)) (node (node (lf 720660063086346376) (lf 2031811) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823216705583) (lf 12986944728738600452128) (lf 3424567)) (node (lf 7084274890716363292816) (lf 98531217821735768159698950) (lf 7047274537) (lf 3539301))) (node (node (node (lf 92919001391241) (lf 109961363914776) (lf 92919001391241) (lf 92919001391241)) (lf 1044931881915957384) (lf 1728595) (lf 2056403)) (node (node (lf 10537345173) (lf 13893025846) (lf 10537345173) (lf 10537345173)) (lf 1499191) (lf 53332555817045) (lf 3482023)) (node (node (lf 10478164982626875818004) (lf 15033172047) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 35738356228145) (lf 6778806307) (lf 3522881)) (node (lf 12013854883) (lf 99135754527523827993837576) (lf 1117020816129425608) (lf 3391859)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 15369347237) (lf 1794253) (lf 7315742821)) (node (node (lf 1302663) (lf 116558702215196) (lf 1302663) (lf 1302663)) (lf 4228243499) (lf 121510330785941) (lf 16846250171)) (node (node (lf 100615985504407) (lf 139650460008506) (lf 100615985504407) (lf 100615985504407)) (lf 1531963) (lf 1826911) (lf 3211543)) (node (node (lf 14966579351) (lf 139652339056726) (lf 14966579351) (lf 14966579351)) (lf 1614019) (lf 1062977070778040516) (lf 3424597))) (node (node (node (lf 13221601413) (lf 1105987) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 14832771277) (lf 8523735087)) (node (node (lf 11879456905) (lf 116559507521576) (lf 11879456905) (lf 11879456905)) (lf 35737416572945) (lf 122609976533143) (lf 141304358985951)) (node (node (lf 31337759285257) (lf 1695939) (lf 31337759285257) (lf 31337759285257)) (lf 1564735) (lf 140202699612375) (lf 3211559)) (node (lf 87046200935750735069642768) (lf 125908377215173) (lf 128108608413863) (lf 3375457))) (node (node (node (lf 40133852209157) (lf 2031623) (lf 40133852209157) (lf 40133852209157)) (lf 89464347826474012186542088) (lf 1712209) (lf 1657385143260479536)) (node (node (lf 15944596496389) (lf 14362706006) (lf 15944596496389) (lf 15944596496389)) (lf 3959840787) (lf 1794139) (lf 3162371)) (node (node (lf 87971199107208) (lf 13893173320) (lf 87971199107208) (lf 87971199107208)) (lf 106115691372719) (lf 123710025212065) (lf 3211577)) (node (lf 1335331) (lf 8486466157489704943750) (lf 57731139051561) (lf 3457383))) (node (node (node (lf 6198790635083801870468) (lf 117657945423896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 58827831861283) (lf 6107619411) (lf 1728691)) (node (node (lf 14295441557) (lf 125356540198966) (lf 14295441557) (lf 14295441557)) (lf 93696104730989123407855638) (lf 6510321749) (lf 3178761)) (node (node (lf 14832378013) (lf 15435874383) (lf 14832378013) (lf 14832378013)) (lf 11806208975238511067168) (lf 15504023779) (lf 3227975)) (node (lf 1351717) (lf 110514274869385) (lf 1925227) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 10470088732) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 1794243) (lf 7315693645)) (node (node (lf 1695919) (lf 126454307012636) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 120960574963860) (lf 3113068)) (node (node (lf 118209782145171) (lf 12885549120) (lf 118209782145171) (lf 118209782145171)) (lf 1414162721943142426) (lf 53332690001951) (lf 3424537)) (node (node (lf 35736342749213) (lf 139653010145376) (lf 35736342749213) (lf 35736342749213)) (lf 1613893) (lf 1062977070777794724) (lf 3359063))) (node (node (node (lf 7231862348606289805445) (lf 1695751) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298467) (lf 13758931085) (lf 140203773485287)) (node (node (lf 7674638256168252833928) (lf 126455112319016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524526761) (lf 122060220711062) (lf 140204578693311)) (node (node (lf 84628054144109948558278664) (lf 14362894422) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 69823350956091) (lf 1843297) (lf 3424553)) (node (lf 123705863954585) (lf 125908377182341) (lf 1044962122311188646) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 85772107743256) (lf 40134926082057) (lf 40134926082057)) (lf 92919941079177) (lf 53331750363153) (lf 974947)) (node (node (lf 10182981046450943836164) (lf 2031788) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1466515) (lf 12765570287955625000986) (lf 3252619)) (node (node (lf 50031738724379) (lf 125357748158536) (lf 50031738724379) (lf 50031738724379)) (lf 105015911309471) (lf 1153045214564942032) (lf 3522875)) (node (lf 6644097059) (lf 57729796874311) (lf 128108608659625) (lf 3342703))) (node (node (node (lf 42333143932933) (lf 16644243480) (lf 42333143932933) (lf 42333143932933)) (lf 837765199746654370) (lf 14295916691) (lf 8523800631)) (node (node (lf 7822122132367603810436) (lf 105565599039546) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015642742935) (lf 6510321693) (lf 3195149)) (node (node (lf 2080595991) (lf 17046683727) (lf 2080595991) (lf 2080595991)) (lf 11806208975238511067168) (lf 15504007331) (lf 3424585)) (node (lf 95119098552483) (lf 1044949476249747652) (lf 7181459499) (lf 3391869)))) (node (node (node (node (lf 4630618117) (lf 1409159) (lf 4630618117) (lf 4630618117)) (lf 56628540153895) (lf 1679437) (lf 130307833233580)) (node (node (lf 5435957261) (lf 100066832859176) (lf 5435957261) (lf 5435957261)) (lf 12819226795) (lf 1761367) (lf 25502253148)) (node (node (lf 7896026205551422750854) (lf 123158187999296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1581243) (lf 69825364418591) (lf 3277083)) (node (node (lf 35736342732825) (lf 16644882534) (lf 35736342732825) (lf 35736342732825)) (lf 46734143692805) (lf 108203214782563847118798918) (lf 3490135))) (node (node (node (lf 319495) (lf 14362001415) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 663631) (lf 7449976937)) (node (node (lf 82814444134824463330082835) (lf 12483657786) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751733905) (lf 48934106603545) (lf 1153061708313116862)) (node (node (lf 84628054252200188107194376) (lf 15302418532) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 69823350956079) (lf 53332555735073) (lf 3195179)) (node (lf 123705863938193) (lf 1630279) (lf 7047274597) (lf 3391845))) (node (node (node (lf 92918464454789) (lf 102264782405656) (lf 92918464454789) (lf 92918464454789)) (lf 128104447385737) (lf 123709085556937) (lf 811059)) (node (node (lf 10537312403) (lf 12214362166) (lf 10537312403) (lf 10537312403)) (lf 1466533) (lf 14967070931) (lf 3350935)) (node (node (lf 1286173) (lf 14227767375) (lf 1286173) (lf 1286173)) (lf 140200551833759) (lf 1153045214430625952) (lf 3408193)) (node (lf 11476967587) (lf 48933166948361) (lf 136904835899593) (lf 3457393))) (node (node (node (lf 647185) (lf 100066027552796) (lf 647185) (lf 647185)) (lf 15906218155) (lf 46734814781461) (lf 17181909224)) (node (node (lf 30238650343447) (lf 12482895930) (lf 30238650343447) (lf 30238650343447)) (lf 100617260679318) (lf 105180088500219139439820828) (lf 3211535)) (node (node (lf 6375596055) (lf 125358553464916) (lf 6375596055) (lf 6375596055)) (lf 141300197744817) (lf 59930162274341) (lf 3162443)) (node (lf 125905692565667) (lf 1044949476249747592) (lf 16846282987) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p2374563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14ca597c66f05c92cb64d0867b11e92cae4c7867d11e91fde2ed86808dc3115437087f6965327043fa443b93821cca03ec43b00f91e1e27b869888131e1c2044b2793f223d2376c6ed16012c961b28b238d961a0a56dc13d154a0de2554c5630b862aa456d85829643115c1f44a4385fe0bf41508a42963f0be412b82e4963b2c4458dca8d0d312c66172866f09312c5e01583f300e12c5632f839f8d3a1f0c2c142218b8a0e7c58985a30b3e088431289b4962715a42b589b4962313bc2424b0f81fe03ec4dc4ad9873a2b62586c69d16172a342424b09864e236257fc5e115fd2c1e34b8b05940e1952581c22b14312c06081867d05dd2bfe308899c95fb0f042d14afb8f86160252ec6950f8729743e14af9899a2b8257bc6c70d051c6e522871a8e3b184434b47178fde1c5a375c6eb0e391bfe37f808495eb0f04579c5630b3d2bc63b0874715651ce62ec867e8dcf1b9c39c4aef810a1e243f886fc95db07f446c4aeb8ece0dd2574c23305f52b9e10188d895cb26ec12947378fde1cda4ddc9bb0e6d2b8e22a81ab07d60ddc4dd877695c311542a54adf822e0bfa3c1c78308112b760cf837295b71efc39a4ad98ac6160256bc11309692b562f2868495a70e742e5858695a313240d5813882bb030c0ae4acf89e22b362638acc94730e7451c4acd873a122a565c11305f92b262ef867e958f132c02b813e958b19942f185909587175c2c847a5828a09823c2c22b05f51b661da859483131e9420486d90f0905760c4815c95831ee438d4abf8766164a55ec32f02720dbe1b78aa593761c5a4eccaa50416276255dc2d105fd276613285910b2610d401583b8836f06dc4ec4ab98ba211541f44ab782260bfa55ac56f079217542db49a98bb226a2559c67b043e0bb2558c5d704c52abe1988697155b27141b8437d86fa0c641964aab94e21a62554c5c3043e092a4f1c65b13c51e5e0d58a110d2d1d6640287968da3070415f83848527029412582530526021437e86d10e521e240d7805708b90d36042834d0e061f543ac4aa78416099206ec47301ba043424b854d09652a9610583b70b25149e293847909612a8e087809895430cf41b849df93be1d4a54fc47509292a764de87f4953708cc2db4a9981da12623bfc6d10efe102254bc7f30da52a5615a845b0ca92a4e1e785dd079526a61e48a630cd616da0e6c677067a18ac2e389a88393072404481cc8beb17c42fa8580952311a42544a8f86621a644e28374951b1fec3c7c7ef0f1d297e0c18a5e951719dc1a282ee95130ebc2c74a8788d613ac2444a858c561932541c5730b211e063c084088e4b0b1c19883128dd31ba43924a818a521af253fc345124d29f60fb826094f711cc24b4a798a2a1aaa53bc35905f929d62f28686949703a40a446e18dc2292a539c32f06e929c64ff87f4943f13bc2a547c9943e1f22537c22f013129b6074814c94d707ec1324a698ade163a391c7f90e45299e1af82fc875729041fe83ff07561192532c33106dd0c76346831c94c70f2425a4a6188ee1262529ca531475297e2aa81ca94bb1f843fe4a5b8576080c1344a59875e164a52bc22b14ab0b6c17f4a5387fe0ff41d4846494a307140a74a4f802a29361c7839107f9292e3d8854a94931f0c3f08790948f08bc1a78300948b1ee43ff4a43830a0262520c44708920ffa393c6eb0e4d28fe15c80988f7f1fe43df4a3d88ea125a51dc3ff07fa10b41de46e58dca1eca51cc469090d28de29484b2946b177c342473f8fe61cfa519c20311a524ce499801494630ebc2c7866b092928be41e8961013128b623b80c6935b24ac41a89ac8f831fbc3e04a2b91f6209c00a4a2981de0532513c97d130a1b0c4c14a258bc6082413249e393c60dc2511c80306e9288635389ff0f5d287e40287d88e871d0c4028712943b18b43128a1b810a102437f87f30f01286617d82ff031a0472376c6ed0e85285e3b38378942b141c24b4a138ba61a02508c9c506f1283e3b287b78f721eda2c6c58d093128362a28a0b8fee1fe43d84a0988e612d2503c9c30fb5281632786a7140727fc3ec4a0181ea12624f1c6a91007278c40147cd8fde1f323a6c6eb0e9927fe402880293fb0c2c1bb46ed8dda1d741b949fb8f9a1fbc40449f985a20bf24fbc56f0bae16d24fac1890186046a4f9c6ed0f2e12a24f8c19f06f127be40487478fde1d1a4f6c2d104660bec2db85b90aea0a9431e49eb895227a640489e78fde1e6a4f2c4750ce1278e402875c93c311cc25847e58cc61a643f289df900a1fd24eec0dd08ee125a4edc4fb0d3127660e1809893af1f9433146ef810a016c37e87f10ddd1c163b886df810a1b7c38249d589ee15124e9c397090d27461078590939f1ba43c949cd835627224e5c9c506e527261b989c78d3227163af89c38ff21fda4e0c8050f9126fe3ae89bd900a1d0a4ddc7ef0ec126e600080850da61fcc37f46f981361b5e0b4816700f2055437c86d580021b5c36a49b78fc21f0a3b3c6eb0ecd1e363fc878c86c302240458360936b000420486d50fda1e0a4d9c41b0a1906fe344868b083906ce0df81b3013126c646389af865622224d6c1f9040e00524d5c8fd1212240c1ce84828833106400a49a9843e0c142d0865f05d9269e33e8103098612aa111c2230c5a168227ac45309ea152a4d2c3af0929) (q (ReplayFast.packedGroup 6 0x1b6a5e1c7bf0ee92f0639e86eb17752efe0d58378977b0cdc53c4bbb85a2094c12881ef042e0b9417f80c901f204ea5dcc5f90c752ede17d82ff031a2ed6060811c976706ac0cf88929763239c009800900221faa5d7c4a90eb21c4a5d6c2fd05fe0a840ee823c890312041bc4bab823214cc2584ba9899203442788484974f083c4604ba585fa0bfc5d1c2a104792e862b785d30b212e7e2e98684973b0c2c1bc44818eca1edc3b087770e2e0c2c2404b9b8b6616dc151863c97330f242b78ab50b660a8c31e823b0bf207742c84b978d4e27a42534b958c12188c3274b93866e200e1b8880317152e463db854a971f15bc383870b0caa194c30486230b1e16cc1cb83bf07c529e633a8a78971b17643424b8b8ce618ac3544b878cf6087c2e18b8697131ddc3ee4b878ac6168a0f1c1e30ce12e163bb8808949b002452649438012250a5c1c5130a32286a5c0c0570ba2094a127c04d049d2a5e0048a9696ff11b42424b7d8026004400487e896f703c406f87ec95c7015c15885d115c52db62298a1a96a3173c5b6474180021d0413844818356120254bc01100261e8a240c4c900ae174422a8ac707d612042a54a9393fe1aa2526c013002228aa4a5c01300221f7a4a3c057099a2ae24a1c01300221fb249fc4410e0a0f1a49dc305060e216249bc5d30ade24ce2c98591086a0ee2497c057118d24ae33b82ec922718dc2d948e189ee06940b348c58cce125a453c93912ce210c4dc4887855a183450d48658dbe1eb241ec6370aea181a418c5710ce10c7616c8359063920b602f80b6903f184445a48178cce1262110c67b04410a4e0b9829287570eac52647f98cfa2a5a00ac84500291fbe40987ee8fdb21443f647eb90461faa3f4c82b0fd11fce41e89328fcf21043f347e1909a1f823efc8170fbd1f3e42487ce8f7321543dc47ab90361eaa3d1c81f0f451e7e41a879e8fe31124549441d907210723adc0390eb50e460248390879f11241e743cb88920f2a1e6c44907991e0641c8780878f11041e343c588820f121e1c44107850f1e1c483c6878b0e241e243c387120f0a20ec8310839004e009841c8013002420e40118022107200ac93b00291fbe43280148fdb251c00a47eb91c200523f4c91300291f9e49b80148fc3250c00a47df910e00523e7c93f00291ee64a580148f57229c00a47a3918a00523cfc92b00291e0649780148eb720b400a4417882e00521c8c39100290e4e1c98014881b103400a438f871e00521cac39500291b763ad86dc8ea31d6c3a847218eb61c8237dc75b0df500063d580008de71eac37947318fda1cc2388c7ed0e211dbe3f6876e8ed31fcc3c046d38fe61b4a386c7f30e191bde3f986f6810b1fc4042473d8ed21cf2380c7ef0e0100963f780248eef1fbc3bb46fd8ff21bf2371c7f90dc51d563fc875489af1ee426b40bf8f7202fa054c7b901511dee3dc879e8ef31ee43bd470b8fc21f7a384c7e10f9d1c1e3f087788cc71fac33147018fd2198a37ec7e70cc5135e3d184d6817f1c2c05f46e38e1202fa054c7070151021637e80848db71c0404240258dc60092000c6db00011b7636e800084430e641104293887e0a4a529c4c116a129365268a52966719e45994b0f807a2c3a4ecc00913b12c4e1c68b129477293451d46ef80761bba54bc4bf152d088e33d822295270e445494a5f816a297a545c2c7151528960368a24845300fc1144225807e0892113c03f044d18d622286348a4b110c292452188861482291c4430a450e9e1c383a680b700ec02d4059807601621e3c041078d0f1602083c4878701041e1445d887e1172084c03d0211041e01e8106962f010c58b43b9871e0ee2039c04300e501be021806e80e3010c0384465888e1192231c44708c50476022811c823f011408f411b808a046a11ec047047918ee226863a8477011c11d423f808e08fa299c44b0a650eee1c783ba8c7b113431e457b872a15ea29ac44b0a6914c62258530879f0e441e743cb87220f2a1e6c391079927d602289f496df112c2238b6e96f318ac5bbc5630b412dd6294855a952f11a408184a88e071c0c042470f80022a5c3874b73842e040c17846d38da600025b8c05f04c12dbe2ac896896db0e741f34b6b8c9a195431382b31435201628786c08eaf1da43ab4753900a1d4a5b4c57303d92d9e08b82fc93af20144eb4b65872e120a13ac27503d92d8e3538b618a1e12c25afc11905f92d7629486c096b72c2c34c4b59822612da5abc8fb01320b6417cc045008e0be247dc90111f52d5628f851b14352d4e1ce85808e531ca40424b518a860f4c25347298dfa1fc43944b4f850a10e430e47d5822214ac25b450d8816104c28647038faa1c0a5a6c907121e145448243bd871e0ef25a5c0f905e111fe32e847f0b092d2608684b2968f11a42424b45889a11242dc4a6f85fa0bec0878a6e968708bc17d44db89b61364258435186a20d3c04c4a3f857e28fa2ffc6bf0d7a113433485ff05f608cc31d4b4186ba0d7c04c4a458226053a4d9c41113651e4e3c98a450d3d2cfe23484aa967b15bc2d94aa780ca2a9a47dc827013106fe34688fb037d2cee07c850f09652ce60358266966f11bc28884a68d9f1fc436780008de31fb43784b358aee19c2599c5c507821e6e1f184a70eb21dca372c6e50f352cc625a84b708f2) (ReplayFast.packedGroup 6 0x6ee48088270d062bdc362890713d6243c1e683f10bca053c45081bb18ce13dc4404cdb83fe0844515430385b608dc1814cd988aa152266bc4b50962063c060811a99ab191c3544a0f941e15224f5c4b7096a2cc4337819116bd163e17d82ff065e03e44f586ac87732e841dc858e99a711a42534cd18f6a0f8a667ca170f753336239849499970a9c1304cc98cba167a663c5750ce13316076849900560532661c90b0b7a209c1df83cd0b3e177c2b18908998312dc4f081131206132442f4a9987622a625b6c45b16d932fe2618b010cc212a21dcc035077109162e08563048932f622a85d10ca532ee3c684848b3b177c2e988fd1216115426680570ca609442ce8ab893fb06ac4fe4cb98c562a143e4c7c90b3d32de3158a20848b1e643ce87bf0e0e1c242c283e7048a168a65ac59f0f9b1f344048c3699671e343cc4cb18b82158c23484bd19620e7427285811492120a658c4bd078219e42348563073a16043de87c50eb21de425383e30a1e113c2ab4caf85620cf45788aa0995b038c07a8a2a995703e409a4b0385aa2c0a5b1c47316c532a60d0813886ef2acc4df8376994f2e8c4fc4ca58bc21a02651c20703f228aa650cc51193f080c45f4ae3899a2b8a3dac7070f692e0618582b1170126ee4dd8250992b0b9458c82d705aa325264ec9c10b45326e2b785b695cb2b941bc4c998cde125a64bc05707d532561db838e95d70cec0cec19d06e5120648188a1120e242415884ef0902184442f869f029e20040c98aea99270dd432a870b0ec52c2e06884fb1616276a648c9c50d2d323e4418c8d86562302645c6c30d05315e32c846908da168c369876d07851fe65808c570ff132261cb83f8990f0b4417d4c8582ce05a40bc807919071bdc37f47058b42167c10e8705078532060e885a08e931c243a44c7f892e00cc1dd4c7d809a033c09f4aa386a20bec17e8239154531ee0898a0898f30b6c16e838e9373040407e89b898ef0b2416586d298e70ebc639859298eb14a44f04c738cd61262638ca110d3d31be63488f698db0ca44404c6b8d4e280c3264c69864e22fa633c5bd0bbe1764484890b0c22158c34a87f50ff61ff44e087c1187b1c2c61e858298cb1a5c503864e98c70cac4404c238fc6203c32986a7089e308a240c1ab09de0ac4185848106f223f43af85df13862424308869e98c326dc62fc7fd0d2d30de33a85150d4d2f8634b8a070c992b363088c3688ff131c27786990ff61f043c787f5073a173c566872118b2120c30b860f0cc21964236847f08122f840f986dc9867034427d8c3313b531762db85b3054608ea390c39d0b9e17ce2c0865d090502ee18980bb06220c4c2f981590e42102262dc30b01a2067c5634c5988d613ac618869898af1dec3a54a219442150a3f5c87f01e21faa531c11708f6298a62ac6c31591314e26484ef18661a52628c2d105c927c615889f0989f0c2418588dc989b276c5058c4498970b5c16a87ec968f12fc5a34c498992116c0d48a1e988f054c0ca8166988b132c22a81a1143d287632a864f08b6114c50e4c39861613bc61c4c438d8a1a02620c4ef08aa1a541f58c3f8eee1fea61bc30b186d30f631586730c9e090c2d04c038996015c308839d0d2e1fec3fe87770f1e1f0438583e707d62fa42c38c2f0b022fec020838908a207cc32e8483090e13ac6014c3b89de27324f7c2c7068a2acc4f78b8a987306ac1588a110d3130de1588796986b270c34c4c338ff61e3c2454c318ff61e3c2414c27983e309a37ec0f101be1fca166c2cd0ace1bf2617c5650b010d0e16380ff068530b610b82fa910b20544428a1a98570b3418b4c2985d20942613cc25143606641a08372984b0aa419f83709847143c2ac4c21846e16ea60fc2af034e0de260ec89309ff0cac4684189831213fa60dc329064e21f20bbc1770625306644980df01e2005227cc4f90c2a1a5260bc43f0886150a3c4c2d70fd511763c4845c97f710fc222864c97d3159c5fd45d58ade17542c84bc7978e2fa450d4c1592d624f44238a1a982711e43384c118c4a167a607c5290d7d30360d386da981715cc1ca4c098ae61652129c04d03e6094a603c25303a20942602c24b0b690d0e1a182ee97bf182c5ef86130ed1300e06589b495df2bbc22e4c0183560dca5ffc2170b412ff615888c097f707c42c14bf981be03c45154bf780a2069c09f422983a208a2125c21703de092a5fac1a506e52fce125801d04a12fc606f80f10fdd18a636986d50dfe18a43c14bef91a2083c4c84bed887e11143294423884610842454beb87260e54338470f887e110c2a444278ed2121421384868a431c3c2904be987160e1c2434b998baa2e625f3c199066a0dca5f2c2a906660dc2387c46b09a21212084c70f02112f8e0b981750d55146622284430d4d0d2628c834897c307c42b3847f13ad0d1e1a3862f0d512f7e305858707461da25ecc8ad17b12f7631185b497b7202c384859e97b3002400980110f552f5e19b8b8a89030ac418581ab09012f5607b82e497a70cbc4fc4bd18e6208a25e7c62b0ce61a9a305c60b0aca160a273c46b09ce12121a4c3490d5528162e3862b14092f3633a898c85870e8c50d4093812602241614bcb9406193a5e4c33715b92df648c8b7c929700244a54bc7807a00ec09d4bab975612d25e2c33f0682))) (q (q (ReplayFast.packedGroup 6 0x242c02b830b056218ac339813b0dd6308a39dc5bd0e7622842ed85e1121624243088a558d2e1f0c56c473b8b7a015c1858c030562094448487350e761cf42e989c31582242c34c813d0c5619cc272819318450c0e1b28a54837706ec36386c311ee1a146708c2103761b1c47b868519c223f42de86c3121e037441288f911fe19d4181890b078218ac4f489090bc222841588c650c1a2bd430a8b2916aa2e5c353865d17b52ca602a845909022e243294af58c560cfc10e89fb971627ec2d249e98c222bd42bfcb290d2d0c0e0dd86c3121e19d436388f70d0a338447e85bd01ba209447c88ff0ba6176c48488a10c220ac434b8c65160e1fd43fd862f0c4e1164228875913fe1f045aa86ab065e0d0450d846f094e12a41e980f918b2161c181857f120512062e283c107d106ee483868513d206ec47b83810226209c3658c2d16d60f342ef83f10bca2f4c2404b6b82262b5c25b866f0d6a0bf21c0c5bd0bb2174c2ed88fd1212228422a861105622c1a0ddc1131202209c36289eb037616bc17f830105ba0b6c1c08351145601740a749e98d0a16f406e89e9121617642e985db11fa2424450861102e7241c22a8905104a23e447f869717c22c1c3fa87fd0ffe0a2c15889ff0e161edc47b86c5121e2d3453c8cd90a8605cc27984e916d527a64f4890496f322fc27b8c628dcb1b9425349e98cf21a142de890701ba336c47e845513d20f0447b8c7b19ca240c61286990ff61ffc3bb87b707c6152c1cb81a516f21262672c4ef08d22e1263dc90719b623f41e084550cf216f406e8467170a13bc63d8902970b1a643fa87fb0ffe1d643bb87b709560fa42a580f900962e1266dc5bd18de177c2f2890919b6228263dc4e5120e13dc44080e9093a0e5c233866f0cf216f406e8901104e11544f483c107c61b2c3b98759095603e453682fd029602b45a04c2589ca13dc24b8b7981d22202579c5bf0ce618ac57940e18b7e2de206ecc25120e1b0c637836501c2217c3428ce111fa037448184bd184324140898a5594aa12d425b866f0a560bf417f82a106c5295641383cd0b5e2aea06ecc6f184a241c3428ce101c2217c4138c21120a0374089847318f633141e68a2b0b5e2952610cc6f184a241c3428ce111fa1b0c48780e110be209c24f83cb1842184448488bf19c703bc1078c94984316f461089090bc2174c450890b0562338a610c6970ff61f043fa89c10b7a2bd448585db11420ac46328b070c460f6c2c385810afe15846104af58cea18ac57a4ce1971a177c2f2890b121222843088ce4984b31bc1b280e110be14dc36586850b7a30944818c2d120a130447e85df0bca176448488a11216336e3088ce10fb6319e4e18696985b044c23984b3198a1ad417e82dd05b628aa612c5bd09de131c47e85df0bca176448488a11216184415885630d3e1fec3fe87c10e16160454a864f074618b466f4b638c222422070c82701c2184448488bf0d0a16f42f085d30bbe228448583cd11fa132c02b84c5099a240c48289071412278423986c70d86045c2a8854d11ee243c66d8497092a0ac418586730c5633bc0198371184631e4197873d1859038634280e10d3e20043b38b63120e133447e85e5114231a447b8b9d83560ac45ce4b638b7a038434f87fd0e16200439e87670fea27fc173882511fe1b1c36188f7121e2d8c4508c6705620c2c47e864f06e2307c61280570c562f141288c0717a1038667888f701c233d4361830b121e228434b86850fea27fc5b14cf18d8a1b1c6784cf586ca0384361890f05a21a1434b85bd0fea20044ff87670e7a2d8c45082b106f20dc4099832f185b30b41284b63904e17942ed88fd079a242c26584c50ce618ac4818b631209330628789e081c313944808827120e1b2c26184c9099a13dc482890311fa22042398497092a1a1401980e107da0ea463c8a2b198206fc33881e90d6a0bea679c49709ca1a62678cc690d950e7e62881ef073d0d3628a851706992e160c9814e93d314dc3628b85121e19cc31580f9022624145a683c1098230dc4f484ac8b3b1d8c38587610eee1cdc2f088a1056216f4185859c99df1d8c385875f13861d744ff88f70562209447c88ff0d2e1a64304842b0c1a18444848ba11216171c339862b1716194c353833f0682134450d8459146a23f2379c7370ec21cd44e186f30f0e241a379c6830d8e27c447b457f83de32b4628405b83de0e5c58c80c901c603bc07a80f310be28ac44081cf0afe067c47c88ff07be243c34186c3120e13dc02d43df8d2e0cf44e5405b804631c434f82b1056a0ab440081f5161e1bac3968139026a1bcc1ef805a8aff07bc1cb86090afe3024484472b98e21a7c15882b5055a20040fa87670e562bac0424ced860e217c675c0ef163133a61df804b0b7a113c1ec88fd0bbe24241fc8ce7872e1602672c2b10b7a1a0c361890f19c718ac6324ce18562193c31686550ac62a542298c6119bf209447f85810b0622fc0f7802318a203241958881034a13dc34f88010ece1c9c642837499bb243c61ec6c50d052e162cc85bd0376241433c8b850bca177c45089090d06158c30886c70d8a243c5a6862b0d4e201c40587bf0e1230f25c2c901104e2e140e082d114852e162cc81bb120a23f42de83c10d06053c36386c50096241c48784c108aa18ac1f48b85186d) (ReplayFast.packedGroup 6 0x242c308821f0c56158c2bf85a0960b04141a6cad511f9041642f810511422c141a689070d0a16f42ed8b631216322c4878b850d061b1c34b8c6511ee1fd41b38ab993fe2e2a4fdca7117150d3655c8af512121a142e0856301ba236c5b18455069a241463184c10782243c59b8397073a240c61e88f719da03bc5308ca2869b11542e083d1104e16641e6834d120627844fd850f0d3e0e0454287ff121e1edc61e854706da23da582c105160a228259bc58117860f8a4d5cb3713561a621a6c5cb0c220e7427784c7069a1a7c32e8afa960b31bc582868517832d8c34b4b058ff61f04582868501ba236c2de85db0bc2242c484856315b216042c1805b12052d8e2f08b62970b176c315890a960b18444848af58bc21a1255cc90b142f176c34241738ebe270c3ae89ff0d561aa434b869909a217c42158408820b217c0828173120e241434289fb142e24242de84550c220e041588c6e942f285c6374a858d2a281c5424a1782e6241c08289050d0a115406e88db0ba6242c4fd85bd104a23e447f8a170d312a6e1b8837915d60ce40d68a1a942f0ac4182821f0cf61fd440087fd137a1d9c39e870b06f22bac1288bf316f2064c0d6804b0dfe053c63b8b4a93f713bc4818473184905ce06e88db0d061b1c36188f7121e1c1c4858b9f13f62422082c10512162e7c484817313f61a0a0b9c907020a242c24f8b9f1212184434184c10b9e05ca4fdc6c70d8623dc48780dd11b626ee182861105621e2e34b89c51541041606e88db043e17241e081050f16243c6458907098219f422a8699170a1fd432e8c9c820b037446d810511ee0f042e4821f0cfa26ec48184ef120e322c487833d13c718ac4fd49bb89ca037446d810511ee0c141e085c90f16243c34186c3120e115415884c1184a13dc233888101d212741cb8b3307c614e450b877c8f17041447b80dd11b61c1e19e8305195e18ac15889e2820b0f0406e88db0cfa127c082890315ee241c2608c3d121e2d343838c2508ce18ac5cb470795ee30f448384c101ba236c33e849f121e2d3422a8cb6820b041457b8906820b12f423483c10b92037446d867d093e14dc277810509060e64383879d094e30f45a64707920e0f042e480dd11b6087c33e882511f223fc38387090b4616942b4878a9357270c3cc478b8782115455c862d00aa0884372c6e50a85088628b85111435041623489070782037446d867d104a23e447f878b0f221d644e0870709562cdc082845504420f8a379c1ef18a1037606e8682837f1954327844f0c46157c35d8505037d0e06582869e869b0f44308857d08fa13bc3c989aa860727fc4e0890b0ce618ac3538cc316c106ee2f285db11fa32c448540dd869a241c36388f701ba338447e40dd869a241c361890f0606127c41383d1079603744508cf1037617142e5890b121215bc54d41bb86060d3448386c3121e03744508cf1093e209c1e883cb0de6240c33a890113da31044858217045618ac1e089e90b4a24243e582091386314434c8bf909f6220206ec6f312060d3448386c711ee1b0c4878c450376217c06e882511f223fc15885d100ae2bd419782d117820bec400821713760e02379ccef11fa337c1a6890708fa1b0c48786c711ee311418181bb10be037447c88ff0d0a16f467888a10562015c57a832f05a22f0417d8801042e336c34c869704a21854379818899e316f42ed85e1121627a44844cef869a241c36388f719c333843424ce58d321a5c27286090c2228c44844cdf869a241c361890f0d8e23dc62283030376217c06e86850b7a338447e8cdf1216174c48486110d2e200467285db1141339615880571781337e237851b0cea18ac1e08b96869b0d346374b798b8e18b4329434d96f21a640dd885f0356311440087ff0ece1edc1bc82b50699336e30686969977221c34b434d988a0c0c0dd885f01ba0b9c41288ff03560dcc1bc8545055a0d3265cc62f0c4e286a58ec46909de2c72506ca0d0d3132b64ff86aa99430dcc552813c993f282c34c4c87804e00c41324c7b805600d41324c4185a2310417f4c638c2219d42de85db0bca242c47e856308aa0f0465c4c5988aa17145424c4598de0c0c0dd885f061622841688c59188a0bfa62cc1bb10be0c2c4508303188231161158c4518a203246568bf912062204629c4fb16362d1a622c1bb10be0c2c64f88a0988306ec181849f05a2209c50c80c1194130b62ed85b8984f0a941b14c2381923142097c611073a172c629812f1881308665d87b0980718442e58b06860724141818c6e8b3b311460d43818d2e1a6427c860d09d6309a181c6850376217c06e85bd0606243c361890703560e044858bdb11420c2c15883790ebe1d8c2ce87bf0e16242430885630c9e31c454a862d09e6337a5edc90b0b7a209c2f285e111fa0f3448486110ac62f4c48189e108e6143c66c87b10f7e270c2c0869f072e139424a4bd38c22115456c8a1f0f6e1f12181c3650d421b2c67088fd06060cbc57a88a10bb61784485890916532e2c39dc6110e752bd61b281bb10be0c2c15883710ec233bc39b81ef17010c0e1b286a10d9633844138303079a16bc64343038606321a39dca710d2d0c0e0dd885f0d420d943658ce10606045c07c88fd0b7a037410b873b1206278423985510a9a125424b80c9006628ac11582371142)) (q (ReplayFast.packedGroup 6 0x2d8c2f2890b121223f42b1865507ba16020cdc05b177e05ce6458906827704ec3d08902827704ec482853d191606a4487413b8a7a06cc4508c6911ee066c02d80dd11b604ec25f84c5120623f42f282e9121e0cf455483708277037446d805b020614f40d988a118d223dc0cd8adb0326067c44081bf027603240b989030a0e285424e8467072e0c0c48786c30cfe156c2af85db0bca143c227890b166623f20b9c0dd11b619f429e8c6911ee066c02d882511f223fc06580d30376243c19e837102e61d7436e89bd05922c020dfc53d18d223dc0cd80dd11b61c6438b870b0ec20dc4197833d121e06fc0dd8902837f1b0c0d988a1120219fc2de8b63037d14f663488f70336016c06e88db120e06ac1bc87610e2e14f44828103098604f229ecc6911ee241c02d81ab036622840cd86850b7a176c5b18c71160e14f45ed48c58f521492443c5bf0209066e0cd87a18366228456a88fd0d0a2bd42de85db16c6242452a890a8a73270c254c4ef0d3106ee0d988a10d861a042f08b63037624220cdc9030336241c645890f120606a448283038d0a06cc45085e519e223f20d4c1b3114211cc34285db16c60c0c3fa86968337209c06e805b024206cc4508537110e23dc3e88ad500b6241426180dd11b6040c33e81b3114223f40cd86c518861fdc5b1890b08aa0f0424087730efa1dd43ac86eb138612b409e85390d3d066e153853700b6241426188fd104e0f2c06e88db020619f40cd81b31142048441288f911fe243c5a688c5051206a448585db17121e84254866105e2085c13182670b6e30b401485750c7a2f2e04580708f431e644f389c310121a5c3218c368353130c1e084ad0f421e644f386eb1386202409e8699186e06a427484f30c62286a5d7c1b311422bd4341868512121b14631890e8fa31a0c56a86850d8a176c1e687d0910f14dc0d988a100b606ac56a88fd14ea016c26681ab0336037446d882511f223fc081813d0e2a1c5c4e187b3056a336434b851106950d3615a834b8c2a221a0cdc05b069a241c0cd834b14eb241448381b31142016c56a868511fa176c2668bda869b29d434186c70d8623dc48781b31142037446d8af5121218441ef434b8366228402d834b098a0d321a5c0dd11b60d2c330867d00b603fc5d78bcb120d2ebe0cd8517175e04f25e5c0dd11b60d2c330867d00b603fc53a813d0e261d64254851f1916243a53ac05b0332065463688f68697037446d867d00b603fc53a871306962c043a5877b179604ec09e80c9033606540ba890711021fe4254890308ce28525e5c0dd11b6016c1a58b010e8e202433e81b31142131426188fd120e179434386c3121e147c355434b81ba236c19d834b1787337447b4a7581ba236c33e805b01fe06cc45089bd0eb22c0419d834b030223dc48786c514ea23f43fb84c512160f042564b8989861d2c3a38ac10ef61edc404813d095230dc0d4846f0c4e32e45b684f30a851e760c7811a836722fc0d9832711ed1d2633d8103098a0f043ce84ab0cc2197417887490b451e7633d87a10f3a1d3438482f10cbe168a59bc529096212dc333847b0236063435e41b383661a12515c2d505ae28aa554caa90ebd2c1623b8a149553270c6724a9b8ac216024dbc4c909de1512462c6a101ba236c02d81030cfa127c4838b4d14f2203c406874d0ef632fa3f1c66109551f4623989e11412335c0c7849709b214ca3cac3c1167d1b9e0798a148c73083c5d0457f97961aa2174c6c30cfd094e09d81cd8196034c36941b380b6037446d8309104a23e447f85bd039a242c2ec85d311fa242402b8611056215fc1978339067a0cec48786e7110218e448381b31206132c1ce87d108a2116437f87950dd61cf41288c0704a60ba436980cb02751e561ce87950f8e1c8461784eb14351f4632a8b8907d518e61588057061213340d584550caa1f8c375873d185204f20d9c901104e1b0c28380f3142a127446284750d7618dc31c8a4d036610b42af46e78562067c63889f109da13f43af876313861c2c66d865508b2286a2bfc1cd1216174c48486111922016c06e88db05620c241b8453f8ec20dc20e6c0dd11b6087c33d85990b7a016c1848827056214fc47e83cd00ae09443998737137a27043b087dd039a243c373865f15660bc419780f9020624142bf8623197a241c29484b68dcf016c06e88db06120ac42de821f0a7e23f402b82510e6626f44e081cd121e1cdc3b0867b0b42168c31183c1120a15fc19783708aff016c1bc81ab120e1b0c607453f8bbe24243088c5f0bbe24242b186110562037446d821f0cf616f402d83090dce26dc384870b04a2168c6748654820b2e2c3158bca80b7037446d810511fa2c14450857f11ee016c487833d0d0a16f42ef85d91212242c1588b8b0c5618445e5405b81ba236c08288fd00b619ec5c6890a80b7041447e805b146a242202dc6110d0a15fc47b8b0511420ac406e88db060a041447e85bd0bbe1764484890b1916241c583805b0fa21f2c3b389c306f214fc34f405b91fe23e441280dd11b62c14450857f11ee0c141588aa9160e114c2278563043e041447e85a10b4618941df8a9b0b020e5c02d83f91206012c27782510d3e270c39a4a9b8f8e1f043b387fb153613a434f457f99ba2c14450810511fa037446d86770d0a16f42ef85d91212) (ReplayFast.packedGroup 6 0x1894050822086db13bc52e8ad8825b1b14361812d10c221c41b68af510e5317e607885686db2b5443385cb10261a142ed8875079a158c308845510260db44368c5f01e6215c27b81a514161a7c26087ff10de1edc4f0850f0a8d317e5a68b2f88ee2cbc50fc1f9040e0e4a505c4f7034a282a1b6c455098e13bc1c0869f06da1ffc3db8a1e969b126424b839709ca29742c0412f8932125c21983ba825b1a1456a812f05a204b4599c045008e0bfa096cb4d0bb617842de83cd18a2317c59988d318ee31444698611025a0b4419180f301e2006c3d1822b07f62c0c34b832f0d6a1fd43fd84b10ea61f0433581ed04d60c4432f8581073a2332599c6c3065631dc4c88895189a25fc07180f516661f3a63bc6c30c2231dc4c9889718d311542668c6898ef184434b87fb0f821b0c3628ad9190611542668c6911062ecc63b4c8392fa038c07a8b33002931de30886970ff61f042b1858107360e1c56c87fd0e162fec3ff87b708aa133454a8be118d23364312862d111e2054287822113c2224262fcc5101921b0c362894d122a20cc494895512b2255c0d585630c22231c190832b003622243c384f710021fec3fe87270f821c2c4708169188e160454a81570852007c50e8079055a320a096cc510d8a31b40964b4d8bb617840f7820318bd2cce1fd8b030d6a2782097c6850bb617842de86c30d8a2b546318b4d025e0c1c47688ef099a2cca097cad518c6247c490892308aa1334308856318d2220c097869712361fec07987c119ce2c62637c1ab143e14e43d84b338c2211541838c6910fe0cac5994c6d85ae037c1724c69834213dc505c54b14161a7a5a6c2031699318e48a830711c5317e4698b8911a9311613180af05813106117835d05f530a60648c2583de0b92610c2630052099a02fc2bd00be1e16102826887f70b6c3c2412589860492032c06507660fea486c6730c5618442df88870c9e0cbc3ec82fb1382085c4864a07940e1a52319c673067e18cc3544b11841609a2546ca8d16212b6e0d284f115b5221e30888869827082452c4c0f8656216a092c67502492fe619088d0824b14540924bdb8c2231925e1c72719092f0619088cc961b0cac46646878656233a096c0c10d0e27e2094c0d109f62c32092c469024a04b40948b8516212ebe27b8856953b12ec54e8c50824b130c27785450f5e1ec43ac878d152204945a3458f88d219e428a87cd0c56085c2c74b978c22297456f4b898c22318456f47cd8cea1f325c2ccb315212d8e24b849501c60e3a5a6c8c116670c1c45e4aeb924e0c1c47a4adf8c22158c2df858295b730842a24a858c222a12554c67301c12a760648b1c950b1a544d3c673134d29d619088c083cf079c16b87e894b70cac43f4a55864e23424d3c62b12971fd44e0890c8f9b18ac3e6890d8ac616fc2d0469b8d3624344be84c312f5243626484bf130d1a6e4368871097621ba1a5c2b502ce1a6c0ab834a92130c8445e49058642006a47ec5e500da09a2238c1ab061611c2136c78304da1b6a47cc2c715662a7434c48a185b608dc17f488d80e6053a440c14b004e053a413c6730c561a5c63287f506ce2a4a412c4fb168d1e8616d8390815f098c05782648ed713dc506472b85ba2b7a386c56f041607ec1c885b68d9f1aa433a88ce8d0f0d64196459b911a252a2b6c0350725156e33a86110b9615fc313862f0d2e300c3fa845108b227fc5aa86aa8a7b0f0433a84c10a2a32d432e8b9689db17741e485b888e3015c266813e87b31a2c60943a78c1e1a5a181c487057f19742c0428788aa150a0dfc62b0b4106ee15f82b906a202640d9c10f060106a627686988337144452941738d9e1dac1d3413b821e053a098c1510306053206ec28b050e168206bc01b1219016e559821f0cbe168200dc0dd11b6016c00d830718dd006e00d81b31142037446d80d70d0a16f42ed85e116c61794485890911fa04c447b833d165104c60d988a100b6048406e88270d8e241c5d78455120a2a143e884ef1205048e153826681af06cc450801b01ba236c06b88f7067a19dc09189ff0d522e1434041238fea048c34340d78276012c0d988a101ae1fd40918a5b117d048e0d98bc11141035e0d988a10fee242c00d813b13821a042de85e116c617945c2890911fa2bcc1ec8be08037243c5e1817303360a9c09d804b0366228402d80dd11b6209447f81ab00360b2445f8203065609a444085bd0bc22d8c2f284f7121223f458a804f0e55006e47f88f9104a037446d81b3033604ec051805b0356035c153804b1142006c0918339067606a437f88010ffe1bdc39387b7117e080c19582691102179427b88fd02d2133402784f500f1048e02d81ab0a6e037446d8b0114e9035e3a289bd13861d740d48372803704ec00d805b026206ac0cd80a30366037446d882511fe06ec3fa88010ffe1d9c3db8aeb06e60ce436f86ff0db61bbc3988ae10e1a016c09d8123003603240d980dd11b623e447f84e509de13dc27484f31206102453d89050cfa0bc40df847101ad06fe33e875913ae269c2cd856d044d06ee02d813b0192028c06e88db104a23e447f84a9120606a4580890508e633ca0d4c33b0d3213a42798cba8337066c4838685036622842de8b630bca2c1c22a88fc8337066c3b1870b0ebe1efc09d81b311420ba42de85db0bc2)))) (q (q (ReplayFast.packedGroup 6 0x16341008213087b11dc1c9423b920210f44b6823b12e2345c48c82b10d0620e454d89690d8625e419b8b9317160c2c407886b0ece232c1ba832b19c6064c2864a9b919610f44b6823b12e2345c48c82b108261054205832b041e166c27b81a50f0e23e440088e70ece31444f8837510d60cbc07789f912c2044c54e8964887b08ec4b885c71a2e24641588683106e10f420984150816184468489790d8625a42d9890117121a5c58388cb03de07cc40087fd08b6114c19587670e4e1c2c2cd864f09ee069431688f906ea321461188e68b670c84465423b9a2e246415886830826025c04a841508162cf44b685cd11960cac190859b0c2208ec34b8b0711ce20043fd87670f8227c44358a9b129e11544b486c306fa0d8c62889f9021616ca54dcb3d12da1124223844d0bb22a6a11dcb3d12da173468b891905621a0c12082e7060a08ec3c585d912f2253c361896908aa2c1a667c455199e152a68fc1ef15c91e4e1ce86110f26120a68ecd1712312cf62e98b3c9a37042c17f4bf586622fd268cc21f05d5345e19388ca92570b1c49545b383fa08343c0423b8892025c22685b3168a15dc11d4a5d94ba2b6268ac2af06e92cf6224844d1679344e07887809a23085c55b4cdd933233744c84d0f9962318c04c4d0d8c2223ba179c5cd03e60e9467b42eb85e6196c1754295846e0bea145c2950516093267fcab719fd342e32f865705d92d864e089ff15e62f3c1df8b6097a32f445e2445d8efe1172684c62b17b5341e308899a9a0b10041fc85d9079d1b660ff861b0db1340e22a8c029a030ac44594cf999f2172c45a4cfd8c3233f267fc3cb0b7533f630d801299f733ec2e685c7133133ee45a85bf116d33e62e685d112ad33de308858699eb249c361891e99bf23d436188ec8da7111437f86d305622fca590c055164124ae1a2892a96ff032c5bf4cbf85660aac5204cbb885a12723c4c2d50f1132e602b88e2969311ec5a44cb38b7a1a12656c99d067a23ba637cc01195a1d725b7c4fb08d212f45ad450d8a1a2dba1bec68319160b8c07580e701b60b44599837d06421ca411b8577053f32c417d81ed053e0d8a394cbeb0832105c349437d8f4608dc2bb82fb06fa07b20d7c729035d2f7619783310d7a1a3406b4743827a1d0c179411b88e6278466b818f025e001408d4ae3842e2f72314c067028d02862e280a08b1f12ec2c7438b871618a2310c30b15c505f627786990fea27fc61b84bb0eb211a433a8515094e1fec3c784830ffe1edc5298a79052e2a440be8445007a15142a180a50db61dbc31583c48c3f187c208862098af0ad465d4a1d97da2872314c65d18ad11be2228628833711bc0cd4bd38b8a2f4a14cc679053123e618288f8983f0e1c6594c13899231ba1b6c5c106d92e0e2228cb896db10fc5b642218886088202dc67b00b526e601e89b8940b19cc5024b5588862d521bbc30506ed29062218b82875729041d54b1d8cf232fa553c4bb163905ce1c38172910b222c4424a439666290a4eccaa713b11c362eb870c960700345814c118bc6304a5bcc2ab16f12fde1858c1e97e30c2c5fb474986121d22102c2bd04092b662e08ad880cb178c03247bf82421efa49fc041127d1bf607986fc952f039c5f8483d8d1220f2489c575122529364658a9694572404526494392ea250a4e7c2d314551fc602487f0879f01241e743cd80920f323e2c9790012337a331c46b08da1b74331477983ca08f2331c77108120f0c60844ab96021d3433144878642236214cc4bd078211a42b185c1073a16143de87c50eb21de44e784ab07ce121c07c804b0192053211fc269053208fa679c0eb19e3081c1724cef8262047a676c0f505c933a605680729953040c2618ca891f30cc447c4ce783fa1ee2672caed0f711d2610f874899c3140428280128e9317243a44cdf92f2004c00887b899bb255c29e898895370fdc2d98397153527c618589f09993260c239898c9987158c2e08582997f1d644e08cc9095532de16e87ec96e3267c1198cb6840b08145b84aa78bc62a9a65bc5d71935274e2b0865d13a6164a5cdc27b050928665998a18877315bc2d98b9b082217e41dc43cb80920f2a64ec35116be0262649c0af00e20992631c2d9045e0d5417d4b2985f62bae33784b08a7b1714315853c8f7f330c3df8ad518c62ca400d8a1715d52ca62e5820705a60b9419180f5196e320c308871d0996324c3fd4aeb993a04b45758b2911ba1cee39d8bd6965304b45758c9d068a2ca253ac9c30e391efe0968aeb15aa318c65f88dd0cee2bd465785cb0c2229d400d834519ba1fa416b86850bb632745c5880710121efc66f81ef15bd337634b87f513fe2e2c66e86a899bf0b9463680e3196e320c2658c9299bb327431185db0aee08b42da4cbf95d6318c65f8cc395ea32ba65fc3070b9618444138a1711e132de43f830711052c0e0078b028317062c1b14cb586421e8a22bc47b022e12e20d6c457035a152a57ec5c10ac62bf2659c39b074226d2658c2ff031a0bea657c921060e23ba651c8970656235264ec923060e23c2649c7c10f1e0e740688302990723a4183891a98ef06ac22a8c928d3b011402383008be71a743fd878f0f8217ca3e4c7c90c9904b6096868281430f0433c845507021a7c3fa87fb0ffe27043bb87b70b3e03741f4854b0a86) (q (ReplayFast.packedGroup 6 0x6e61958787113101de03b898301ae0cdc27789fb0d3101de6b280c9130601dc4c68515097611a40738adb113101de27788511172213c4a282d90b32044c3c080bd05fa1de41e68217046a0cbc1ab81cf07a20264690809b029e064c0dc88990f0e1fd440087fb138227fc3b387270f1e1aac1b9837502d218c4124807708520e2c2444d6593060b446b1cd6102fa26323d0c0630f4135860898d31829a061e0a580ad0a4d05260898a0908e60f342598497093213641f78533030e05220fbc1f704c20adc15e809899a72ef41e0880d0ef6334a5d1c1f9040e0052520cd5305c918ce07582e4836306c469846318d5218cc3188a40848b0e74122477985b202f45d182fc853b0a743bc4d2180863482678c57719e20e526afc395054a1fc26aec5150ed5356e0cb81a30db5334e28a8cd2808300f40208b3f107d35662a287af0eb227fc54880f905fa0cbc53c4d578642235a6aac089030a051c01480729aa7036c07587ec9a9f039c19182e506c600a46a74d518656235a3b5c1a50ed5353e04480728773174c1dc40d981b203943f3417783f2081c3f640bb82ee02ea6a6c2e5040e04ba6a5c23305a215dc0fc829e953b003c54e4d49913619d44484d4781c603d45f54d45923a0c2c4584bcd979a268a6a1c6890d16004a6a0c6190b2934fe0648b5a94cf043c53341bb846606ea69eca63052a1fb2108c3b70422165269dc04b0192051a0dac1c1036a026269cc151093234de015812e9a6b265c33a89868eeb04340a643e38eea0f8a699c61b0c32250a19cc339055a0dc2698c1b9013128460d28a110f0d1ade2e98c9a8cb719a433382fd0d6e12ca136c65b06260c440aa815702a61b541364a7d840a0af453e87ec9a5f14144a14d2d8d160ed254fc5950c3618644a18501153d34ae04c870d16bd34a6599870d0b6529ae1158a6a95f72bec38e4d2790620ed2692c32f0c46143c35f4d239a4612ec26389529a4725ec26089509a3b01a468e4d2180d2026268ec1b902a1345e29886c09a270ac465e4b2d965a19cc33b88f09a1f249c33b88dc9a13022c2324b2b965619dc33a88ea8aa3175c4ec425d942e044c56a86850d060f3456b84b70cde154455b825d029d2bee1ce8afa99fb176c2f283cc99eb058c1894ce1866e035a074c4e509ee125c074889899772adc2d78ad6996f21e433a886e993b249c33a891c93d727ac33986751315314e43c867310e92cf65318b670fd91fc62dd87f10b6918de2808b3c8aeb18dc2ba85ba9847263433c899e9823335c24c4b57876a2d16344883096831a2c1da85928f430b743d04b3d8a0a21ac0048011072227822afccbb0abd0ed61db83b51663107455ac01100260e3a551c5730ce129de16c8a76953b08dc50c4a9b87621272537c68d05b219c2531c2db196d290e0228049096928fe4ae85e51175283e5078cf494572674361899092e30e5c4b849eb93d62682507c6c70d8a265a4f6c0f9042e0cbc18049eb8cf2263a4bcc67b11d92586496896092eb247433c892292e3139424e496d8cf2261a4b2c1ab141e0dca496c67b12592586478867d1315253e467867911a924b633c88ea823711cc08d84b4920319ac24685948f3b1e7425848e78a1e2832032c0651a1d232e0328a3e915b019467e486b80ca33820ddc065037520de0328c9c8f0301944f5472d80ca2a8a004c06500110046032801080270194009435180ca0d42386c065168116ce0328a6e8b3701945ab452780ca290a286c065166106de03281b6890701944f6409980ca026222bc8dd0cf6248a226c8dd0cfa24720c4c6170311112e01583ba8827175c209423b8466177453183c90a4e16dc2ba8577128608ec3f64449892a00cc24b44478b9610563088be0882715bc38689d91925102e2ed85d311690eb645b830f95ea2662160c5db0bb222a213ec4e10ce109e62e6858284770eb422f83f683eb267c4c6895b156a266a05ec2d905fd025e133826504060b0204ac399090502363988bc480cb019468e40718c220db2032c8cb011a25d4038806511ce0c844808331058e02544b686110d2e1fd43a9831106261fec3e0823b125a20dc2b185bf15be19ec2c089d70046074c05e800180021cb40fa4095811a2bd44ba408d847622b2038ca1712e101962098415081601942d98a2a80cb0d94187844d12da25e443582d1047622b410482e50892104c04a808d082a111c20580710456025c2cd81c704f21e0403280f5129e2584626850c84f30324224844b01c6115c4b08c5312c9025e6368d1280e30d944bc82d1047622b410482e5012e105417f80c100e20cac078827916d21e02038c2d1047622b410482e506ca0cb40388c870bc225d2038c2d1047622b410482e5011a1e0407b857303da304413e807104c125e6168823b115a082417280eb01ce036c1968781045615cc0f682ff04fa050c130444d8c221a5c3fd87c1047622b4226897912e216fc2b1858112ea2a6c4b0839d15aa253a54dc23b115a112422589e101de038c07a8b030f0125e64bc8974889b184434b87fb0f822a6c226897095371bcc5c4444d85a208ec4568449089a08cc5a285bb0b7a1584612858294470f042534979847622b411985db168908ee11d897492d30ac41b844fd8c2a13f434f4919843e038241cc33714462e2a11dc5b3047516360778685192a) (ReplayFast.packedGroup 6 0x36462e28b8b104e201c30a860d13861da46b9c4eb0d312f8e42c886310220d9c6b98875171a219c1588b9f10e618441ce8c030d2e116422887f510021fec4ff87670f1e1f041ba8ad317c607bc6c88c511b370324543409588d22d5425e80949ae70d9c55c87f50d3213ec62f4c798c5616fc5ed4c638c222b625fcc17711712d7e1048d728f2b1a142de868303ba085c12081ef0fea20043ac873d049a012c0a88555036e08e45928a3504261e7c3f387e1097a1e52592c2150bd600d46824367867a0cdc1eb8d9d066e035c1b3832f024a0c84191887d11ae1a7627d869910021cf434e82d113f20bec0858685042e16f45558c5103de169c0ee824d0f46012c109815111a606dc486823911a92aae08988cf08d2043c08584fb0d321fec3c780c901d6050c5b784890f46231c1cb82351a0a118404c45a78b4e080c0fc82070f45169e44e820d03fa1eaa092c12506ca1a8403b85a7116621c43508365132a2b544aa84cb183a1b2c6528c33073a26422d3c6a106ca049403b88710616169c55588d095c7069c37f4aab86562aaa541c9bd13fe24ac57186a881771d744de875301762a2a352c2011505169e092833717f2241a23dcb7b11310c9646b83251131062e1688b3305ca084c1008729022e1cac23d818b13f10f5e1eb80d6824b1a841b281250d422c922cdc3371b410136069804c87af0c8442d436988f6045c259412580ee366c63c832f067a0cdc1b4887709920c2c4b98945109e23cc06b88b909de049450682d10d32263435287f50ff61ffc5af82fb07f6318c4e0878f0f6e166c10b8233167a2dfc2a5809b133e005c5e286d50ede15ac2d385a107ae0f0a63ccc79099206ac2778da90d31366e03b8d9b1b5f0cdc6d6c8d71b430c8406b4d9b987621da6a6c32301ad335616882e5040e07e40bb8b3d022e11ec395818b818e0a840c54ca78f7e227a3a1c03d007600fc3a14c858852321263fc0c1194e1caa63cc07710ed302e30a8b829557224c5d98a7989f62722026c04d027d1eb62b885908b5f1b743d6407780ee31e22cbc487121d0ece2ef85970b220ecc605443d81b603ac3dc407780ee3682134c4fb1125043633682e481d30b5c06d82e480ef01dc591892480ef09a46ca8077021a2c8c07488f287ff082464a40e9867a03bc428898d165e29e40748aaa82230f042eb899e821b03bc2398499092e0434219816f0a1613645a483ff05a60b5457584b3065a0e440888a9903960f3410285af00bd0ffe21e83fe8eeb0b941048d4c821b03bc0a8814b0086018421e810d1b351a1e63f8ccc84d309a4591898284d32c8c134453b8d0e2242134cd9500ee249466a84bb098e23cc4c6895b067a13bc03686990eea1fd440088d713fe1d9c19586ab113214ec6c78375054e09a42de85dd0bc6267c683882699ab13bc34c87ff0f6e1fd44ff88010ece23cc19e88d71b56069466a4dab865622626d4c7f510021ffc4ff87670f6e335666a83749b4f2b54463477582ee0b8c3ba4cd599aa152a6d2cc4b05c9368e22284430d59368659189949b2b2c8c4ca8b231b29367e4158ce311810a1e28a84c1050d36566ca89249b3b242446d4d95964636526cdc2d5071d2a262ef8a889b2b22e403b8d791b2936664de89ff05de365e59d86aa9b2b23cc6c9c33d1b06363e0d28d8e9b232e0c354410788d211b40834d8f86e636363af89c30f0d362e5cf89809b13131c5704d8781ce052a5bbc21f16ed361606d80eb0f55360e6a88898947728ec01a83fc8b0b07cc2c24d8184a22fcc02c4d7f805e0eea6bec20d11a135ee45c8d79924a0c144794d7787462d526bac0a5035d16e631182170b7116161d285849ae7084c10087aa91b70cf419b88da9ae3084c10087ec9abf04bc669c035093131e659189a2943f0fc41e64077964601da1abc44f1a0901de4d18b2300ed0526168843d1ada0ffa03bc92505a201dc0a4804300c2019c21e8357177a08cc2d98abb1962019408580991a96357a21ec06d00c2010c07782e503f2082421e812e86af01dc0a4806705a20d5c06d87818216163e293814a86af01dc0a4806d079a1e044ca806d00ce018402182d11a4626344cf8cd30fda08ac032414985a201dc6b683ff029226541688d6d06ae0ffe077814d05ca33cc02281f9143e0e3c24c414998f201dc6b680bd02920f3c1ff8995131a267c4cd898305a2163a3d0c9ff179d052608981490f02295c3d04cdd8396053a63cc99500ee0f343c08d6d05a231e466e898d133e14f42c7895098f30b4410482e501d631e46b7c22b07f615cc18cc29f063207b26b6c0db0216053263cc7e70f3e14f43f04a6b808605321ffc06d0bc629ac1ff83fd0766293c63c810b029e02d429340bd808a011c04780910d3a02f41b14cd392b6260c66980d680ef2c8c03b4d6b864208340fe812f08ee1ca26b4c0f9198a04ba4f9c46713e5359e158890c9acb0ac45c9478182261e026b1cb3317d53566467853d118d01de4ca807712492ef616881131ac21e044508adb81b61e860758390849309ac0f6407780ee267c318898d1aae092406b43578c62263428a82d113060d5c44c81a509e212ec6ac463185a2044c6b088a11aa50d5e16880e71ac501de4ca80771249052608987811ac205343d083cc80ef01dc6ab80ef01ae16640a4898d04932ef440389c311ae))) (q (q (ReplayFast.packedGroup 6 0xc1c65385510e9f2e3445484cb173e22a445a881f19f20e7456d869703de1fec628878f0f820324181455186160d9a1dec32b10f50d9e45b889d06560c8443d801b04cb276c19b89fa837b0b940de8260824708e411b81b7042a00a40a84105877a0fe2066c367020a1d3c5f180cd18622144092847d024615441328a248aa308242eb856f126603ac0308551046206dc0a8426580da08c411681b71aa605420dec0611895048e6188851024a346c4ad85dd00da06f444c89db10021d9c091815101b6354c0bb822d04c9048e0c981b706ea08c40914d1b9336213c4a283651af231ee6c180218b9618441ce89db09f61fec56d878f0f82160432e8567004106f60de80e702a130c61b28d7a819b1d3c50b80cc8aff1fec3c787c1057f0afc24440cd8e9e04145cf8d85171a1a146d885bd06ce04142bf8305114a20641ce86110d2e2b6c3fd878f0f82160432e8567113a0cac6c384fb0043122401080cd000115fe308882111ca237c44f82b10afe22f431782b1073a1844195869715b6361c40087fb03e207cc27d87670f1e1f041ba85811ab6197436a80cd09112f8e68d8a1710ed1d3e1b38be30e9e267a11fc23f18f52f8e6d98da906ce2f8c57a8ad51b6e25625f1cdbd17c62bd46dc8999073a12f42348c31194536f61e883cd15ea1a142de8db9133218441ce8ad70fea1fec4ff878f0f821aac2c385810a1e07bc32e8aeb05ca0324073848909f6225a6ddc7fb0f822b626dccaf51b6f2e2c40389c3071236d64ed830c97c7262c57a8be29b6736a443a887715ea0e244394da9820a0d9c6d44db191c60c144544da99aee2e2c40389c313b6361c19588bd060a22726c3c87f060a21ea6c2c8ef060a22d26bbc8f1060a22da68dc93b10b9309e033815097c70e244c443f18bd61a12082cbe306ce1a841b28105012a1bcc1f84ad793b6328a379cad705a2309c11980bd05f60bfc658810b0de61fc41528099142e256c0bb85dd015d309e4cf8ad512b10fc61b38be3020a025409286a106ca0fc418cc751017a2e7c4ad8319173e0b4467982e50472346c6b84319973e036c6b883188ea3267c51a895887e30d9c5f18105012a0b4409286a106ca1d440898d61017a2aec17e80eb01b60a840db814f07e218c44508b8d0f3d0fc6168811305fa2aec150899f12b21a1469083f10a562d623a8c36717c6041404a82c3024a33c4613851f0d420d9405e82d105ca1d444ad8cf304720bfc0858d5591ae34f610681fd0fd933ce0db814b02a2043c690475185a20b940f781250d420d943428b8d0b7a24a441989571a9e0ac43088c650c4e18bc44486970fea20043fd89ff0ece1f0435587511aee161a678c8b905821a12613c1250d420d9418c8c27171a354c0fe88d6984f036c075895b12ae0f2c3cf8685046e15dc2de85bb0562188c5ed431981b603ac1688c27171a354c69e82370aee0c62613c37d12b5147e4c68b8d12a50b0e45b899f109625bc4a0899913161a142de82b10c2215fc313862f184e31440f78697160e1fd440087fb13fe1d9c3e086ab06ea161c28d851f014a0b0a613c4691282212c06480e7112e13ec4ed87f510021fec4ff87670f1e1aac3a88d7709112dc66c3898a88170b442054a498192039c5b7887a8de719942bb8cf317d5102e0898d611142361204ac3d10d420d9404a8ad70796102c57a8b7088170d943508ad705a2102c4cf899b04660e7417d82ff1962042c4c684bd08d2214435083651862292444c8cf10646309c3f8440b86ca1a8456b8685142e16f44cc898b1b0e1bcc56d4095881636444cf86311172213c4a283d105a21a841b2898d14920b946b8810b15760bf46aa823906c60c8c04a88989b230f441688b9f116e0f346c8898b1ac22d64073850f112e1aac538ca7113b536460928b9f1282212c6c38c510402084c04a87e1112e042c0de814a9b0f03240738b6f112d102e205899f13360e746c386311319361e23484bd1862360a524c0c901ce2dbc44c440b87a20b443508365017a1a142f5840b156e358465d82371a29102e1b2812507a21a142f5837d03de16f43508a491b22353c56d8d87081530c627d8c3113b5361e56d8847127a025444a4d4f86fa02f41688323037a361c0a8810b005201cc394808b046e353c17d409589f6276c3fa88010ff627fc3b3878f0d561aa43a886270c5e02526c8c98915b70e743088c6119ed292606480e70f862dbc44a84bd073a28e45248cf68f872624448839d13b61f0c67b437d86fa314256bc2d10226358456b8a5715b52b5e16881131ac22b5c05e8a571a2b03ac06d8392820b04141b3874e8ea3068c68a474f9716201c22ec9c313b6360a1c4c5bf1b510c3644a832b11a504161738367020a090456a8af5061a1d3c34285bd1b5224f44b58d9112ad04161b38be3024a1a142de82e70a6e18ac5c5880f100e202c3b389c30e121c2c27c8751020a2fb4329860d14460e2434c837509d6029422e438987120e342cf475189f20ac434c8cdb114a22ac18684eb0ea21022511cb8b10161c2c31586850b7a194c227880d0ef6201c4e1880f0ece049416886a106ca1a641ba84e509f6064c2ac850f144614ec6b08ab7022614ac07389f910fa0a841908362944711a425e8a229b5318444134be390ee0b9c1b38be304822b5418688670e9e285c43a886910c6) (ReplayFast.packedGroup 6 0x35c452040598042030409285371336341c2e68973109e0ac45ed89bb0d2e2c1c31788f310020b443b3837106f20cbc1a080a505f635d45e2821709f61bc402c4645804222e401080c111ae0c846b280d6860718ac5ed82b1007d01762f082091926289408689d88043017457a802083a30c8446a41758ed21cbc11340e183322b8a046c4bd147100fe2df862b0c221a5c5c48c7917c21fd415a82ad087e27044ff80e10d5200fc0e8833d01190086010805d018205d400d833706061e5418643038e76006c19b805d01821e5438e87f510021fec4ff87670eee1aa41b883730c8a191c423830315aa26ba181c4cb073a0c0c09583ea908f285c46a473b8e76006a0bac32111a60c840ba8847171a2352423c2d30642231c3bec4cb0ef905d6190832315aa211a010c05d1192006c02e89d10042285c4cc402193a20cdc02e82410182049429b8ad5142e25644b7884b1282184434b802102e927465eb880713861cec6da48c995aa0c841918a1711aa211e463887d11a6276c3088dba8efb2f8c0f789fa8eb7359446a47219aca225a38dcc5b154a2f22161c2b10585194642e870710e912963be880f07ce129435542538ece1bac39e8bf7180e1bfc4dc82528a7f0cf46ce4413835e1d821f0c19f01a21c6c4ed43879a16168a08fc089023d0d9e0cc8c0c858714fc0d7c7170e6e2eea099cba1172a16d202ec2c300ba04cc0d780c10f2a2b5a0d7c33d0e9e227a099c2c3056204cc21f84450a320d9c40585bd0b9a1c2c4b586510ade232430489d0826701741618133035d00ee40087fb0ffa1cf43c7870b04a200ec32a433f870e0e342c041af86320ac406083710eba1d7c3b089ff13861cdc35486970c4618fc304861101ca0c32099c05d0586049429b80c10b3204cc19b801b06322e7c20941338c220ac434b88010ece0de45fb87fb0f821e3c39e8341067e0cf42e68be9160e00ec128803f17a100ee01d81330256108c501405d858601741f041758fea20044ff87670d521aac1b883730c5e05d415a81ae87c333c45cf88b5114a2064524802110f50176161805d056203041b8875f1386276c34b8611173e0c32072c5d30ade30145d0405d85620b0c0608125065e0cdc19e801b15b600ec01f80391022208416c82fd05f62e7c087810b047208dc423875b013206dc2e6805d04a2054439a80e51386276c40a40598c221a5440087fb0ffa1cf43c787c10e162fcc128865500b20f843904adb85620b0c59e833d11be0cdc00d834105a60c8c5cf8685171a21fc47785bd11c6276c3088bdb160e2b6c1ce87fb08b211440f7878f1706366c1724b3d866e0cbc16181250d420d9405e801b05b20bec1b283d706fa2e7c171832102452bbe02b82509407014402b8aee86cf14645018bec85870b0c1b3889f116e0cf45c588071386276c56bc87b14930cac44e4367858603041b388f105622a843af89c315ad2416195889686cf1c1c48288bc85870b0c1b3471b8e3604e23a8c32111390b0e161875114470c646514795833e29e23a8c2c301820ac45c9801b06321a761908483864621f2209c32311290c664f88225938a276a046c08d04490b0e2418c510586083c44e848318a20b0c109820f0402030420980c1024a1a841b2869d063236443f0832f021627e234ec2b11aca200c00d832f06461a7443e42c3890631440f782c3116e2e2445a42c3824a0fc424182d10d420d9405e815b19e63584045858f01f2042c62882d10d420d9405e80c1024a288c4cc82c30562184419783370d2e0bec00d83210f29120e0608483149228d43a888a905622e4c00d8321118d292616882e71492216440c88ab116e22d407380eb01b6243443d87ab13b60ad415684fb039e1fd4542822513fe1cc45e28b8a949333ec24182d102b6039c5248ab705f60cbc06082c310070ac44014a49842e0304524884b12de266444b82b10c222f6c27d89db160e31c43178801014a356c39e86f11b0129260608a23856231e46b2801b12670c84469448385a2120c4998859156e2924458493385a20bec19780c1082602541588a22890724cc42c88b701ce120c43d49338182104c499809516e22aae1978a71822627e2499c0e70182120c43e89059aca2412241c12513b61fd44ff8b8b0d420d9405e832f066e27e400d83211555104e43a8d6507ad056e43a8d6710e5031e08a815b018d0e261fd8b3c84cb132c1ce88d7019b0cac6198898818303340908933060e23cc168830b11720494060895b071208242f182e504ca267c119823b176d099618388f305a20c2c45c820905ca099434b87f513fe2f5c6d642658c121a9446b8b7b064209921c4c933019a03044ad830711e60b4418588b9024a1a844cd8d070712267c11985dd04760bfc241898d01f20efc25f8b3f18ce1e62060c0cd060e24cc47982d1061622e409083d114e2267c11982ff1862104c10480c105c930c606689330616213c4a28c7b13352f8e2e582e501920c0a538c93311ae0c84195826581ae099444c4933819a154456a8a17126625641c48af512ad24ce066855115ea24ca512cc87192524ce066855106ca0c2c1838ca7126631440f7820311a627ee2e58ada9267032406684cb0aa2285c34285bd06062664469832100360cac19b8b8b14e22252181c611073a1a5c3fd878f0f820c0a2a8c3650616)) (q (ReplayFast.packedGroup 6 0x56e032815b05360df44c1814911710df61688b3300ca0a6c0ad86a106aa03bc34282e50b1a052445a8197116e17643c4889c86ab22bc50b898115ea065c4bf429b82b621dc126c85915ea21cc0cb8a1710e9065e339803e830f03d407187ee82b7065c0ad82410d420d940c38d950d961a0c4cf8bbd1799061e0cb815b05a20194126829b130603bc0c382e485370b445998b9f0b1a2602126c19702b60194350829b05a22ccc350824d01de0b941aa8999171a1e24469435585a203bc6b082e516660904350836506fa2e346a78d5f0f120f2c335847502460cb417d8cb10b760cbc1aa80990a6a188c0db81510162156427286990fea27fc367437d85a203bc17281ef1ac21a142de8b3304820fc4158861119e62f6c58386970116188c22787fb0b1e1f04085858704f20e5c2b08d050932127440b806308ea14143f081df002607f4187c61f0c0d093634285bd05a20d944bf898105622f6c3088b8d0c462c1c34b895106fa20043fd81ef0e7a1f0467b827907ba1584126821719fd065e0ad806510da21dc43a86a106ca2c8c158886310220b443508b8d10ce2e7c2e8887317b61844601871d0c46189c317844f08a211643fa88010ff61d4c3ac87670f82065c1728d5f03de119c2398cf710de32dc1ed83d316aa129a0cbc86910c62044168836501e603d407188570fde08dc45085770de20bec2dd8473065e12bc33883750326065c2ac8a1b09ca21ac347885f053e055c0f78b1506250a6e4c1829b11ad061e6b8810b030e35b214dc2d1166603bc17287891a7a102c679415b89da1a841b2867302b601dc168806505360c3c1728201041e084c43e87a3160a2332276c15f02b6166412082d100ca0d94599829b061e0b94100820f04260cb43bc810b17d60e3c40b87f2861f01940ad829b05a22ccc3508599048233ec18780d70c560ac45ed883911a6064c628820d029607f408587288817022c3c0430f8b32090467d862b05622f6c499429b8d420d9433980770b320b4407780eb01b61fcc4c185c705622434342897f119a177c1008573064225441e6829f1206085c11a83370e5e0f044bd8acb0faa0d8a0adc06510da317c339859905a21a841b2815b0b8e18ac158885b041e0c84628885f01ea038c19b8b8b10721fbc4078807101615cc14f875713861c2410b85a10cbe33d434c41eb81d6084c17241858c0607ac2bd417f8cee2a4a057c00900262faa032c0590cee1a840328b2d11e6102c1b2817f00ca016433b88f30c8a1a8459682b10a3a236c45e83710ebe270c34b871d0c1218e4477406580b219cc32c865702fe1a841b282d1030a2f344cf830f117208cc39582fb196205dc0328d4b06c61fb4152829b13ee13b4610899b1a0e256c2de8afa80cb08cc03280af0bae17744cd895b09961e4c27d8324861f06140bf82c38632360a0c2c17f030a0b0c50b874e8587061416880590ce605fc45b8ad512b21df4187418582fe061428e80d7066e0c645c689b102fe0c2c26585d100ae0b0a28ec32302fe0c64190887c830b05fc02c8673144505fe0bf80590cee19d433986a1030a2f344cf88f302260b4455d8acb04660cbc45c87c30a75061602c86770cae1a840c28b2d173e2e3447788e30c22172c57d43b98b0209763e087fb0e3906160bf80590cea19cc350836504ba05fc02c86750ce61a841588185173e147428f83b88a3b0ac41688675065e1a8c56589890b9a2f6a0c2c2d106ca27ac0c28acb065e147a0bfc05910ee1a840bf8c530cae303c28e440b942e227a12ec25d142e102c458425d93d622dc12e8b228a770ac41dc8bcd0c62267a1dcc365030a32cc1b282d1017a0ee430980e71ac214ea1dcc2d102be0ee20c2c2d113d62b2c0898ab705421a0c34283630d9606143ea8a1f029d1f0e6ab851f86ca02f416983230c2632cc28f46139a92225c08988a10d0a358468a8cba8a3f0c8c16982b103a20ee61dc851f044a0dd228fc1930a3e044c5c688a10296220406d879e87730d9405e89db10021d9c1ba8193034a0ee408988a10296220434280db072632ea1dcc3d108fa0d941e58d3507720df40f787c28a3b215c50b88590ba2276c3fd87c1173e21cc3088b5282ff314c43b8b8d10cd05d66d1851d02fe0bbc17582c90d522e2c3138174857f0e8c30982be8cc711a43314789841e211a0fdc1fb0f11019616c80648de719ec37946638cb2198a050c4c10141211e16f8d6a8bd32c942f444ab8cfa12aa3c4c2db1add0a7e16d829e89d313a44d5473b8b8a27a2397c67313c5019659980648e23131c5e946f38b862dda0fbc00d03ed1bc616d8a9c8abf14142af46d98ce62462063c2dd018d19166278ca68c5319e457e445d8bbe28c214ac2db052910de0e08628868315cc36c4227886e35fa0ebc2d10f11068e0338260824b19742444107803e01e2060c04502320262052c2b5012b068c1bc40598182016409287950149016602c8021024a360c1208021018213ec4ed89c90fea068c0cb89bd13fe14645c586a90c5e213c43b88d70db61c44398809511e60c8406b8a8b12560b1c083822703ae1f9204ac6a106ca02543794125866e00846d64059804222e402c8319014b00846c14059804222e432282b100b2008443b899f014a0084060837108ba1d7a052c32f066e0cf406b88f305a60bf417d810b046e) (ReplayFast.packedGroup 6 0x26345e682cc8947067c6d542cd898a015c185833706e632843ae875f13fe270c35583a70d32134425182cd0949147e010851d01ae00fc18588d712b61c6c6d5451d8042355a257c39b0c2e0f9c61f8696894b131402b85cf06160dcc650876701fa307c252418b8192062a228c0f501c6005214dc29b12aa0a6c2618952882725544c388ed0e92264a0adc691076902f62b4859e8043008457a80bc81cb040c25740bd8826008401f845101ae02f4276833701ca227c28e88b70ba615bc099875d02b5147619b8b8b101e1d9c0adc89d17920ef2072c33701ca056a099c6771505039627682b106e21d843b187370e1604cc07288e282670ac42b785d300ae17440998b8082b713b419b86a1079a2cb428e88f1058e0ac4550875d137a2a2c58080f91412056a28ec4ed1ac902f622880bc826709440f78217026502f606b83370826008401f86a106ca1a1416880bd173e16f428e88ab1032229445b889d0ce618ac5c5832b041e0fc44078807101621ec07a80e30ece1d5c4e18709033e1eac5e483750ae60a7c10b85a10cbe209c0d4831302a60d3228ec021173e1a142de86a106ca02f416880d7066e104c01f830b0eb60cac10783f10e4203d40718add0e521d842b98737053e085c28e895900ae0ac4128451d807e0c2c6b24451804200fc228851c895f26f43ac84ae8a3b1474190889d064213b415888bd01cb19dc072451d8ea20744383890889db0d94183864488a3008401f845105b21a145cf83210b7a2274276821705f60cbc40188d489db0c8401f892f0562094439b876113e21a72228c30b0ea1104e010803f09da035c19b8af50826019422888ae89db01945e044519006362a209c30b0aa222ba1b7c2b508b2300a118c9ff137a365c545411986de04f2010c021007e0484350836504622124209847308a222d459186850d0633f450489e1023604642a68ccd0606234c1fd822b03ee0c841b1808b162d1146010841308e6255c01f86a10616015c22888ef195a19dc28e84ed1321147633b803f061611cc373889513e21d746cc82c71b42234a228c95700ae0c2c239836505a22c8c34286e70b7a22540cf89f105621d8457287170e6e07bc1288c51042e032465582fe882700fc0108413116a255c4c484c50cea04843508365142e26641e0845111de32b465781031716203c406874d0ef612be3f18b0088a3212435082d11606234c19083f101ea038c394441392ae00fc02b8989098a1a84186830b033e104c4778cad02063282209c30b0d0a16f4158841313e10c0e2248b6284630c0c118803f032e11441b287bf142e23c430883df11aa067c4824451913e0c1c40f889d07be067c1de43038462008418186a106ca065c59186a106ca114450b82d108e6290c44e83f101ea038c3d585a70aee08dc190829e88a311cc45b83cd0d0a28244f082d10d0616f408b850f0eea153430880f5199a1a5c3f083970fea1fec1fd89ff0f820cbc2c086570d550c0e1188021007e065c09086a10606285c40d82d10de222741f880f501c61eaa181c1210d4222dc4268b0305a223541f880f501c61f82157cb2f0ee908c6181823112b20abc4dd88e2855f008401f86a106ca0abc2398b230dce0ffc44442af807e04844a986f108a225542618d5d055e2222228c83507fe12bc4444231807e08c422844ed899a06ac6378b3b194111461ff89bb07b508c601f823107fe0084239803f06161a841b28b230dce18441588697100221f43b3832119c20dc2118c3030042114401f812105a208c40f78c5101ea038c0798bb70fbe08dc44b4231846200fa157c675007e0c2c19180d7066e0abc60e44af81e6141c50a8c51093a11dc2b64451807e0ffe308824c87b7296c45e43038ce6170c181437d88e627845d5840f09b21a1a157c51518dd0a6e26684c5130d008614d80210ce6285c0328980804300844a8897f0b96008450b830313010a6e14d803e82ff040c4de817f0b720baa14dc06512fe22bc30888cd0656223c126cc9113e108c63088b8118ce1cd20dec5011a5d03b60768a9a812b0abc04a41b7806a0e3a0adc2b1131623ac072c33d15421d743b089ff0e6e1aa4311878b0c1218fc072403f849a019414d898302b623cc33b833d01de21441be88b907fe1a841b2807701de214445c8b2f092e13944cd840b02a21a640c981b710021d9c1ba82a7117200fc4cf88d70462080c0de437d849a019414d898310a20df44cd8ce311ad0df614d815b06ab26ec479429b849a0a6c1aa86a106ca2c8c1be8af51036338c44e437d86fa0f6c0778a17109a2cbc24b840b02a2154c341440b80da018409743db86fa03bc350881b116e2e3434183db11390df60778197116a212459784970932234c10182e505aa0b5c341837d0f9d0f6e20583f086ab093414d815b06aa0f6c5cf884d19c62352205c66f092e1264097837d8aa60df21edc0ef0a7e1a8415883db0cee0c144dd8aa1133221243ae8b8d137a234c1f882c50cde35a417743f18f120b921edc8e511be208447788f10c222e3434b88e31002156c3b388eb06ea11cc0c98d3886fb00ac0a84355849a0a6c0ad853f06aa1c1c4118ce311790d560ad87070562221c477429b80ca056c1aa88e9053626045cf89bb12fd0a6e38388e8849b056c43b824d10ba0a6c43a8b9f137621ca14dc5990ca1))))) (q (q (q (ReplayFast.packedGroup 6 0xd9409081170b4e314419580c901ee2ecc0e48017005a0c6c45988ab10f6132429c8c13189a1c5422d86ef026d0c6e0038ad51882030415e882d08c610c42088b9a85f3027c0de8365063603141964115954e1f9a062ca4913f20b4457483fb05f2031408a8c6d0ce208242bd841b0bfa345a18dc365065a27e408b8a4905f3057c16882f907f62fac1e382e9840e3142151c32f06660cc40de84ed11ca23b40d584c9014722f40518a5a837b04840de86c30d7a1aec29682e905a227e43408bb5023a0bec628800f054616b412c823c85d323ac23484bf16160f6a0c4c5bd05d1027e06b8021109e25cc4798d511132067c06889db09f620043fd87ff0ece1c9c3c787b702d2059c5a3807502ae06244ca84c904ca152c292809f10c906264c682d110a214dc46b831b13e222e41018ae9188234ac31d82bd0bf21804142417582ea062450d4289865e0a24221897307be259c0d5826487bf00844bb868d037a258c23484bf06462c2c44543c781e21fac17c8bea867b24d441f8a1a85130a240cf869c866f0c1c27688f2863726545ae898c85130084090828906160c84166c8d911ae04b444e42898d3a0b343af831b05120de218dc69d01460b343af837909960ac419088d71b4e2272051c0a3044b08941bc42cd9386276a051c3e1007a13ec06889db10021fec37587270f1e04fc0b4848b0146006464242658a721ec44db41bd8d862a020cbc17505620de43af87610f1a270c38b8d7319b613e45e3417597e22a945fb4065917a2ba446a403f8016000c3f7402182ea00fc010899500ca23cc1838d9280cb05d446b8021132a0b34132817511ae0b44032803f00422654350836506160c8445c832b040622643c382e50fea03d407189ff0fda352c5c5899e804301940ba8021032e0ebc0de88d7041e2a7a0dec66b0ae206f44d2419782ea266c01f819711ae0c6c479832b1132067c68383de863705d44cd88d7032e019401f86a106ca0b4419b80d7067a22e4101832b05ca226407a80e317921fb46a5831a867b05d40cb88d70b360ac4556871c866f05d46ab419780ca05d401f86a106ca0c1c18588f311720b4446b832104060b9407a80e30fda352c0cb899e80cb05d40328982859b05d46d740278bbe009a0ecc00f18fd041e224849507522cc2037c6f7020d009e1d783fd07ee02c40378029004e31ca0bac021146a076406b817500422b54166431b8eba1d7c4ff89c317ae1c744cc42cd866e0b3456b82b106e21d7c4e1871d06190b36010803f17921d743af89ff13862f5c38e8b8d1331076634e8321007e008446983ff15aa22720bac021007e0c2c56a8b8d103e22dc67d8826822329d43af40bb88aa2592054cb9f079901ee33b823080b3224443f8749112d0086010805911e60cf433b803f060e02ec0ec88d7059a260c24f8cc902221d744ff86a90d561d843bb87170ebe270c4de87650482256c4b9884f128a1a5c34c85f1085613443bf87830ed218bc0ba8b8b0c86302c31f86410dea1dbc070805301520f1c27583e5003e01ea166c03f0f2a36aa0bfc4b913ea138a088c03f18022b744ca86e7113102ee010805911e60cf401f83070176256c4c683cb059a235c088875d09460dca088c4c50cee039408884c50cee03940bf83c1133d0b3601f88f3067a0c1c08184c51172015c650819f1b05016601080bb00b20764166831a86ab03d407187ec8637008402c851f03b10b36168820905ca1a841b281fb05a2214403284a513060c6c6a34059804207643508bcd00b20d520ecc0211172147406b82cd03b2235c6d58021066e256c01f805706162b743ae875f0ec227fc4e187170eee13ae01f819f08e602ec010895b10a21a5c34c860909ca33341818497072e1a9406485bd026a03e450484b3077e143c1f286410d590766010851d01ae256c45c86a1131a2f3446b8dab007e131419b8057061625cc4278945033e2b74650875d0ebe1d8407e875313fe270c38b86ab0d5231f409f851b0d2e1a6421585f102ca102418a831303b21b72166c0210a3a035c01f88b90616256c4c1871b1b0501362658ac7009a032c36e418989d611ac5ad40bb804225cc4a2803f133606244ca81ab059a23cc183833d0cee363c19280d70176144c63742cd859a008428e853f0a3f01944c18021007e0484350836505a2129466a80f501c603cc3f6851f06590abe07982ae894b01941c48983040e33b2132cd8f1b550626010899b12e6251401f85370a3a035c19b8265130614ec29a88f30cee0b1c0c48b01131a332411884a483130cdc3a289bd0e8e1d544e1875d10120c4c1d386970d322f2435584d5031114d6010803f1336147416682651306048435083650a6a14fe010899b059a09941aac983007e04841aa453b8042266c1b2803f02421474166826513060c1c47986a10a6a0d561aa88d68a6b0b442398cd50dce03d4071832d07121fb428fc22b19620d8c5e581f686ab0b4410182e501ea038c58187ec81770b1c19b83df06e6185c05d42658042256c132803e859b00844cd88b9059a0d52252c6e70eba2f2444c42cd8042147406b8337133600fc18588d712b6015c42886a105a2147c4c184a306e61d7c3b089c30e2e1a6427282cd08e63334224849706060eec064840f082204d434980f90ce228242bb83cc859b25cc427803f0d42) (q (ReplayFast.packedGroup 6 0xb409486850b7a017c07088bb056225a43af8761138604ac0acc95d146a0562095c4cb00ae06ba070c241142e2bd457f80e1147d04a624f80330042268c4a4897710a600b447a805f025222ec4b4875d0ebe1d844de89c113861c5c39b84f919b635cc3b484090eda01344ae83c302562e640acc71d133904ae47a89a1165a171c10f8386809b0ac4010894912ee214c2e88057180e0134128412995aa1a1457a8a1712ba2bfc070c99d15b22682026c21b01c2013206ec77307cd03366038251043a26e202fc02d0f8e1f043b387fb02e900ce0198229024204b41858c8b1166017c5c688a908aa304a02fc033024208a4096830b02f60cdc64588b302be11f445b805f01f213c426488a5103203440cf802d182614e422a875f0f961c544548375026e28d432486470c9622d40948563172e1964236801d19020002055c61118e10216552837280df0344412405f85a227e417f835d047a003c00381dd01ee3142019c06f00660d94366403382f6076c18588b901560b44620897310a2213c068819f02be00b423e812109f6017c26584bf12b626342948d2b06d2026c035846117f20b9407b8017006610042de85e31336341c34f88010ff61d9c393878f0f820dd40b482bf11ae0ab403c83210dea035c623808480bf05ec0ed830b01560b4445c885104b205ec03781db061622e405582d1188221444cf805f0d6a1c341298b0b05ee119c23484b31319017e27d82d1061622e44a28973109e03440cf802d0042048417e8b0b0cc2196432e846b08d2276c4c687f510020b3406083890ea627043b387270642033402f809b002e0dd4095816901ae16f406e815308520c4450d826f0dad02ce0e9831081570cdc0ed406f80420484114830b066e22e442882d1188201bc26584bf0312256c4c685291a5608ec1b4846100d62fe42ae80b3015617fc13082f70cb61ae431d860117720a14166406f84520c2c45c833705a221440bd82590452267c0bd806f132a13c418588b9066e0b446208851033e00b40ac82650ebe1f2c3d8850f06ea152c2ff864b0c8e192438681290cb219745ff825280df08a419b82d110a20c2c45c817b00de09661198ae90e1a094e19b82d1061622e40af802108fa04845858469059a263410182050e562f52037c229066e0c2c45c817b05a225cc428884f01a2067c01684fb04a60d6438680d70136276c61988010ece1c9c1ba8169188e0ab4214806e84a7310417e85ff01f2143c294898d18462e145a3422982f6076e0cf802d14f105ee0bd830b0242076c0968ad683b705ec18580210242226419582cc82ff11e4297817e81cb19f407240bb8a1e02ea0bdc17b1b05010633e8040839b184455741c998aa284c1e641a786b20bea0bdc02d1876322c60e4041897e11a424f8103058e0bbc3fc84ab0e8a1d2c221838d0eaa1e343bd8311062601040bd419993961a5a0cbc2d1166505ee26a817b0bee076c29187a7039a109a0bac37306e206640ba4189899226520bac4f91ae6315a0acc539132901be03786fe8257067c0688166815f1a0c4d1405399b2014c05740cb920e0cc447640c58ca615243118804815f219429240a38af619c204fc41d002202ba01dc963067900b6010802d0cd2027c14480d7066a0ccc01686890d1600ec05180cb0256031401088b31156229440c8bd9035613242778a0d083e1a643fa87fb0ffe1d4c3c787b716fe31246c487030dfe22a43d4871f02ea22c42348aa70a2208845d481cd02b209bc615417589de127c5c68a350a4a22dc45a8cfb103e139c2b180c9073d04ae4ca8c391171034e69988d68197322c05182c31171028e0168669065e00ec23e812115d20fec17d82fd01f2028c065869b025604b41f080d305ca0964342412b879e085c23e899f131a265455384ef01921a6417287f504b2095c1048a3b1382266c314895a819719a46208ae90cce032c56a83cd0d061abc25840d38192306429c871515a1032e1b286cd132a17fc0d584c909de239a051c32f007600b433482fd05f60fec0658c8b12e6028a065cc4115d20484065899f131a11a406984bf161611ec17240d383de08245c4899a81971b0c34085ff04b214b45da8c5081470cbc01d802d0cd20bf462083fb04820a2406b83330d121a2c64580c1022e0e24427894301362fe400b841f05ca032423d819f13b613ec5e1880080770a2406b833111e60cc401d88ed099206ac47283370666028a01dc02d0d120cc43458bb1083e208446f88e5066e0cd41998669065e048429b86c30392227c15188eb0196069c0c4803b1ae6336c50d403b86660d9c398836b097e11a45858331066a200401d817501a604ac129403b90021cf43068c65160e00ec31282290525032e25f889f083e208446f88e5066e0624158819706f2032c069875f0ec2270c39b8d7319b626d450d8051180d0a8e36185290cfe2cdc35f85bd0b56188c1e682b11592343463241c9994a1a0447785e50efa238a016c28901ae0cc4016802111ea0b4404fc9a300421a1404f8319037b226c19588d8813f008445d8a3f0bc21df44ce402d8512035c198833506660cbc04f81bd054600b4062cc3906323072016c09f13f203e40de82f9005a03140e488b1116621ec0688aa6839311f4090869b025a080c1f08c51112622440648aa6805b27e407c82d108fa) (ReplayFast.packedGroup 6 0x347408e40bb89362d146968670813f08041c9404185a2142428180bb0cce027c23b84730cd605bc19583230a0e03cc0638d5118a21a0c02981df04020102063c0c711ae0ba41688c510d0a00a410981510c3e286408b883d047209da08bc5e91a1208f2063c2d11ac502ee19585090a060b440798117025600140078011016e0b9410a80c707762b5405d412b85a2293434486710af204ac6698c5082570b445998394822f0cac284850305a22d1452640bb81e612640b685090a06141c19482d1019e00d459980bb071e00445168689022e19c405186cd0bfa1ae2067cd4303c5031e0798a608177023c063838e816f1a2466340b581e6065c0b78b2f092d029e34584e2814714c4270841b014501965998a2d05fe0774206405f85a205c40ae832b05fa0bfc599870d03ba085412a8257016d0176077815080a707740f082fa809f14a423984b3148631d4373804f00a618dc3448a810d720d840c682a50131014e294847309662dd42ab81830169013e294868d05a62a0435c867106b617f42d8863a803b017c029801d116204e406b8819114a22ac0278a49191621ec4598bb3098613dc3c38a0d10021ffc28b87670dd61edc6008bbf0a960cbc19980a713f203e402e8ae1027a033c377405f80a601941de80530272035c44f8331003a22c416381b8803b014c09c80d7103222ac027812b00be22d440f871d10021fec3b386eb0e4e1f045f38a4910f6067c56e815906f20ccc15a86ff0dee322c34289f9116607542de80f918d213dc2d382c118a222dc0648563171205a409a8581003a10a403c405f8256017c027813901ae014c03281891166072443d84f71032229445582d1041e0b9451a8b9f019222a41e684cd13c2017405d41c9865601920c4c6c3039231d2095c05f08e6014c09c80d7113e0cc409588b50e3a20043b38add06e621ec0d586e7116504ae09c80d700a6227c198805f009e127c0908189116606ac1b9875f0256270c3c3887a83131b0c0e48b3682cb18643d64053809e017c032812100a6322c0b28b0315aa06f41958af501ea038c00a87df0f3e05d43e7416595aa11cc3418685148633f40c489e080a7017c027806500a604e406b81db04060cac6458ad50536032417282c51766086c0fa833106e61d743b289bd0ea61edc58083131122254c0b28ae083eb2bd40fa421b91da032c376898680a7013c02f86a100ca04e406b81db19160cac56a805283ef13dc57040538d060a6c5d98af5142e258402980cb145604441b9405383ea0cc4163874306e61d743b08765137a1d4c38b87b716020d0c1768313062204fc387889112a60a340ab805283eb21fc471817511dd076e090811b95aa046c34241398642019202fc065005a22bc02f80c9037a04e20eac2dd16cd06f61018c5083732c044df8adc827300b447488af009e0194350802d06422b5406b832b12a20cc44478683033e2b74513876508aa133427b8b9080bf00b4457804f00ca00b419080d70656017c447405d833e0cbc19a89f901f204e438a87170e46270c3b0805c810b18444bf405f833e00b4498883b12be322c56a897d12a2133427b8ae10f761ec43b3872713862f9c02ec34b06f1013e45c8065010a01942518065037a0dcc3af89c3009e06e44ca404f805a0dcc3b087170ebe270c3ae8753137a23cc29b805d00be013c4c68b01058e3682027c8f3093e0c8406b82c7009e0c4c09a81650d31013e1758217128a213c163871d06260c44177815503aa0a3433d8cdb03ea013c3a041bd91e606f40324085805a260c168820306560b9444c80c901ea038c0cf87ed0456295c1fd8cb101f20cbc0fb804b010a04d202fc899064a017c06b41c7876a16520dec3311b4105ee1988d8e80cb227446b806502522b543618af502f5062635786b507f60b446a3877482f721f446988d1118e05d63088c6882531a0c46b40b5816a071a08dc5e119fa046a070c6651681019646b80e1005a0d9444e812911a618441b2802d01c2235c44e812911a6233464588d1035601920acc32f0331019644e82e705a203cc172869703de20043b38b8906e60cbc03241298bc20b441048c4118a2311411586fc81c322f446b80e1035600b409488cd06460dcc06b875d0ebe0b1c4de89c30e3a2c04469812b81e62bd440d88b108e629ec24c8503076e0ed4344883105aa0b5c1c7412986623532070c8d71916234202fc02d130623cc4ca8331058e141c1b9875d137a03cc5808cc9092d017607c8103131a332451b404d915a1652020c6b3061d00ce23c852f096500b60108033005a268c18588bb00822bd44ce40418066008401689a3061622ec56a895d066e0b443be402d806600840268021006601044cb81ab005a0dcc3af89c313460084019899706ca13bc365869f15fe1a02020c03300420104026c8bb056203844c789a3129225dc01689690eba1d7c3b089c30e2e1cdc6b984f919b61da4204804d11ea05642e8812a809b1db44de84bf005a040c072804d1a320f12020c0330042268c070898f097e14dc4a4897710a6017c02088f5142e2b544d089eb12ba0f0402e8c6313390176019802112ba17144d1812100ba08242f0821718a20324094875d0ebe27043c689d30b4504a60198021005a0dcc0cf81bc808300cc01680210082165a070c0330042268c4a4897710a6))) (q (q (ReplayFast.packedGroup 6 0x7564d08021124505260a4887515aa256412082d1109a0eb40ba82af112d03ee07d892303370c9c46a40fb916e03ec43a830b0042268402088970562284207dc2d101de0b9407d810b033506c6491802d10ea07540ee88b7133213bc168894110960ac430885cd0d3e0e043fa88010ff61ff4227845508b6114c3ac873d0f821c2c4ac864f036207bc17180fb19ee182c13c8d6101f20e5c32b898b1a0a12ec0258a91051608820eec99909de2b544ac81db898e0e742e586110be5075657a802d10ea22dc15881b101f6084c100810b0fc1066e0cd88d483931d841bc41b185a20b940d88897019203bc4c081a50f0e20045538767131606e61ba832f1595068e16d822b034634a20d8c0f301ce26040168874833708340fe87e0832f0c4c4ef8696831b22dc43a818b825a00720c4c5df18e5060e4568c08809b19ac23b804d072505c630885cb0b0105b62b78ac2821b0edc109810d0b290286440888c800b04bc24c8005014105ae1d883a91569056e3358579020d04ae316821d0b49015602a81238566094208fc345046103fe30d861916f903ee1688bac81cb0cac44140d18b922bba067c05d00e2218203bc1030eb2039458e8d25095901ce068888280e31efc62788a280cb1a3c0ad405f85ae0b543f4405d80e2017c48d80ef00e6248403286850d0629ec23985050aa6126402e83f3089501ce02f8d9f123501960388c8b124e01dc46e805f123603bc415871d0c221fd43fd89c10f821a0c34285bd00ca248c2b186d9169a2cbc45140658afa03bc50b8b8d00e60e5c67b81ef01d20b94032866f1a6d01ce0778b19093a12642a9847700ba052c014811f00e501de0388c8b124e017c48d80ef105620a448b891105a2358462881490b1a24740f788a312422e2407d8923122a0fc40918bfd05f60cbc2ad407180be246c077882b1052245c488891f00ee1a142c685bd1242184434b87f50ff61ffc3ac87c10f6e01c402082d11ac231440a48883123a07bc45184f715be33dc2c1860b1246195c32e8b8d122a11540cd8a5307360e0428b815880e3017c48d80ef00e203fc337847705ca019401480ce81ff20ac02f891b0b1a248430886970ff61f0434285bd01de12645a683970ac633dc49181ef171a03a409780a180560192038c05f123603bc34285bd10561634490861100e2237434b87fb0f821fd44de891f14f611cc2728499169a0e5c32f856319ee248c50b8b8d114624540978455198a0e0407c824704860bc2038c657089a11cc5a6405f80be13ec647405f80e202845cf8a35079a24546458927124618ac57a88a30d0a16f433986990fea1fec4e089ff0f1e1a9c28780ff00be247425e83c10256169202fc82b16b22d242588aeb11ba119c02f82e5043e03242d283d3091103fe0508c8b124e01c45cf89230c5619cc34c87f513fe1a9c35481810ffa1c2c3fd878f15ea228c34285bd1052245c48888c117c22de43298321041e182430a860d056623dc0b5815916aa0d141cb8a87123a062c46e40a180e2247c27780ff122a131c0508b9f079a1154460820f0656220c4ed87ff0f6e150c28784b115d6119c69f82e48143247c07f8915098e13bc0388829122e244448e84690d0a16f42f085d31146248c4ba8455078213a4372815d0a2e0e5c1cc80a10c122304107816b81d230242ca87e90cda18ca050c455070202842b4815882bb30d41f1415985660aac50d40ff946a01c641489171222248403883d115aa2e3445189230b86158c07d891f09de03fc30886970fea1fec3a989c10f820bcc56f858117d223040f783a306420cac33188f7110605643f282c5058e0b3c17288dd0dba03243b88aa70786247468885a282b320ac41489171222115c4ba8a71065e1c3404d826c81ff249c3398d9481f72e344918c8b124e19cc5c48c790c561c74121894a80e3248448a80fb00e2322c493839d1052244434285bd13f6184438e81ef0fea1fec1728c5101d21d4c4ff87c1058a0b4c16a8d0f11ba1fa42c08c2f11ee0d1400b8567068e0c4418988c106561d040aa888280e3245448f8071124620a448b8911142e11fc451407780ee327468782d11ac103ee0738883019224841ce84fb0d0a16f434c86110afd034627d8b1b01a2132427d848b03421a64400872702d2007c61a87b10a961fec5d4806f084624943e0865d034213243d889d50a1e13ec2a587150f9603444148917122203ec07c813707ba24545c68a3515aa248c67d89211146198c3088be881f7247423384b280b7171c3ae8761137a270439b8d1905da342c111805b01fe03ec16486d282730b1c3ab874d05da0c4410b8248817b189405e412b92460f0433c821f11ba085c16882ff01f22cfc12289210f321e34234848501922e9c628411d804226140168878822f05540b940318062038c067c7e903fa2302063c50f09ad02ee4e089ff15522bcc5c58bcf042e0efc197850f165102d656a812e813f00ac11f406599de0532029c04514d50106079804100a6127202fc213013d014e1688b3301e60b940208053040216240db84770175014e07982d105ca00d419583231666010453d80c7044e0eec207842d00be02d40b5821500ca003c0298183023a0d740d840c79aa203cc16882e5006a0cac56a821507520b4459980f305ca003c02981dd019e0d7c38682ff08e6) (ReplayFast.packedGroup 6 0x464028805a83c70b1c198837683c3000c006800b00922144027879f007e072c01387cf018a00543f781d10f560c243dc86c50fd20ac430887968397002c001800d10a2031401f87b9187a07d2027c003001a002c02782150fd1015602480451411013e00680030016031400a84550f5607dc01f81d10092011418282b100a60de43b087630e6e1c2c68986550be21844027821f16f201540e584c114121f9a0e5c05306f21d943db800d0006002c0628015009220bc01c8ccf09e6336428789e104421f9a029c00d0006002c0628015008601140c981a503561f7c52587ee807f000c006800b0f56031400a81d10122023c0438043008a28bc0f180530f3e131c0e587e9060a00b43f784ef056200fc3f3846903c2051c0c98cce83c300340058003018a005427787e9005a1fbc26380c9090a1e3c3d9818d01ce1f7a01fc00d0016000c3f480c5002a13bc01087b903a200fc0248047008a00cc20e832511f2078406b41cb818a21440478049001a000c022800b0d8a1ee4082800d0006002c062801509de131c234853d0f26013a082c50d0fcd014e04380c510a200fc02480430006072c23285df0209013e4248053009d05262cc8148830b16640c240a38b32028a0b6c16d009d02de05b804e813f166404f41d98b3207621afc599082501662cc8058826704cc027435d95d2013a1adc599143d0d66450804e837706ec027434d8de2013a1a5c599129d0cf6534804e864b15d4027431b8b32115a18cc7f1009d0b06160804e852b0a54027429d8b320a72187c59919f50bf649b804e85f3285c02742ef971a013a175c739009d0b36616804e85872e7c02742af98ba013a152c72d009d0a8e2ea804e85272e84027428d9226013a145cb8f009d0a2659a804e84f72ac402742799352013a116c22d009d08de11b804e84ef0f24027426f8aee013a119c233009d09b62cc85ea84cb174c02742598bae013a129c5db009d09262ee804e848b1764027423f8b6a013a11ec5b7009d08ee2cc857a847315bc02742318b320f3a114c5990bcd089e2cc83cc844716642f6421b9426013a029c8510092011c35b403f90a20034001800b00a6206c0628015007e1fa40ee8813012e176c2f085e5009e212441a861103ea0db43f941f5811e021c021804514da337204bc091010e011c021809683bb0034001800b00421ee442881d105ce13b400e41cb810e01240218003075500fe00180c500a6206c42880870092010c01f821b106901de6218850807f03140e5884100a6206c428800d0006002c00a8411098211540fa803f04461b140968ca503ba212402783c10b96214465288490c22077402781d10cfa011c02180770f7a1f6456f81ef19961952111c8510122012402388550c7a14f411141f580a6206c208840f10a202440248047042618f40fa8223985a213210dc5e5075507763fb88508397214461e80c5011e0124022850c818b214400680030016072c06287e883972bdc42840c58042322c3dc405390a20034001800b042a1fa401087b9018a322c006800b00061fa40e883050562072c409808f010e010c022805283972144010800d0006002c3dc8411081e0744048808f010e01240218045005a28bc1d483f907fa2824217845f0bb2210424a849d002a14c431d81030986199c06481ab157a1b02062c851010e0244047800d0016000c10a87e9039600b4517883500ae174401087b9056207441828049008a282442087490206131442680c5108a1b0c33f8a131092184455788fb139e1a3410d81190326067c0ee855e8437074433e8021001a000c00587b9065e2f7435d850f0c4616a4327867113e61f62062c4c503a2040c010800d0006002c3dc8091011e021c22a81ab027a046438c8717065e0cc438587b311f61a3406241cb801a000c00582150fd200843dc8851011e021c02180451026322c029c14f00a62a5c0e54215801a000c00583270f45084e61e885083eb215404780490086003400180450016294400a85330a7a07d20fbc5bd0092011c2e485cf109a326c42441f5896e21020f1c68310a107860068003001632d20efc20f0ae235020eec6fd0fbd0756308864c83a3208c00181d7166506c6009827a833705543a0418d834a07da07dc0611621013e0e8819b124603ec426899f004226840d8804f01de322c34289930b1a266438e87ff0f6e075456a8cfd165e25640c6840b0962125c22a81510a1e13940c9854683ab242c4cf804f109a06c40cd89230b1a266438e88010ece03ec478833103bd06360778ad5165e0012027c90b0336248c0d880211342267c07d88f106620b1c43a818d060e07544c9804f13162c044de875d12d1013e361804e83ab235407d88f10336248c43a830712160cc4600875f13860cac3c38896836326040d8899f0336248c01089a11916264c07d88f112160cc434b88010ece07540ee81df916e35dc4b441d59302328c0d8890b0336248c4cf8021134200b443a8c8b13261a5c3ff87b709de03ec47881a502f62a3c6c48d77054e256410488fc8363267c0cd892300422684645899301f623c44858331058e25bc4a0884b09de1a643fa87530626328c0d2815702a60d34547404d88ea124402640fb81f6267a0a4c2d1001e042c5d240fb81f6264c57b8c8b03a903ee07d8981033606c207dc14901f5)) (q (ReplayFast.packedGroup 6 0x21a4084896b0d0a16f420a403b807625cc56a88ab051a0eb44b585c306cd0eb651a8972851b0bbc4b9403b92e6032c20384050806020c040807f15aa22ac1d9803b075a245c010830b12ee0ac4508888b01e6010453d88e50a0619ec122828c876719e417743ad92e630f44bb867305dd032e1af83ac816f11cc05b823901950d7e4b9837706d60d7a1d6c68312e50d9e2228441087e0d9a1a7c679088611041a74369870e2d62146c27708e60a340b5849884a70da4129412b8b8e04aa0c5c12103150eae29b86ca875314dc364439b8a6e142a00ac55d00290e662ac80148387070c00a43958a0200520e2c1c500290e4e2aa8014871f118400a438d8a9e00521c4c52b00290e1e2948014870b153400a437f8a0a00521bec50700290dde363801486d71b0c00a436186c2005422184450ee61ddc4ff87b30d4e0dac38743718882251a1b6c361002a1d644f387af10121c3c28c836b835625dc362891686d31114220843f0b7a17844b583678c22158c3e4436192e61b0c363835f92ee008448b43518886110421f80570b920fa43b9834f8eb22704253865d088211142cf4133868a04ca09cc34502710cee3048292856f0af415b8044867306d411787a5148d0c961ce84890cba05c216cc27719ad09a60338d28802b00544ca42518bc62afa0e4c1cb092d07060e08c26828f0b445238437036a013c58f8146815302a402141af85b2069a065c3d9076902961b28a0f1949028608780a08097297417c4015835e21c400a82d5009625f407782e503fa2342025c04b05de0054003847d014a264410082fc814b012c0d7887105de255400a82d50c220e742e586970ff61e3c3e08ad30b0207bc32e82e50192039c1348488809706bc438801505aa003c02588b317460b94077897d01ce224c27d8af512fa264456a861114ba2552025c01505aa06bc438804b12fa03bc17281ef04022e244c8404b94aa247c01089970482005468081af10e20b54065820105ca039c44984fb0192171c0e786990fea20044de87670e7a1a142ef8955044e2dbc4c3804311da25e410f8305059a2fcc19c8379014a094419d81930096229c0a782cb1695032e52a80cb07a226442b180150c22171c12082d5039e06bc43888431272259c48f8d010d2e1fd440087fb0ffa270439387c10e160bcc56f85810c9e07bc1d188d1183a189431682e50cc60c8427d80c900360c9447681c9059e05544eb8197155625b20e4c6d5136a356c0ab816681972644308895518c22b6200ac1af10e2072407480150c660b4c00d80eb18a223b40658991021225f457a88b305860c964688c1d064e13ec47c891e819729540d781c910e203a400a80eb18a218cc16282d3003613fc449871d0ff61f0440087670fea1d4c30888ed002e210c49c891f0196065c1888155059a22cc17c8adf0607074c00042cd860a25a20e4cd7d059a0bbc4aa81c913220b8c0f7801513f625f423b8d5e859b07244c8829b83de2e220e4c57d17dd06be0d7897d005a07220d7c29b035e26440908c3d123e062c45982cd11da01041ff8892859b247c18588d10c22247c1588aaf1b4106be0d7829b932e00840e4ca55123d06be1618c3d123e04840c588b3061634042e382cd0462009c4aa829b06be015c02081af17660722166c473146a089c4f082cd0a5e1a0c16886af0ce2349c2b9845109310b3623989e1001a335c29782d716ae12620c5c241031507ae16881ea854b34840c98a4484cf07a417d421580ce053a109c66f036a07041a7804683ef09bc16d867083eb013c1c241e386fe06cc08241e188b224fa0eec10f0089063e57c87b5128d028e4f08af703ba30f40c7837d0a66028c26c80ef14f507763428cfd1411013623986708007000c026416b800605aa0dbc003036d076e001830283a3000c1d941cb80062cba0ddc003037506d600181b48233000c6a3410980061632082c0031195040e0018b62818b000c41b40a380061f4204cc0030549025e0018c948123000c5f5408f80060e52043c003082d01de0018a4e80b7000c20c405580060e4a029c0030819013e00183508093000c3864047800616ca022c0030131010e5b58682807f08e41328592807b00f4084403980060e4c01687f3004210341c7841716c6126437e850b0f72000c20684170832322c4a1400d8f3a12d2005c4ef03b5000e0058003001a214401c8241007e1fbc0ee87e9009230f43dc403f8072214400680030016011c2f2879f0bc21f3c01f80c5002a02440478087008601140a7819300921ee410981f50e2228ba024c00d0006002c01c8851008e17943cf803f018a00540478049008a1a8429e8104808f00340058003009e00e4023804304ce0aec3d1404f812e00e201fc03910a20244024804704a60b3411e85fd0c7a01dc04b4039818a2144043804900860034001800b009e1e7c01c8245075500e6001800d00161eac0e8821f007200fc428804f0f3e01543f380c5002a012402180451452009c3e687ce80732144006800300161ee401c8c3d0fd100e6005800d0006013c3cf803f10a21ee40f082eb0092072c01380550f5603140e8808f00a60ac40f189cf00722f7429884df014500e6005800d0006013c3cf803f10a2078406280150f560ac402981d105d6087c02a87e703961fbc2618103061219f4417803913fa) (ReplayFast.packedGroup 6 0x2d652381b5029e01b412b8067009e0c0204cc53d130901b604c80b5029e031404c806d00ce096c0fa40b5818a08bc03680b4818b01b4088810506f606ca05ac10f05ee1b440224099818a0ce2036c123045e08ac092806d0d8a354a036c123045608bc092843d024608ac117812500da0ddc6a9406d8246085c115822f024a0b440da80b501b2145402d853d179e0ea44058af50e12026403688fd0276041206cc05b131a0364362837715ea22444c7898909ee2a1205ac113042a02d2092c1b5038207740a5412385a2078c1308067009e0c040a182e4823725fc447861109ee1a7a04cc9571552257202dc2330376016c13080670131016e119809901160b441ae814703f2081c55b835300b6023c31e831881330b4404c411184c20ce403381f481ab05ac113405588ee0152062c2b90369028610582508127038c07a805280fb03541d281250b0901e60f9824e805700ac43c819f018900ae08d80051176064c03c868505aa07f4190832b05ca243c44d802b019203bc158898513b620043fd87670f1e001c0a7807d022623d419882cc80fb16f44c78b6f08d225742448a35048a0e5c4ce823107f218442278b06800f0c84487832b113601e416a81fd05ca03bc4c289db10021d9c0038685000a22ec1b2814302220b3447a89f906b22aec150829d06c602240508191012628d41fa8399136601f45a74111865e0cc459340798642243c00288bb087a052c0a880790f72042c07488f5041e0cc44ce8111059901e6190890f000a22ec158820d00c6314403c88f5133a0c140e6411b834a0316195889a805713940c9832b1136067c27d8879130a03bc4ee8497093a0544337802b19ce0b92052c265047208fa028c0510245028e33782d70019001657380a3000a21e4052802d130a0d9462880f501c600e406281fb1339031605180a5000a21e4016898518a203d4071803906ca268c17c8ad51606158c113895d0d0611cc25883ab070a33341cb825d02e102d60278b430189028e05180a59612249a051c00510f20cdc05280a3130a23d44d1811b131e165c057c331058e1bb2052c0a3130a001443c80a5113603cc194892703560df40e440a5815e001443c819f034202d449340a3800a21e401680a30992268c50786828147001443c802d124e028c4ce83291136268c0528ad5189a2572051c0a3073a257456a89a28147028c44d8005186621e205ac3771345028e0028879005a0ca44934005800a268a025c38f19110016002898507e2267456a895d11b20cac44d84fb0c22012a002c3f101de072c0028207016a268a002c00505f2268a002c3f101de0b940e580e905aa1ee454c806118a2089c00289a30d06020405183aa800b125c0028151071a2baa1f8caf51345051e06d810b028d0fa61e087f50ff61d643bb878f167e12040ac80f91a7505fe34584db02fd0f9e31589c1163a2ae44f685a4851f0a3c1af43e585a2299a1f1c43b0c510f3e0aa8157079d0a8e10782a2833b0cd40ce43e1858e0cc41828af112d10f7e3798a1d0c4a00ea050c08901410f760778d3887130dfc1ca87c4859701e41b282c987561a0a03cc95d06ca0b0c113807911ea07ac0eb8af5058605240f587b9040204244c282e50192039c44d84fb13b61fec3c78159131e2adc5658b59046a0e24243836280f32bd445d82b10212261434285bd058625244298305043e01e4166875d0ebe1d844de89c30e6e2acc27c8d7319b62fcc16482cb079d01e6198859680330064212807887b71d9428787b70a8d0f4e01082b1003a23620acc469097a121201dc03b02b1033601d80cc879f00ec4da43cd8076198a1e4c03b183d0f1e01d89b8878b00ec38243c3807611fa1dec03b14350ece01d8bde86e300ec3b4436d807610221b3c03b0dbd0d8601d870286bf00ec37f435180761b6a1a7c03b16250a3601d8b0e84fb0e3c1fc425381ce0cac09341d589be09f2093c85b005a2302065c3870961020e1048a32807700ec4b9407f841203a201dc03b06be1a0a01dc07f129a00ec4af84ef098e327c60b407f8d0a00ec4af868306be13bc2de85df12d618445038bfa807700ec4a6897301960a3403f89630982020c43481d50d020d84093825306e222aa129c97305f22bd42e0896a824f110c220828d019600ec4a6807f12c613044b9808310d20754340836d095a0d8421f83e900ae049c455870f05f20d3c3d741d5810621a4065803b129a01fc4b184c1051a25cc2228441087e16f412988ab00ae0d441f482650eee25ac3ee81d48107032c01d894d00fe258c260828d12e6110c220843f01de1a1408485bd0102119c3cd89710dc9020607780051abe314203fc28d007625344b980cb080e10142018083010201fc2398367099a21a407786830d0a042453d8499025e357c129802b18a218cc455815111ca0b4c0b7838311fe221448b83ad860a05ea1b3c97308e600ec4a680cb088210fc1b380ef0d0a29ec24c85bd09ca0e5c6688c1686cf25cc146886906ce22ac129868486cf25cc146803b129a015c659803b129a25cc220843f07d20d84341428d807625344b980cb080e10142018083010201fc1468c15021221a426682c312e6032c20384050806020c040807f088619ec33988e512ee010461e88850ed6245a146c03b129a111421f8446807725cc222843f0076)))) (q (q (q (ReplayFast.packedGroup 6 0x1ae38e8b610fe9010616d8aa2806b235c01a8099025202b436288c100d622740208acd11a5010601a812911ae02b436280b110fa2304035889d00820cdc1e98099035622f451a88c70ba2015c68f8323117e0f8419882930c1231da058c0350252235c05686c51182010419b83d314220262056c12901320eac60d80ad006a02640d084f711ae236402088bd0fea1ffc4e087b715f2231c56a82ef146a227436c88d2815b1e1c04c40418252026401a8121015a049c1d588cd008202c446980ad1182026401a806b113a2e743b287b70356235c57c80dc816302b4460803500d62274185812917fa048409388cd013206ac1d5861118e2010602084f710f902b619488d70162233409486c511b2026401a887d09ee068406288c7099a11540ba8af918d2234c3d787b30c1227fc3bb80ad05f2099419e889d072e174464b40ad8252235c36288d9013202b41138cc1179d031646b868515aa0bbc2de85df113a18ac4698bdb1712090c54240b18252235c36288d9013213bc0be8699119e1fd43ff87b70162231c51a82ef0176234a058c0990b3a00d204cc8d7018a235c460802100b62362033c62518c900d646b812900ce04a405888cd10b6026444e88d7006a036446982c311821b1446c84ef11862074339862b020a18543068a35118e131c22a8a21197e32f461a87da820b1a543fe870b18b2037651a88c681b304a446b803511821b1446c885b016223342778099113a184400585cd0d2a231c3fa87fb0ffa27043e0870b05de18ac5548adf0486193a01ac85b11ae036445e812906ca0eac04c889d056202c446684ef01ba231c2e8800b098e115446980a9119e11a41c08609020a0d2c01a410584ca0a2c19e879116c9037642d82b1146a234c34285cd048a158c06e88cf08d212ec076c61109de0e7c34f80c915190376342824500860d6c52284a9032620043b38a7314e1036606e88d310b6026444e830511ae0ac405888cd09de0b0c51a83e1118e035c26380d9199d037642d8099113a0c1415880b1119a13bc3088aaf01ae31c406cc1a50905030e0d28d88806b02c446684c708aa13bc1e0885b013222744608bfd02ba0e0406183970c120c1445e81eb02921e8c01a8c088187131c22a84ef199e064c1f48698816304a446b868511ae216c058810911a502c605885bd01de18442b18b4d0cde0a6c17240b191ae02c446c8c3d013222745fe836b058609144698d03118d02c646b8099113a207401088c106ee0c7c60d8383117e13dc34285bd0212234c38e87ff0f6e02c417788c707ba0a1c23988ce81631c743fe870b0fea27fc4e086110c5619cc2b18c7918b230dc1a482b30789026646b8099016217942f088c711a6030c46c868306d6002c46685630e3a2e243fd81ef0f8205c41cb8cea8187026446b80b10bc2234c2f28cfd0b7a008446080c50c5619cc46384551ab2184400588cd198231aa058c68511ad02b63628d5911b1026617c88d680cf0dac1bb806680d7235c010818b11b1019e46c80211181018e4d3871c809f2d1c5bf85af0a4100a62e283c107ce037200ac029009e0054007887711722494010802d1346260c16880411882019c0d7806300d631445db835508e60cb404c8b450ae62da41a083d903610266114826280d7019c03189251172003c43b802d130608245fc82e3040e11dc09740679172003c43b892505a200b44c1822b06aa0b9410188b9001e21dc492802d130600844d18041002a08245fc8477065a29dc53780c3030a0c72031c8b9001e21dc492802113460b44620802d1306010402781af19620114035826104060cb2027c8b9009e0aec46b404f801e21dc45c8925005a260c027822b04aa0d54628404f91720b44658804e802b003c45c823300520b446588015009f0adc46b4015924a00844d182d106ba0124119801512b6092459c401590ee249401689830042268c168835d009208cc0d3804111320cb4101820504f60984628899b015a02c40718bb702ea1fb4239838703ee1ac400a4029864e235a007c8d71172003c02788b90052249401089a305ba34a40338d6c801f00a4492802113460b6c134800f05b608ac53e8d28806b07ac10782010f45001e45d80ed130a001c04c899d12ba0e742e782d111b20cac44d84fb13b61fec3c787c119ee30a4192400781120b441b28683006a044c5388007156d00d617781490d06022445d82d106ca00d44fc82ff000f0a8400380d9008900d634182d106ca04143dc843d00c618cc01a81511a0a0eac1c94105856202644ce82ef0b860b4457682e5028601b4308839706ae2c1a076c09905a203bc6b08c51016a042c08280ed02a2018c67240ed85a2026434180ef1ac2314405a810b020a0d9457681450f7206dc0768d0502de297a082c08111b2199c10681fd012103661d581c2816b0b44698408987ca00844d182d10112043c293800786ca1a0c0a788d90756001a04cca350595013e02787ec80db16fc2b186110771016e1b58682809f03ac174404780c21e12014c0d915aa00a40368147135900a60148113016900a605a83d100da07bc02d8029020a0714109814101b22bd43418d5f0d8a011c4bd800b1311011e02382990131011e29e899c805301b4014806704be013c3428a63008d041603682e302a1036603680b5021605da062c3770d05) (ReplayFast.packedGroup 6 0x35144f0850f0f421fd466d85c713c2143c3d087f50ce618ac5e7880b0e1216840d4865d0cbe13f44048807141203e402b80c1054e091c0b88075004a0f3c371834e805319cc26280288183015c2e3862b0ce628244f080f90182143c04d8a05179e1e8430a880f10161c4c3ec87f50eae1c2432985a10b4a197c1ea8699035204dc0b18371032a0c4c1478316808f0c145324035808e00d2015c02b0069063e1088034831b0adc01a4003800600d20a6c14d006906260de803482cb059401a4185915a00d20c1c34100690606139803482ff0a0c01a417d84fe00d20bbc281006905ce30c803482e30a1401a416f83fa00d20b6c2bd00690576101803482a30cac01a414f82f602b20a6c57904e9052e3128b6c828f0cc453f413f830600d2092c1df0069033622a8611141502762e782b108aa18441c0401b813a218415880cd003621b2066c1a50449006e43081a505620de43af89c3006a13dc34f86090eca1edc3b1870b0ec21cdc0108879017e0494066886700361172066c3d1098211542e88cbd10de151c311850f13c2089c06641258cfe177c2f0821b10ce216411384c108aa0ac4437837907b6278205fc86109ee06943c388010ff61ff43ff87670f821c2c3db89d5031a13d443380bf06f20ac456a8858817f219c430847d004221e44088863025a24ec34282ef10b221742de85df056221cc1ba856315be1844197818103e207cc1cf8581143a27e40b980c909aa134c07c83d7059e02fa04ecaf510b100660d08ac10dd21edc09f816902ce15142a5809d0032109426a8124828b26740108920827b0a8c01a413b83fe00d208fc20f006903fe30d803481fb006c01a40e5805a21ca047c26f011d01e6106803480a3087c2e6830900f201443088be9051a0aac316864e81bb0c9c01a40ad81ae014e19080348093133418581ab0275006e0248053015a006a06cc9c717e902b627289c71739006e1958053027a0124190801b09ca02b408480b110ba31440c3848f00820d046a140b186620f8419d811e815b006c15880ad10e622540778c5111de0c1450840ad8562008427286110b9a1c741c08c650fea20043fd845308b61d4c3b387270f822fa419f80b101ba0a5c19a80ad01b2007e0d28b1919d603244088169003e1b5a056c33f0bea160432f80ad0fa61f5c39f837106ce09c440a8157062d03761588375034a0366675885681630cfc3118397086617d42c0839b0cbe133c26e84d906e21b043e9832f015a0a44188407791de255c198862080a701dc52480528147007442c4053827a0124190801b00ee206445284e510f606940518859021203bc3428ceb116a207c0748c5105ca16f4246871d113e0b1416a8b4d0fea0cc454780530ace15943a9819706220ab400b819a8147206445283210036139400e833718a2032407a80e30926123c3d58685039e024c45a80410d16060a049c1a502ea1c74160880100da2e243938023000205540b34077827a0124190801b064e13940c5832b00ee04b457a8857010f069456a886710e6051430884c102f60664437885d065e11cc06e407795aa042417c80ef19d6089c0e5843301020e6c29789e080930c9c02e88610642006c02488a301ca2b5448a817515ea2482024c32707560174430813d09ca012449080770126136428188830342028c3048c69122a02c40c485df01c629642b9808681470174430829301b22454113818f13c20f0448e4093864e01dc07f829301b2028c1958c5107360d0404940d98312038c0e840a391ba01744308915044e1d2448e80a316ae03f203bc47501fe2402024c13d009219bc24782e480930c9c30884e50d2a200437587f5138217341d5805d10c22444414813d0656220c0d08175122a051c05884dd0092052c5a684990ac2158c4f2824501b20b5416b83ef00ed052e46e8861189e03240718ca9010e247416a828902fe0efc5c340498c22173434a87fb0f822fa4400872705a2314433882ef019204642b08267171205a42c0804903e610a437c414780ba21844418175122a068430885cd09ca1a543fd87c117d22004393882908fa0e6c0a3841f18a20bbc06485631712059c2c081f3022d051e46e805d10c2313c30884e50d2a1ff438588010e4e1bac3fa89c10b9a24444148883073606840ba841f0866245424c80c901c632a40b38c47123a055c1ef8277001904f610781fd041a0cac17182df00a611dc09e839b086612620a2c14110ae219c0d286e10d3104f602984770836137409e414180ba218209ec671047604be177812e82770ac4667412b9972227a094c1ab060e02bc0bd889080a7014c043839a820315ac10c81be81fb11cc60840cd814a092c14940bd993e150a05cc5110a2e19e41e085c508aa02e46898b790c4a08840d687b5164102e62e287d90fba27043bb80bd06e204ac590835e807b0ef40d584cd00ae173c30783a710021fec37587c108e204f46178cc317d202e41d0803d00ae17240f881f3078e033410e83e2819b03f436a810106a20aa4066412780ae172c2658b5103c20faa092c6fb06d9048e02482fa823f1a7c4e282cc8223348413e410f8ac60e741d183cc820b11cc08f40dd85a20fec0c3877481b319c40f3823c818b052c674814c802b005447940b187622802056c581185e158c31a4083810605b204ccd211489)) (q (ReplayFast.packedGroup 6 0xfc2398a7b199a19c466b868901a9007601980a3006208c402080270066028c06b8365004a007401e84f701b2006c02488e2807b00f406b4011823e071a004c011001200e201fc68b13c900f601980a3003a363400e892d17ea02540ce8be51042237c475885d11de238c261812b0b860f0425784e900790036006868280670d9449d8102803b222402c8856801b1994018802501fa00fc07180ef02320074666800d04ce1a1435a89e107da089a006c66b001a089c0ad852f006627d4053401d8cca00c401280fd007e04640f4857301de03cc3358495072e0072020c0d707c2010200ec025176e014c06b801d00da21ca00ec337003a04a4020403f8cd6125a018c03105a20bbc01f804d00f205bc02a82e31abd0136168805d18a203d4071808f007208dc1a682fb009a1ac4341403f823e00fa018c025006203f4341405b856202aa018c0ad00ea00c433781da807300e43f7403180ea014402d80ef021229ec02e80310101016e03a802500b6019403c805503b50196032803f847200fa03ac05b004a0b540b7826f00ba00fc032c06510ba01be0bd806b825a24ea032c06500d601ba01fc03f04ca05941da80e113c901be19b801d02be0102035c15f0251019619b801d02be333405b817b0081016e012805b05aa05bc0a8887f00ba215c0d58337003a019402980d7015e22442398ccd05b20e5c05b8acd00ed0196012815105aa05bc02e8857035629ec0298891015e035a02ec0ef05c9016e02d805d01de061a02ecc9900b6317c0a882e513ba01e43ef405b80a2076c0c58337003a19ac23983cb00a60abc06b8265008d01460ed866f0cce015408c8a9a809f03f424b404782a221fc44a82b10399009602d80248083217443f83ff11dd00c603c805480570144178402981ca2482012c683015a0ddc02380310042001445d802b130a03bc0a880e301ea21e4012889b0f7227c401482d50ebe19c44e185730e3a0512015c3770062008400288bb056200ac023847d04a6047444d800709f62a3c66f4031808e03241bb892700ba05044888829006223746468883008211f44ed84fb0fea20043fd89c113fe1c9c3c787c1188e01bc48e86850b7a01940a282c315ea28d40ec8673179e228c48a80f70202132c00b804e80cb0c9405d82ef1229010616883770076009407180f500520244338804103ee07a40a2806b176d00c61bb892700ba011c1738677028e033c03280750076038c07a80310fd21c7416a81450ae604e44078b8b058501d64ed8253110501961bb82e7019e051c16389270cee05043fa87fb137a27fc3bb8a8b16020d0c17686a9068e2e2c07c891d042e188c13c80a5122a01d417c81451236228c1ce8126808f0ddc0608125008e249c02e88dd068a01ec0ae806480f70ddc023807b03de047c03c816f020a051203dc377008e249c060812511ba0d1402e806585ca19bc0a880d11106246c4ed84fb0fea01ec0324047824a0ddc010802b000a22ec66f82b107c2011c3af89c30e3a0b0c0a2412586ee062462881ef023e01e40b78145020a0084003811d17120154097410586ee0492060c377020a062462881ef023e01e40b781450182049602e88a306ee173438e87fb0f8233dc1cb8b8905de24544fd803b00aa1262060c021000e0302082c377019e008466f8305000a22ea081c64510b903466288497070a13941bb806513c212cc07c80d10e3a1a7c0a28609146a089c14940d186ee1fd440089bd0ece03444938a8b11b90346010802b06e60cc466f4075924e041446e406586ee314403a89270282247446e82c7068a2c043a287471386202438e869f17160cec0a240298cde00a4032805500f20b92032c66f02de0b92014c47308ea19bc0a88377023212440b7813f028a014c06b80650052008400280c190f20c2c45d402988e619bc493814100e22c0c1a6802911450196308866f00ca1a5c5db87f510020d3410b89c10ece2aa4507887911362c0c4f888ba80cb2cac0b783770d2e20040328075804200ac43c898f015e337a032c66f0cd6249c09c88dc80c706142c8405782de06da01dc11d123500963338025113600145078879130a22ec4f8875f0ec2270c39b871d133a047c161803b092a04941c4403b941e001445d82b10616199c332837700ca0ebc1db890f12ba0f840688cdf042e314414f84930205009633386690cca0ddc01088830282246c01282f911460b0c0a286110b9a00ec272839506fe1a545be88010ff61a3c30287c101ae015c24c803101c603d43f481ed046e23746878c4f0271015e3348397092630942c3403b828a008417c88a30282199c3348665092e076c24a84490062015c01d8411029a1a3c1dd823701ae091446e8c4f02661fd438e4057881e0bbc1dd403b80a61a4a012c3770042199c01d88a3004a17ec02b8b7d0c3a137424a858b0d09015e21a8439092900ee010866715aa245457a81450e3a1cec3fa8b611239009601081410cd200940a2802911ba313c4f780ac805324345c4824300c500960108829122205043348665023e1654544818f072e0194113891501ae025c02b80c901c61fa401289ef11ba0a7c0148217123a28244f080f90a1e07543d083b50e261ccc3fa85ef026a034427e8195035200ea012c1cf00ae035c1208021105224443328c4f053e085c0f282350052) (ReplayFast.packedGroup 6 0x9438e87fd0e161844005801d01922a9c34285bd152a13bc40087270ece1fd44e081cf01ce0f34076854106ea1b5c1978acb112100ae012800b09de007407380c9007a20cc44482f30053069436b40078042001c47a4027815a00a400e800d004a03740a08027005621b4129806f10ad00ae01480dd0282003401582e7003a009407380db00661fcc0b7804715aa0bbc02888ae808f223c27b82c712a2011c45780b1013a25fa023c88f09ee069402387b113862bd408d404792a2115457085471a46143c3428af505f233f44bf867b0ac612c423387e48067007406d80e7005203740a083310056009427784a910021ffc3b387b7059a00cc3ef87ab01862b543cf4033805203740a08331004a12a44008767059a073c0268331004a12a44008767059a0b1c3fa875306260c444e087fb003a039c0058047125220cc44488a905f205545c4806d074a0002015c029003a003401280f101d6215c43689db10021d9c015803181ba0502015c11d00d62fd2014c02b003a015401480f105ce0034019803112fd00ce006801d00aa00a4078888f05ce00cc012405585ce0074006802501be00ac447803112fe00ce06e81a10242246c01d8c830316028c27b805a80630484006802501ba014c48d803b1906035c0c58033014500ae016802501ba0042014c121003a00340a880f6803b0374014801f003a01540188241005623bc628807902de1f3c0a4810b05de031202ac031003e0034012811f00a628d40a88c5101ae0b0c02883e1009f21fc02788e280a30f844744029803a0034014811f00a100a6014897e80a3014c06b8c510062007c006802502a200ce1208033003600b4474817b111d006e00d88568063007c018801d009b05440128051116a225456a84f1034a276c026895680a3009451a8af515ae22a4027c4ef034a276c026c4c70dc100c600e800d12fe2bd4457401d803e008400680250afa007441d8085006222bc0ae805302a2062417280d7111e046c47482c515aa0cc40d284f70ffe065c4a88a8f0f6e054c0ab80cd06de11541568361098223142a34031801a0ac42be8085006223a4182803f955e02b2018c00d004a2c34628888f03de13dc04e804d12a1007600f8031007e007401284ef009e237c410802111ea014c0a880d710fe12a41e181a50fea20043ff88e313821d9c34282ef009a16f40f781f103e60ac4308806d05ca019c6328b0706ea0e8c08786690c4618b41978335079e2db406386c0809f0094628807902de31440f7824109de013404e879f02160312026cb8905dd007601680251022218c42e8c5103de12a43fd83c30f820074433403f8062007c016803f10ba062442c403f8062009401f803d113e0bbc0a485a718a100fe018802515aa062400588e28063014c00f8031004a035c163833109521fd43fd875313820c4401f80478f8215f456a868505de229440c85bd0ac619ec40f87010b0616040e983a5021d00fe00f802d004a01040058929106600fa020c00b10cd00fe00f80d706620b1c01284a90fea1d4c18887250ff61f04277803102a200f40058889034a054c0aa8157151e0a9c15a82ad06a20d7c01f815d01d20b9416a879e807f005c01a85bd0daa074c1d9403d801622a2018c57d0057014c06b830505ce00940bd8046804f0084012800511760c14029815101ae05ec44d401f801a00940a08019923600460a88072801b009400680dd02a205044418011003224540ba8c691242182408f82e5021a017a00cc00d01ba28d4490871d0ff61f0400c81ef003b2b7c1774019801a0374012805301ae004400c8a3512421c743fe870b0ff61f04400873d0fea26f456a88a31222050462880cf11ba0b1c00e80fd05d60c6c10f802a803b014c06b80dd001a004462888dd058e033c51a89210e3a1fd44de8141093a28f453d8051193205ac48e844d16e60532008c00d01ba004448a80f501c61fa40e782e3004a054444184f70282068402980d700321a0c34280fd0b7a179400e88a28023003406e80f501c61fa417182e102a2220c0a08019004a05d463489210c1215cc0018b45007e004200ec0c9105211f41e882ef003a2484308871d1712158c40087fb03e61c9c3e0816902ce16042148116803b000c4d2401981ba0b24012400d804a0d94010800d000a22ec029815101ae226c27b801911ea001c43c801d133a0eac0248ac912b900760108005159a22ea00cc025004200141d688ba801b1a0c00682d505ae19bc00c803901ea009407e8c9880330094077804f0d050036012868301fa0034077805d13ba015c24e400d804a054402980d706ca00340c5812d10ae006c5d78086801b009434180fd001a00fc018801908e6009a00cc05301ae00740188365004a0104333804d18a203d400181190922073c00c801f0356130c4c488b11a8a00f402d401f861e215c431887310b22ebc15886110e3a01b41c088010842116c393801e80330d9400e8041009a314407a866702321a140e780030192014c06b8025003202fc42b4019804a00f400c887b114a206404988b480330c2c01281ab00b62e7449e830d0ebe1d944e180190c1a1a7a026c07902de0152020c00d007e009434180fd0062009e3388689004d00f601284f7061a2b3443d4027820e1a1424a83b504d900760068053004a1a0c07e8031003a))) (q (q (ReplayFast.packedGroup 6 0xcc400f833702420b5416b8039005a00243368019072a067c0038d070331007e09082d505ae00e401680090cde112200dc0051335003e0078876802f006c00b894280230dac008401b8d16004200bc6890021003e19b800e80030014000400f80e22492003c02d001204840c780ff02e6001a006c00510ed002600289828003003c479884f128a005c0a880dd00a6003449280d706620b1c1f088b902ba00044cd80090046260c4ed805301ae003c47982c701ba249419887f50ea60c4413587fb0f1e26f40a8800d002e0f8445c815d128a213c000899b0012008c4c184fb072e01fc01380110cf600bc319801b0fda00cc0648217003e0bd2017c05301ae003c47982c701ba249419887f50ea60c4413583130ffe1edc0a8800d002e0f8445c815d128a213c000899b0012008c4c184fb004e0044336866f05aa312c050809f005e256c113858b018605c406582a7131a2a3c0b08b6e804703bc1db8da48013008c07780091305008e4a2884f002e054400680dd124a014c06b800f11e60cc416383e10002266c45c815d05ca19b4625859500c205fc01b4009928a213c00b8151001a0374492805301ae003c4798331058e0f84000899b11720574013801101920b846a985730012164c1ec85e3131a2dbc4ad401f81f215cc0ae848b0912119c250898d07b212d400580d3158a089a000c61100da2e2438e819700461fd40aa87530166000200bc0dd124a003c479801702ba047c45c8d7b1a0e0ac401f4017803e354c00788f302a203a41728053001a1fb4162866f01ae0cc401889831532256c00b82cd0ebe270c38e80971335005e00b884f128a22e401a86110e3a172c0cb87f50ff6055c0aa87530f820c4401d856703a6160a01dc5cb0002161c30583c88063003c4798331002e007c6a9884f128a276c3fa88010ea61d9c3928311059a055445c803112b600d418189fa806b266c12c808302ee03ea018c061049200d4098818c803f003c47982d502de09bc0a8800d00a6035c16382e501ba03bc4928983003a276c3fa88010ea61d9c00f8311117209ac018401f859a007619880ac80270544006400f807a0b4401d8d53001e090400f899b01ba24940448027002200740b780130ae6039c00680ef130613ec06482b113b620043fd87670f1e010453883d9065e018c1ba82a5044501064c6823108d22a9c2448043072e044201ec01f133600ec6a980e7001a03bc4c180db01d603241ac8237022600cc4c6817d16de04f44ad401f81ba007c1688d5701ae00ec0738d5302de0034077898309f6009c49280110112007404d803d13b6003c2e182d11aa600740e1808b01ce00340e780ef1306032442787f50ff627043c787c100fa010410b804307a201a404c838b0462012c244404392b6089c0ac836913190106077898301920b4455b8abb131a08c40a18469011a1224025895a807b15f427d81cf0192003c427894504de08dc14a81ed065e341c13585cd05621c7463287f50ff61d4c3c787c106220c5403e82bf059e055c0a9846e803f00ec6a980ef1306032400f835902262a9c4c6401f81ba003c2e182d10076039c6a9801f07a2355c06b800d01de260c27d81cf0192213c4a28027124a004404481a50952007455387f510021fec04d898d13821c9c3c787c1156e01f410b86d707160e8c244401f807603bc4c1895b003e1e3c3fd80e70f0e003201dcc511aaa042c05a4033989635c45b487ec806308b40f6402b800a2492014c005004f00844924025800a22e200fc0c901ce2b3c006401d808a08d4091401b96be0b9200cc37d0019004e11a818116d1004600289a2801b001444c400b85aa2a8a004c13b027d001e0098008800b1a0c0068025000a001c08e800b01ba004401d400b800a0034003811d0061001e002801d0192003401286c5000e007c005886d04a6215c1eb81a510b20ac42778863102212a440087fd0ffe1d9c393870b0f6e0dd447080c3066a055c4338a3505de21cc187802a80170034012802d035622bc586830b111e13dc024805b12a228d44bf4007801a00940a8800703160062003c12d10da006c4398ad500810016013801d01920034012812101ce03ac06d81d7000e057406e81410042001456a800b009e23a2005cd2902da068c0144007804e007407581d701ce0484064800d004a03740a08007001623a441088df10fe227c27781a50562014c06b84a910021ff43ff87670e4e1c2c3db837511c2030c342833502ae238c2de8a3505de23bc015c6111439002e00e80db01d6039c064800d004a00a40b7800b146a0bf40548d23005620ec498888f115e25444bd84f708aa282c05e8615017100ae2778c35154e1ec44a980c3112100a63f9839100860452005c00d003a039c0648025001625fc45a889509522a9c15881a5100226243b381b88017014c06b801d01ce032400680250c221c7440087fd0ece1c9c385800b107624c444788af034a13dc47082b10b9a02741ba817902ae0e0432789510666052c177400b80a6035c38e87fd0e161fec3e0878f10021c9c30881cf003a039c064802509de1a142de833f057e2a5401582ef00da0e9400582b1103200a443d400b8e3a1fec3c7801d01921f0401284ef154e1a142de82bf0c220cfc400876701ce0e040058815107e06940dc400b80a6035c03683a50ac6) (ReplayFast.packedGroup 2 0x24015801300020c2c27b81ab00b6006a000c0dd00320904000800500290006000802b05ce004443b800f0026067c683801d0331006600c8024802300443414019802600ac00d80010c2200141268876801b00b4004c0010019001e00f84e505a20cdc16980d7000a23cc19889cd05a6035c00282d111e6)) (q (ReplayFast.packedGroup 1 0x3744928007000200a408f82e506aa03d40018183002e002a000c00100420374015400181ba00ac0048001001e0014120801500260c1c0a7400f804a) (ReplayFast.packedGroup 0 0xa00044c180dd001a2492000c0050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2374563 : (runProg 6 (evenMask 217) (s2374563,get4 s2374563 0) p2374563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h56 h58 h60 h61 h62 h64 h90 h92 h94 h108 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2374563 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3879,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u90 Z899 90),(R Z1870 u108 108),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z315 7),Z3964,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u94 Z1117 94),Z2135,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z500,Z4055,Z500,Z500⟩,(R (R Z1392 u92 92) u123 123),Z2356,Z3385⟩,⟨⟨(R u7 Z725 7),Z4135,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1642,(R Z2562 u58 58),Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3905,(R u1 Z43 1),(R u1 Z43 1)⟩,Z932,(R u37 Z1906 37),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨(R u7 Z339 7),Z3983,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1172 71),Z2174,Z3211⟩,⟨⟨Z546,Z4073,Z546,Z546⟩,(R u94 (R u90 Z1531 90) 94),Z2404,Z3449⟩,⟨⟨Z771,Z4161,Z771,Z771⟩,Z1728,Z2616,Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3924,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z970,(R u37 (R u7 Z1971 7) 37),(R u56 Z2862 56)⟩,⟨⟨(R u65 Z415 65),(R Z4002 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1232 u120 120),Z2228,(R Z3263 u123 123)⟩,⟨⟨Z573,Z4093,Z573,Z573⟩,Z1563,Z2453,Z3524⟩,⟨Z801,Z1773,Z2650,Z3778⟩⟩,⟨⟨⟨Z181,Z3945,Z181,Z181⟩,(R Z1017 u92 92),Z2055,(R u57 Z2928 57)⟩,⟨⟨Z473,Z4037,Z473,Z473⟩,(R u94 (R u90 Z1320 90) 94),(R u101 Z2316 101),Z3331⟩,⟨⟨Z653,Z4115,Z653,Z653⟩,Z1600,Z2488,Z3616⟩,⟨(R u65 Z845 65),Z1836,Z2688,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u90 Z905 90),(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨(R u71 Z320 71),Z3968,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1137 7),(R Z2142 u58 58),(R u121 Z3142 121)⟩,⟨⟨Z519,Z4059,Z519,Z519⟩,Z1402,Z2373,Z3403⟩,⟨⟨(R u71 Z742 71),Z4141,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2577,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3909,(R u65 Z64 65),(R u65 Z64 65)⟩,Z943,(R u37 Z1912 37),(R u56 Z2810 56)⟩,⟨⟨Z360,Z3987,Z360,Z360⟩,Z1187,Z2193,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z552,Z4079,Z552,Z552⟩,(R u94 (R u90 Z1538 90) 94),Z2414,Z3469⟩,⟨Z776,Z1749,Z2621,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3928,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z988,(R u101 (R u71 Z1997 71) 101),(R u56 Z2875 56)⟩,⟨⟨Z440,(R Z4006 u22 22),Z440,Z440⟩,(R u57 Z1250 57),Z2236,(R (R Z3311 u120 120) u126 126)⟩,⟨⟨(R Z594 u108 108),Z4101,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1569,(R Z2460 u64 64),Z3577⟩,⟨Z807,Z1799,Z2657,Z3784⟩⟩,⟨⟨⟨Z185,Z3949,Z185,Z185⟩,(R Z1022 u92 92),(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨⟨Z479,Z4041,Z479,Z479⟩,Z1358,(R u62 Z2332 62),Z3337⟩,⟨⟨(R Z678 u30 30),Z4119,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1612,(R u57 Z2499 57),Z3620⟩,⟨(R u65 Z853 65),Z1843,(R Z2695 u120 120),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,Z909,(R u101 Z1892 101),(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨(R u71 Z328 71),Z3972,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1145 7),Z2152,(R u121 Z3150 121)⟩,⟨⟨Z526,Z4065,Z526,Z526⟩,(R (R Z1469 u30 30) u61 61),Z2383,Z3425⟩,⟨⟨(R u71 Z751 71),Z4147,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122),Z3712⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3914,(R u65 Z69 65),(R u65 Z69 65)⟩,Z950,(R u101 Z1934 101),Z2817⟩,⟨⟨(R u71 Z367 71),Z3991,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u56 Z1200 56),(R (R Z2217 u108 108) u123 123),Z3241⟩,⟨⟨Z561,Z4085,Z561,Z561⟩,Z1554,Z2430,Z3501⟩,⟨Z785,Z1753,Z2632,Z3759⟩⟩,⟨⟨⟨Z158,(R Z3934 u60 60),Z158,Z158⟩,Z995,(R u56 Z2023 56),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z453,(R Z4010 u22 22),Z453,Z453⟩,(R u121 (R u90 Z1265 90) 121),(R u37 Z2278 37),Z3318⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4105,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1585,Z2471,Z3587⟩,⟨(R u1 Z814 1),Z1818,(R u56 Z2666 56),Z3792⟩⟩,⟨⟨⟨Z189,Z3953,Z189,Z189⟩,(R (R Z1046 u5 5) u22 22),(R u57 Z2080 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u90 Z483 90),Z4045,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1365,Z2342,Z3353⟩,⟨⟨Z700,Z4123,Z700,Z700⟩,(R (R Z1628 u30 30) u64 64),(R u121 Z2519 121),Z3651⟩,⟨Z868,Z1854,(R u37 Z2703 37),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3899,(R u1 Z36 1),(R u1 Z36 1)⟩,Z921,(R u101 Z1899 101),Z2786⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3977 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),(R (R Z2167 u108 108) u122 122),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z538,Z4069,Z538,Z538⟩,(R u94 Z1475 94),Z2392,Z3436⟩,⟨⟨Z764,Z4153,Z764,Z764⟩,Z1723,Z2594,Z3718⟩⟩,⟨⟨⟨Z88,Z3920,Z88,Z88⟩,Z961,(R u101 Z1939 101),Z2850⟩,⟨⟨(R u1 Z389 1),(R Z3996 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1213,(R Z2222 u123 123),(R Z3258 u123 123)⟩,⟨⟨Z569,Z4089,Z569,Z569⟩,Z1558,Z2439,Z3512⟩,⟨Z795,Z1760,(R Z2645 u123 123),Z3763⟩⟩,⟨⟨⟨Z163,Z3940,Z163,Z163⟩,Z1000,(R u56 Z2030 56),(R u57 Z2921 57)⟩,⟨⟨Z467,(R Z4016 u22 22),Z467,Z467⟩,(R u121 Z1274 121),(R u101 Z2304 101),Z3324⟩,⟨⟨(R Z621 u5 5),Z4109,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1592,(R Z2483 u108 108),Z3610⟩,⟨(R u1 Z828 1),Z1825,Z2681,Z3826⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3959,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z1073 u69 69),(R u121 Z2102 121),(R u57 Z3013 57)⟩,⟨⟨Z493,Z4051,Z493,Z493⟩,(R Z1388 u92 92),(R u62 Z2346 62),Z3375⟩,⟨⟨(R u7 Z719 7),Z4131,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1632 u30 30) u64 64),(R u121 Z2532 121),Z3656⟩,⟨(R u90 Z892 90),(R Z1866 u108 108),(R u101 Z2729 101),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u90 Z901 90),(R u37 Z1873 37),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z316 7),Z3965,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u94 Z1122 94),(R Z2138 u58 58),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z503,Z4056,Z503,Z503⟩,(R Z1393 u123 123),Z2362,Z3386⟩,⟨⟨(R u71 Z736 71),(R Z4137 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1648 94),(R Z2563 u58 58),Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3906,(R u1 Z45 1),(R u1 Z45 1)⟩,Z935,(R u37 Z1907 37),Z2806⟩,⟨⟨(R u7 Z340 7),Z3984,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1174 71),Z2183,Z3229⟩,⟨⟨Z548,Z4074,Z548,Z548⟩,(R u94 (R u90 Z1532 90) 94),Z2406,Z3452⟩,⟨⟨Z772,(R Z4166 u60 60),Z772,Z772⟩,Z1729,Z2618,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3925,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z971,(R u37 (R u7 Z1973 7) 37),(R u56 Z2863 56)⟩,⟨⟨(R u65 Z424 65),(R Z4003 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1233 u120 120),Z2230,Z3296⟩,⟨⟨Z574,Z4094,Z574,Z574⟩,Z1565,(R Z2456 u64 64),Z3572⟩,⟨Z802,Z1787,Z2651,Z3780⟩⟩,⟨⟨⟨Z182,Z3946,Z182,Z182⟩,(R Z1018 u92 92),(R Z2058 u120 120),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u90 Z476 90),Z4038,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u94 (R u90 Z1331 90) 94),Z2325,Z3332⟩,⟨⟨Z656,Z4116,Z656,Z656⟩,Z1603,(R u57 Z2490 57),Z3617⟩,⟨(R u65 Z847 65),Z1839,Z2689,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,Z906,(R u101 Z1889 101),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z321 71),Z3969,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1139 7),(R Z2143 u58 58),(R u121 Z3143 121)⟩,⟨⟨Z522,Z4060,Z522,Z522⟩,Z1411,(R Z2379 u126 126),Z3408⟩,⟨⟨(R u71 Z745 71),Z4142,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2579,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3910,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,(R u37 Z1913 37),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z362 71),Z3988,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u56 Z1189 56),Z2194,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z557,Z4080,Z557,Z557⟩,(R u94 (R u90 Z1543 90) 94),Z2415,Z3488⟩,⟨Z777,Z1750,Z2626,Z3756⟩⟩,⟨⟨⟨Z141,Z3929,Z141,Z141⟩,Z992,(R u101 (R u71 Z1999 71) 101),(R u56 Z2878 56)⟩,⟨⟨Z444,(R Z4007 u22 22),Z444,Z444⟩,(R u57 Z1251 57),Z2238,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4102,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1572,(R Z2461 u64 64),Z3578⟩,⟨Z808,Z1813,(R u56 Z2659 56),Z3786⟩⟩,⟨⟨⟨Z186,Z3950,Z186,Z186⟩,Z1023,(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨⟨(R u90 Z480 90),Z4042,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1362,(R u62 Z2335 62),Z3339⟩,⟨⟨(R u94 Z681 94),Z4120,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1614,(R u57 Z2503 57),Z3632⟩,⟨(R u65 Z856 65),Z1844,(R Z2696 u120 120),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3896,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u90 Z910 90),(R u101 Z1895 101),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z330 71),Z3973,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1146 7),Z2161,(R Z3155 u126 126)⟩,⟨⟨Z529,Z4066,Z529,Z529⟩,(R (R Z1470 u30 30) u61 61),Z2385,Z3432⟩,⟨⟨Z758,Z4148,Z758,Z758⟩,(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122),Z3713⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3915,(R u65 Z70 65),(R u65 Z70 65)⟩,Z952,(R u101 Z1936 101),Z2824⟩,⟨⟨(R u71 Z368 71),Z3992,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1201 56),(R (R Z2219 u108 108) u123 123),Z3246⟩,⟨⟨Z564,Z4086,Z564,Z564⟩,Z1555,Z2432,Z3508⟩,⟨Z788,Z1754,(R Z2641 u123 123),Z3760⟩⟩,⟨⟨⟨Z159,Z3937,Z159,Z159⟩,Z996,(R u56 Z2025 56),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z455,(R Z4011 u22 22),Z455,Z455⟩,(R u121 (R u90 Z1268 90) 121),(R u37 Z2287 37),Z3319⟩,⟨⟨Z602,Z4106,Z602,Z602⟩,Z1586,Z2477,Z3589⟩,⟨(R u1 Z817 1),Z1819,Z2675,Z3820⟩⟩,⟨⟨⟨Z190,Z3954,Z190,Z190⟩,Z1050,(R u121 Z2093 121),(R u57 Z3010 57)⟩,⟨⟨(R u90 Z485 90),(R Z4047 u60 60),(R u90 Z485 90),(R u90 Z485 90)⟩,Z1366,(R u62 Z2343 62),Z3357⟩,⟨⟨(R u7 Z713 7),(R Z4126 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1629 u30 30) u64 64),(R u121 Z2523 121),Z3652⟩,⟨Z880,Z1860,(R u37 Z2710 37),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3900,(R u1 Z37 1),(R u1 Z37 1)⟩,Z922,(R u101 Z1901 101),Z2798⟩,⟨⟨Z334,Z3979,Z334,Z334⟩,(R u71 Z1163 71),(R Z2168 u122 122),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z540,Z4070,Z540,Z540⟩,(R u94 Z1477 94),Z2394,Z3437⟩,⟨⟨Z765,(R Z4155 u60 60),Z765,Z765⟩,Z1724,Z2610,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3921,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z964,(R u101 Z1940 101),(R Z2855 u120 120)⟩,⟨⟨(R u1 Z398 1),Z3998,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1219,Z2224,(R Z3259 u123 123)⟩,⟨⟨Z570,Z4090,Z570,Z570⟩,Z1559,Z2442,Z3514⟩,⟨Z796,Z1761,(R Z2646 u123 123),Z3764⟩⟩,⟨⟨⟨Z164,(R Z3941 u22 22),Z164,Z164⟩,Z1002,(R u56 Z2031 56),(R u57 Z2922 57)⟩,⟨⟨(R u90 Z469 90),Z4034,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u121 Z1276 121),(R u101 Z2307 101),Z3325⟩,⟨⟨Z626,(R Z4111 u60 60),Z626,Z626⟩,Z1594,(R Z2484 u108 108),Z3613⟩,⟨(R u1 Z830 1),Z1829,Z2682,Z3827⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z3960,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,(R Z1075 u69 69),(R u121 Z2106 121),(R u57 Z3014 57)⟩,⟨⟨Z496,Z4052,Z496,Z496⟩,(R (R Z1389 u92 92) u123 123),(R u62 Z2348 62),Z3380⟩,⟨⟨(R u7 Z720 7),Z4132,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u94 Z1634 94),Z2537,Z3658⟩,⟨Z894,Z1867,(R u101 Z2734 101),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,Z902,(R u37 Z1879 37),(R u101 Z2746 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3966,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1125,(R Z2140 u58 58),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z509,Z4057,Z509,Z509⟩,Z1399,Z2366,Z3390⟩,⟨⟨(R u71 Z739 71),Z4139,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1657 u92 92),(R Z2565 u58 58),Z3666⟩⟩,⟨⟨⟨Z61,Z3907,Z61,Z61⟩,Z938,(R u37 Z1909 37),(R u56 Z2807 56)⟩,⟨⟨(R u7 Z343 7),Z3985,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1175 71),Z2188,Z3231⟩,⟨⟨Z549,(R Z4076 u60 60),Z549,Z549⟩,(R u94 Z1534 94),Z2408,Z3456⟩,⟨Z774,Z1732,Z2619,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3926,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z973,(R u37 (R u7 Z1974 7) 37),(R u56 Z2866 56)⟩,⟨⟨(R u65 Z428 65),(R Z4004 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1235,Z2232,Z3297⟩,⟨⟨Z577,(R Z4097 u60 60),Z577,Z577⟩,Z1566,(R Z2458 u64 64),Z3574⟩,⟨Z803,Z1788,(R u56 Z2653 56),Z3782⟩⟩,⟨⟨⟨Z183,Z3947,Z183,Z183⟩,(R Z1020 u92 92),(R Z2061 u120 120),(R u121 Z2939 121)⟩,⟨⟨Z477,Z4039,Z477,Z477⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),Z2329,Z3333⟩,⟨⟨Z659,Z4117,Z659,Z659⟩,Z1606,(R u57 Z2493 57),Z3618⟩,⟨(R u65 Z849 65),Z1841,Z2693,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u90 Z907 90),(R u101 Z1890 101),(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨(R u71 Z322 71),Z3970,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1141 7),Z2148,(R u121 Z3144 121)⟩,⟨⟨Z523,(R Z4062 u60 60),Z523,Z523⟩,(R (R Z1418 u26 26) u60 60),(R Z2380 u126 126),Z3413⟩,⟨⟨(R u71 Z748 71),(R Z4144 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u37 (R u1 Z1678 1) 37),Z2583,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3912,(R u65 Z66 65),(R u65 Z66 65)⟩,Z947,(R u101 Z1932 101),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z365 71),Z3989,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u56 Z1191 56),Z2195,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z558,Z4082,Z558,Z558⟩,(R (R u94 Z1550 94) u126 126),Z2418,Z3495⟩,⟨Z778,Z1751,Z2627,Z3757⟩⟩,⟨⟨⟨Z155,Z3930,Z155,Z155⟩,Z993,(R u101 (R u71 Z2000 71) 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z447,(R Z4008 u22 22),Z447,Z447⟩,(R u57 Z1253 57),Z2241,(R (R Z3316 u120 120) u126 126)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4103,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1579,Z2464,Z3579⟩,⟨Z810,Z1814,(R u56 Z2660 56),Z3787⟩⟩,⟨⟨⟨Z187,Z3951,Z187,Z187⟩,Z1038,(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨⟨Z481,Z4043,Z481,Z481⟩,Z1363,(R u62 Z2339 62),Z3341⟩,⟨⟨(R u94 Z688 94),Z4121,(R u94 Z688 94),(R u94 Z688 94)⟩,Z1623,(R u57 Z2506 57),Z3644⟩,⟨Z859,Z1847,(R Z2698 u120 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3897,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z913,(R u101 Z1896 101),(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨(R u71 Z331 71),Z3974,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),(R (R Z2164 u108 108) u122 122),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z531,Z4067,Z531,Z531⟩,(R (R Z1471 u30 30) u61 61),Z2388,Z3433⟩,⟨⟨Z759,(R Z4150 u60 60),Z759,Z759⟩,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3916,(R u65 Z71 65),(R u65 Z71 65)⟩,Z954,(R u101 Z1937 101),Z2832⟩,⟨⟨(R u71 Z369 71),Z3993,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u56 Z1202 56),(R (R Z2220 u108 108) u123 123),Z3247⟩,⟨⟨Z567,Z4087,Z567,Z567⟩,Z1556,Z2434,Z3509⟩,⟨Z790,Z1755,(R Z2642 u123 123),Z3761⟩⟩,⟨⟨⟨Z160,Z3938,Z160,Z160⟩,Z997,(R u56 Z2028 56),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z458,(R Z4012 u22 22),Z458,Z458⟩,(R u121 (R u90 Z1270 90) 121),(R u37 Z2291 37),Z3321⟩,⟨⟨Z605,Z4107,Z605,Z605⟩,Z1590,Z2481,Z3591⟩,⟨(R u1 Z823 1),Z1823,Z2676,Z3823⟩⟩,⟨⟨⟨Z247,Z3955,Z247,Z247⟩,Z1056,(R u121 Z2096 121),(R u57 Z3011 57)⟩,⟨⟨(R u90 Z486 90),Z4049,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1367,Z2344,Z3372⟩,⟨⟨(R u7 Z714 7),(R Z4127 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1630 u30 30) u64 64),(R u121 Z2525 121),Z3653⟩,⟨(R (R Z885 u22 22) u26 26),Z1863,(R u37 Z2712 37),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3901 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,Z924,(R u101 (R Z1904 u69 69) 101),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨(R u7 Z335 7),(R Z3980 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1167 71),(R (R Z2169 u108 108) u122 122),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨⟨Z541,Z4071,Z541,Z541⟩,Z1499,Z2398,Z3439⟩,⟨⟨Z768,Z4157,Z768,Z768⟩,Z1726,Z2613,Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3922,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z966,Z1958,(R Z2856 u120 120)⟩,⟨⟨(R u1 Z405 1),(R Z4000 u22 22),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1220,Z2225,(R Z3260 u123 123)⟩,⟨⟨Z571,Z4091,Z571,Z571⟩,Z1560,Z2446,Z3515⟩,⟨Z797,Z1763,Z2647,Z3775⟩⟩,⟨⟨⟨Z178,Z3943,Z178,Z178⟩,Z1006,Z2033,(R u57 Z2926 57)⟩,⟨⟨Z470,Z4035,Z470,Z470⟩,(R u121 Z1277 121),(R u101 Z2310 101),Z3327⟩,⟨⟨(R Z651 u69 69),Z4113,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1597,(R Z2486 u108 108),Z3614⟩,⟨(R u65 Z840 65),Z1831,Z2683,Z3828⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3961 u22 22),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u94 Z1104 94),Z2117,(R u57 Z3015 57)⟩,⟨⟨Z497,Z4053,Z497,Z497⟩,(R (R Z1390 u92 92) u123 123),(R u62 Z2349 62),Z3382⟩,⟨⟨(R u7 Z722 7),Z4133,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u94 Z1636 94),Z2541,Z3660⟩,⟨(R u90 Z895 90),(R Z1868 u108 108),(R u101 Z2738 101),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u90 Z904 90),(R u37 Z1880 37),Z2748⟩,⟨⟨(R u71 Z319 71),Z3967,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1135 7),(R Z2141 u58 58),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z515,Z4058,Z515,Z515⟩,Z1400,Z2368,Z3397⟩,⟨⟨(R u71 Z740 71),Z4140,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2567 u58 58),Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3908,(R u65 Z63 65),(R u65 Z63 65)⟩,Z940,(R u37 Z1910 37),(R u56 Z2808 56)⟩,⟨⟨(R u7 Z344 7),Z3986,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1182,Z2191,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z551,Z4078,Z551,Z551⟩,(R u94 (R u90 Z1537 90) 94),Z2409,Z3458⟩,⟨Z775,Z1734,Z2620,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3927,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z981,(R u101 (R u71 Z1988 71) 101),(R u56 Z2869 56)⟩,⟨⟨Z436,(R Z4005 u22 22),Z436,Z436⟩,(R u57 Z1248 57),Z2234,Z3309⟩,⟨⟨(R Z593 u92 92),(R Z4098 u60 60),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1568,(R Z2459 u64 64),Z3575⟩,⟨Z805,Z1791,(R u56 Z2654 56),Z3783⟩⟩,⟨⟨⟨Z184,Z3948,Z184,Z184⟩,(R Z1021 u92 92),Z2064,(R u121 Z2940 121)⟩,⟨⟨(R u90 Z478 90),Z4040,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1341,Z2330,Z3335⟩,⟨⟨(R Z675 u30 30),Z4118,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1611,(R u57 Z2497 57),Z3619⟩,⟨(R u65 Z851 65),Z1842,(R Z2694 u120 120),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u90 Z908 90),(R u101 Z1891 101),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z327 71),Z3971,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1143 7),Z2150,(R u121 Z3149 121)⟩,⟨⟨Z525,Z4064,Z525,Z525⟩,Z1447,Z2382,Z3424⟩,⟨⟨(R u71 Z749 71),Z4146,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122),Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3913,(R u65 Z68 65),(R u65 Z68 65)⟩,Z948,(R u101 Z1933 101),(R u56 Z2815 56)⟩,⟨⟨(R u71 Z366 71),Z3990,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1199,Z2214,Z3240⟩,⟨⟨Z560,Z4084,Z560,Z560⟩,Z1553,Z2420,Z3500⟩,⟨Z780,Z1752,Z2630,Z3758⟩⟩,⟨⟨⟨Z156,(R Z3933 u60 60),Z156,Z156⟩,Z994,Z2011,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z451,(R Z4009 u22 22),Z451,Z451⟩,(R u57 Z1254 57),Z2276,Z3317⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4104,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1584,Z2465,Z3582⟩,⟨Z811,Z1817,Z2663,Z3789⟩⟩,⟨⟨⟨Z188,Z3952,Z188,Z188⟩,Z1041,(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨⟨(R u90 Z482 90),Z4044,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1364,(R u62 Z2341 62),Z3351⟩,⟨⟨(R u94 Z694 94),Z4122,(R u94 Z694 94),(R u94 Z694 94)⟩,(R Z1627 u30 30),(R u121 Z2516 121),Z3645⟩,⟨Z864,Z1848,Z2700,Z3861⟩⟩⟩,⟨⟨⟨⟨Z35,Z3898,Z35,Z35⟩,Z917,(R u101 Z1898 101),(R u62 Z2770 62)⟩,⟨⟨(R u71 Z332 71),Z3975,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1149 7),(R (R Z2166 u108 108) u122 122),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z535,Z4068,Z535,Z535⟩,(R (R Z1472 u30 30) u61 61),Z2389,Z3434⟩,⟨⟨Z761,Z4152,Z761,Z761⟩,Z1712,(R Z2593 u122 122),Z3716⟩⟩,⟨⟨⟨Z87,Z3918,Z87,Z87⟩,Z958,(R u101 Z1938 101),Z2843⟩,⟨⟨Z386,Z3994,Z386,Z386⟩,Z1209,(R (R Z2221 u108 108) u123 123),Z3253⟩,⟨⟨Z568,Z4088,Z568,Z568⟩,Z1557,Z2435,Z3510⟩,⟨Z791,Z1758,(R Z2644 u123 123),Z3762⟩⟩,⟨⟨⟨Z161,Z3939,Z161,Z161⟩,Z999,Z2029,(R u57 Z2920 57)⟩,⟨⟨(R Z465 u26 26),(R (R Z4014 u22 22) u60 60),(R Z465 u26 26),(R Z465 u26 26)⟩,(R u121 (R u90 Z1271 90) 121),(R Z2299 u61 61),Z3322⟩,⟨⟨Z609,Z4108,Z609,Z609⟩,Z1591,(R Z2482 u108 108),Z3596⟩,⟨(R u1 Z827 1),Z1824,Z2677,Z3825⟩⟩,⟨⟨⟨Z265,(R Z3957 u60 60),Z265,Z265⟩,(R Z1070 u69 69),(R u121 Z2100 121),(R u57 Z3012 57)⟩,⟨⟨Z488,Z4050,Z488,Z488⟩,Z1384,(R u62 Z2345 62),Z3373⟩,⟨⟨(R u7 Z716 7),Z4130,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1631 u64 64),(R u121 Z2529 121),Z3654⟩,⟨Z891,(R Z1865 u108 108),(R u37 Z2719 37),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3902 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,Z926,Z1905,(R (R Z2801 u120 120) u126 126)⟩,⟨⟨(R u7 Z338 7),Z3982,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1169 71),Z2170,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z545,Z4072,Z545,Z545⟩,(R u94 (R u90 Z1527 90) 94),Z2401,Z3446⟩,⟨⟨Z770,(R Z4159 u60 60),Z770,Z770⟩,Z1727,Z2615,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3923,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z969,(R u37 (R u7 Z1962 7) 37),(R u56 Z2860 56)⟩,⟨⟨Z410,(R Z4001 u22 22),Z410,Z410⟩,Z1225,Z2227,(R Z3262 u123 123)⟩,⟨⟨Z572,Z4092,Z572,Z572⟩,Z1562,Z2450,Z3519⟩,⟨Z799,Z1765,(R u56 Z2648 56),Z3776⟩⟩,⟨⟨⟨Z179,Z3944,Z179,Z179⟩,Z1012,Z2048,(R u57 Z2927 57)⟩,⟨⟨(R u90 Z472 90),Z4036,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u94 (R u90 Z1319 90) 94),(R u101 Z2313 101),Z3328⟩,⟨⟨Z652,Z4114,Z652,Z652⟩,Z1598,(R Z2487 u108 108),Z3615⟩,⟨(R u65 Z843 65),Z1833,Z2687,Z3829⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3963,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u94 Z1111 94),Z2126,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z499,Z4054,Z499,Z499⟩,(R (R Z1391 u92 92) u123 123),Z2351,Z3384⟩,⟨⟨(R u7 Z723 7),Z4134,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1641,Z2560,Z3661⟩,⟨Z897,(R Z1869 u108 108),(R u101 Z2740 101),Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2374563 ok2374563)
