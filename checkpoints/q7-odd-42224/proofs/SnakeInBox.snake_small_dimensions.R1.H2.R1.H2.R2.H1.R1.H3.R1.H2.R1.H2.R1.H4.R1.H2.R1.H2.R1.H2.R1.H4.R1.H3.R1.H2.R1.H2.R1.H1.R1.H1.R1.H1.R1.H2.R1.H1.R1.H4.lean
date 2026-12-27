import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s830429 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 22542605918217) (lf 1117015867454554312) (lf 3293515)) (node (lf 1695919) (lf 12550840499) (lf 13060772240729089523746) (lf 109961632350236)) (node (lf 100615985504407) (lf 138550948823196) (lf 68726792429613) (lf 13893058618)) (node (lf 123705863905425) (lf 6241787981) (lf 16980599003) (lf 123705863905425))) (node (node (lf 13221568645) (lf 1400875) (lf 53332555702301) (lf 11275395112)) (node (lf 14161207443) (lf 12416622757) (lf 1062977070778040516) (lf 11274936360)) (node (lf 7969822186296669536392) (lf 1613893) (lf 131407076245678) (lf 1884355)) (node (lf 55528088969251) (lf 1695943) (lf 17249050845) (lf 55528088969251))) (node (node (lf 40134925950981) (lf 1433647) (lf 139103322218701) (lf 15301640199)) (node (lf 29139004465157) (lf 9076626847213796245654) (lf 136904835916005) (lf 125355869110316)) (node (lf 414348759850450956) (lf 8412634141899923931268) (lf 2023651) (lf 15034081376)) (node (lf 125906229436579) (lf 1728595) (lf 3293443) (lf 125906229436579))) (node (node (lf 15944059559941) (lf 401449) (lf 53332622934096) (lf 109961363914776)) (node (lf 117110136316053) (lf 67074169126938) (lf 16040960235) (lf 138550545711156)) (node (lf 2214846489) (lf 128106595131529) (lf 141303956185273) (lf 16644833376)) (node (lf 8412526040113757855876) (lf 972894631594852500) (lf 3211559) (lf 8412526040113757855876)))) (node (node (node (lf 1204359) (lf 468400752277372936) (lf 6376087579) (lf 3277149)) (node (lf 2951695242168969035784) (lf 12282388643) (lf 15772475619) (lf 123155772080156)) (node (lf 13745439023113) (lf 105015911309471) (lf 130307900350637) (lf 15436562490)) (node (lf 1008894837687255184) (lf 7315628109) (lf 1135045110511911098) (lf 1008894837687255184))) (node (node (lf 73735) (lf 10994736874783114616866) (lf 68725718556701) (lf 12214255623)) (node (lf 15944596496403) (lf 828761849185206420) (lf 1062977070777794724) (lf 125355600674856)) (node (lf 32437673631771) (lf 55530236715013) (lf 60480388137040) (lf 16913031292)) (node (lf 55528357437477) (lf 5436448841) (lf 999534) (lf 55528357437477))) (node (node (lf 40134926082057) (lf 11879702695) (lf 139103053717661) (lf 2031623)) (node (lf 83418980732527781374738436) (lf 136901614297269) (lf 136904835915945) (lf 100067638165556)) (node (lf 2080595991) (lf 8486430125394151096454) (lf 2056403) (lf 1884367)) (node (lf 99517145063557) (lf 14295916691) (lf 3195149) (lf 99517145063557))) (node (node (lf 9887797112474236461060) (lf 97318457409680) (lf 53332488618016) (lf 123155503644696)) (node (lf 117110136283269) (lf 12550840493) (lf 1941613) (lf 109963377180726)) (node (lf 2214830097) (lf 8560262142083443769480) (lf 1153058410315055288) (lf 138553766936676)) (node (lf 10846892702916925472774) (lf 6308904982) (lf 3195179) (lf 10846892702916925472774)))) (node (node (node (lf 1597603) (lf 128105521160357) (lf 68725987057755) (lf 3252619)) (node (lf 11879587985) (lf 1482805) (lf 486445941139456068) (lf 138548935098396)) (node (lf 17593863946248) (lf 565315) (lf 130307497500845) (lf 1695811)) (node (lf 2886000675) (lf 13758931085) (lf 8389607516) (lf 2886000675))) (node (node (lf 1122439) (lf 129205167022243) (lf 105181121517887267174711324) (lf 1597575)) (node (lf 46731190509587) (lf 30239925518358) (lf 9076843046387410583718) (lf 98967589650476)) (node (lf 102814874558611) (lf 117111747322053) (lf 1007715) (lf 123158724870216)) (node (lf 29140078338053) (lf 6510223433) (lf 17249042680) (lf 29140078338053))) (node (node (lf 110512261111941) (lf 12819226791) (lf 6510338139) (lf 85772107743256)) (node (lf 99516339626131) (lf 101716973658265) (lf 128108474212521) (lf 109963242962996)) (node (lf 12819112095) (lf 44535120437257) (lf 1728691) (lf 16913129596)) (node (lf 125906229502117) (lf 50583239802900) (lf 3260687) (lf 125906229502117))) (node (node (lf 9961593105864873607174) (lf 3959857203) (lf 8302034753247350751392) (lf 138548666662936)) (node (lf 30238247673875) (lf 16980074669) (lf 68726792478765) (lf 125356540198966)) (node (lf 6509830169) (lf 1925325) (lf 1024123) (lf 6509830169)) (node (lf 127004935774371) (lf 123709622493337) (lf 3350935) (lf 127004935774371)))) (node (node (node (lf 2483200005) (lf 8560081976655523119240) (lf 68725718605853) (lf 10201653272)) (node (lf 1812127763) (lf 29140413874196) (lf 128108474425541) (lf 102265856147496)) (node (lf 101715631349909) (lf 1614019) (lf 909359) (lf 15033983072)) (node (lf 8338730055520019054755) (lf 647239) (lf 17249050875) (lf 8338730055520019054755))) (node (node (lf 1122313) (lf 486415151055323148) (lf 121510733455517) (lf 14227767303)) (node (lf 46731190542357) (lf 105015777091751) (lf 7047258185) (lf 109962706092076)) (node (lf 15944730714125) (lf 125908377247941) (lf 811059) (lf 138551887888456)) (node (lf 95119098552483) (lf 101553310987325458780586000) (lf 3195139) (lf 95119098552483))) (node (node (lf 6198790635083801870468) (lf 3288703017) (lf 778331) (lf 100065759117336)) (node (lf 99516339658901) (lf 833265998702641304) (lf 1925227) (lf 123157382692916)) (node (lf 8191210140627843104918) (lf 119310502125765) (lf 16577781943) (lf 16644735060)) (node (lf 8412526040113757855906) (lf 121510599237829) (lf 3244315) (lf 8412526040113757855906))) (node (node (lf 1302663) (lf 3691405347) (lf 9445746396616225063072) (lf 100066027552796)) (node (lf 3691192343) (lf 16980025501) (lf 8389501005) (lf 12482797626)) (node (lf 123705863954585) (lf 1925315) (lf 1007723) (lf 123705863954585)) (node (lf 127005875364007) (lf 136904298930377) (lf 3162443) (lf 127005875364007))))) (node (node (node (node (lf 1204357) (lf 57727112241189) (lf 1008925627771322520) (lf 3342667)) (node (lf 927837191354318982) (lf 12148170915) (lf 15504023779) (lf 10469629980)) (node (lf 711652314142883974) (lf 138550948757660) (lf 59930162339885) (lf 116560715481146)) (node (lf 725166411895472272) (lf 5436448781) (lf 16980598971) (lf 725166411895472272))) (node (node (lf 11074183301) (lf 32438747504683) (lf 68725987057693) (lf 11543830572)) (node (lf 14161240211) (lf 12416622741) (lf 1062977070778040484) (lf 13892911144)) (node (lf 7969822190145161576584) (lf 55530505183301) (lf 7449976937) (lf 2031683)) (node (lf 55528894275619) (lf 1827023) (lf 16980484317) (lf 55528894275619))) (node (node (lf 22541666230281) (lf 7449485359) (lf 139103322218653) (lf 15301927012)) (node (lf 46731190509573) (lf 9076653869361651826838) (lf 128108608659657) (lf 15436447788)) (node (lf 10537361557) (lf 1630279) (lf 2023635) (lf 15301640271)) (node (lf 99517413531813) (lf 696403) (lf 3326211) (lf 99517413531813))) (node (node (lf 24740957921293) (lf 97318524526761) (lf 53332622934048) (lf 10201194520)) (node (lf 99516339626117) (lf 67074169061402) (lf 16846282987) (lf 102266795671606)) (node (lf 6509830175) (lf 8560262142083443769540) (lf 141303956054201) (lf 138553498501216)) (node (lf 1368103) (lf 990909030104334484) (lf 3227943) (lf 1368103)))) (node (node (node (lf 1335431) (lf 468400752277356552) (lf 14967070931) (lf 3318163)) (node (lf 10805715081) (lf 12282388627) (lf 15504007331) (lf 125354795368476)) (node (lf 144128933447761928) (lf 105015844192430) (lf 139104127639725) (lf 16644522042)) (node (lf 1335331) (lf 14027432133) (lf 2072701) (lf 1335331))) (node (node (lf 188423) (lf 102815948431523) (lf 68725718491165) (lf 12214919222)) (node (lf 29138736029715) (lf 1499191) (lf 9076870068535266394310) (lf 15436415016)) (node (lf 32437539397651) (lf 46734412128261) (lf 60480388137008) (lf 13422420040)) (node (lf 29139809902597) (lf 6510223437) (lf 999518) (lf 29139809902597))) (node (node (lf 79791760533807327459983364) (lf 12819243183) (lf 9298154428528259072156) (lf 2031751)) (node (lf 86321931657363) (lf 101717107875993) (lf 128108608430249) (lf 102266661453876)) (node (lf 6375596059) (lf 1035941177349128326) (lf 2056371) (lf 2031695)) (node (lf 125906229469349) (lf 1744981) (lf 3162383) (lf 125906229469349))) (node (node (lf 918828891648401540) (lf 97318323159184) (lf 141302345474257) (lf 125354526933016)) (node (lf 6641530511650192507012) (lf 12550840477) (lf 7315742821) (lf 13893025846)) (node (lf 53328528777233) (lf 8560262142083443753096) (lf 1121531562716496056) (lf 2031846)) (node (lf 10846928735012479320070) (lf 5503500310) (lf 3244331) (lf 10846928735012479320070)))) (node (node (node (lf 873787397950718084) (lf 128104447385737) (lf 53332555816989) (lf 3187075)) (node (lf 14027071633) (lf 29140413874196) (lf 486445941139456036) (lf 94569274638376)) (node (lf 17593863929864) (lf 581699) (lf 1957999) (lf 14227767363)) (node (lf 3422904355) (lf 8707854109071898083468) (lf 68727664902236) (lf 3422904355))) (node (node (lf 1237127) (lf 1053944579064422562) (lf 123709890978005) (lf 13422362631)) (node (lf 46732801122323) (lf 3691298838) (lf 9076870068535266164902) (lf 100067101294636)) (node (lf 981871590655615122) (lf 125907840344261) (lf 1007699) (lf 125357748158536)) (node (lf 55528894341157) (lf 53331750363153) (lf 17249042656) (lf 55528894341157))) (node (node (lf 92919001391241) (lf 16040452263) (lf 794719) (lf 92369177608216)) (node (lf 117108525670547) (lf 136901614280873) (lf 136904835670185) (lf 12080242740)) (node (lf 14966595743) (lf 468418346611163204) (lf 1126035161941164210) (lf 123159530176596)) (node (lf 125905692565637) (lf 46734747664404) (lf 3293455) (lf 125905692565637))) (node (node (lf 1302673) (lf 3557187619) (lf 9445746397716005191840) (lf 92369446043676)) (node (lf 1677910035) (lf 16980074653) (lf 8389501029) (lf 15436529718)) (node (lf 6509830161) (lf 1794255) (lf 8389615723) (lf 6509830161)) (node (lf 100617059377319) (lf 136903762026697) (lf 3178821) (lf 100617059377319)))) (node (node (node (lf 2508919334607006007301) (lf 8560118005452542083208) (lf 53332555767885) (lf 10469212167)) (node (lf 3025491222364862709779) (lf 3557064724) (lf 130307766132933) (lf 11274838056)) (node (lf 6789122479188201341064) (lf 1630403) (lf 7449960495) (lf 15301640259)) (node (lf 1351717) (lf 778319) (lf 16980599021) (lf 1351717))) (node (node (lf 22541129293829) (lf 486415151055273996) (lf 123709890928845) (lf 14228185172)) (node (lf 29138736029701) (lf 7010591510958326464662) (lf 7047258153) (lf 13892943916)) (node (lf 51129237069845) (lf 117111747289221) (lf 679987) (lf 14227767375)) (node (lf 99517145063587) (lf 123709085524113) (lf 3227907) (lf 99517145063587))) (node (node (lf 7379382255801213173892) (lf 26941055115281) (lf 778271) (lf 102264782405656)) (node (lf 117108525703317) (lf 1116994424494424216) (lf 7449976939) (lf 125356405981236)) (node (lf 1318945) (lf 128106595147973) (lf 141303956299961) (lf 138552693194836)) (node (lf 8412490009117514285188) (lf 119311307415701) (lf 3277083) (lf 8412490009117514285188))) (node (node (lf 1433735) (lf 3691405331) (lf 1859683) (lf 102265050841116)) (node (lf 3691175955) (lf 16979959965) (lf 8389500973) (lf 13087752250)) (node (lf 88521223381137) (lf 1053962173398220994) (lf 1007707) (lf 88521223381137)) (node (lf 6715398561535624495238) (lf 123709622395033) (lf 3195211) (lf 6715398561535624495238))))) (node (node (node (node (lf 1335429) (lf 216195324652584968) (lf 6376104027) (lf 3178833)) (node (lf 1187857) (lf 12148170899) (lf 15772459235) (lf 13892812828)) (node (lf 819742003734659206) (lf 138550546104476) (lf 68726792233005) (lf 123157785346106)) (node (lf 1008894837821505688) (lf 6241755205) (lf 16846250171) (lf 1008894837821505688))) (node (node (lf 13221666949) (lf 32438613270563) (lf 68725718556749) (lf 12080021511)) (node (lf 7748434236364146507923) (lf 101716973625493) (lf 1044961022799544484) (lf 116559507521576)) (node (lf 7969822190145161560200) (lf 55531042054213) (lf 7449976913) (lf 2031811)) (node (lf 29140078370853) (lf 1958095) (lf 1153060609606910172) (lf 29140078370853))) (node (node (lf 40133852274697) (lf 7449468971) (lf 139103053717709) (lf 1884167)) (node (lf 46732801187861) (lf 101717107974313) (lf 128108608659625) (lf 16644407340)) (node (lf 10805813397) (lf 12027628456416746422278) (lf 2023603) (lf 15302516836)) (node (lf 95119098552453) (lf 6107603027) (lf 3350935) (lf 95119098552453))) (node (node (lf 24740957888517) (lf 97318390276241) (lf 436900847076114464) (lf 13892780056)) (node (lf 117108525670533) (lf 12819325099) (lf 16040943787) (lf 12214362166)) (node (lf 18143888220177) (lf 8560226109437932765320) (lf 1153058410315186392) (lf 15436906596)) (node (lf 30239321546787) (lf 990910679573102740) (lf 3260711) (lf 30239321546787)))) (node (node (node (lf 1335443) (lf 101716168335525) (lf 1810525) (lf 3228003)) (node (lf 11879456905) (lf 12550824099) (lf 15772442787) (lf 15436316700)) (node (lf 17593863946260) (lf 105015844192414) (lf 139104127590605) (lf 138550948364346)) (node (lf 2617548835) (lf 14832738501) (lf 68727664902236) (lf 2617548835))) (node (node (lf 319495) (lf 129205167038635) (lf 105180088500219139439820828) (lf 12482723847)) (node (lf 46730922074131) (lf 3691397158) (lf 9076870068535266394278) (lf 16644374568)) (node (lf 50031738724379) (lf 55531042021381) (lf 60480119504944) (lf 13893173320)) (node (lf 55528894308389) (lf 53331750395921) (lf 901214) (lf 55528894308389))) (node (node (lf 92918464454789) (lf 16040468655) (lf 1826911) (lf 16912449543)) (node (lf 99516071190675) (lf 136901614297257) (lf 136904835899593) (lf 12080144436)) (node (lf 6375596055) (lf 1646665) (lf 1859795) (lf 2031823)) (node (lf 125905424130181) (lf 46734814781461) (lf 3211535) (lf 125905424130181))) (node (node (lf 253969) (lf 1466419) (lf 141302345474209) (lf 15436283928)) (node (lf 1237015) (lf 16980074677) (lf 8389501035) (lf 116560447045686)) (node (lf 6509830173) (lf 12175328519692063703106) (lf 1153058409375531192) (lf 16913318012)) (node (lf 96218610196643) (lf 123709622493385) (lf 3309867) (lf 96218610196643)))) (node (node (node (lf 1089541) (lf 6789194545579406164104) (lf 68725718605909) (lf 3219847)) (node (lf 14027202705) (lf 3557179428) (lf 468429893160960036) (lf 98967321215016)) (node (lf 88520954929301) (lf 680003) (lf 909419) (lf 14228676692)) (node (lf 11208532131) (lf 1695823) (lf 8389492828) (lf 11208532131))) (node (node (lf 1368199) (lf 1417261) (lf 139103322218715) (lf 1695751)) (node (lf 15944596496389) (lf 30239925518358) (lf 9076870067985174806694) (lf 102266124582956)) (node (lf 1286173) (lf 125908377215173) (lf 1007667) (lf 15436677192)) (node (lf 55528894275589) (lf 5436416017) (lf 3162371) (lf 55528894275589))) (node (node (lf 110511187435657) (lf 16040583343) (lf 6510338079) (lf 94568200896536)) (node (lf 117110136283283) (lf 136901614280857) (lf 1049465172316979368) (lf 13893009460)) (node (lf 10671579287) (lf 468414498119122952) (lf 16712130791) (lf 125358553464916)) (node (lf 125906229436549) (lf 50583239688212) (lf 3326223) (lf 125906229436549))) (node (node (lf 1433745) (lf 3557187603) (lf 9445746397716005126304) (lf 94568469331996)) (node (lf 30238650343447) (lf 12148121757) (lf 7315693645) (lf 16644489270)) (node (lf 88521357631641) (lf 1925327) (lf 8389615707) (lf 88521357631641)) (node (lf 127005875314855) (lf 119311307448473) (lf 3227975) (lf 127005875314855)))) (node (node (node (lf 10000343173) (lf 8560118009301034123400) (lf 68725987057749) (lf 10470088732)) (node (lf 10134659219) (lf 101716973740181) (lf 128108474179749) (lf 13087604776)) (node (lf 7969714099905612644488) (lf 1728707) (lf 131407344877774) (lf 15302418532)) (node (lf 24741763391523) (lf 909391) (lf 141304224653533) (lf 24741763391523))) (node (node (lf 22541666164741) (lf 15906218149) (lf 139103322218709) (lf 15033171975)) (node (lf 46730922074117) (lf 9076653869361651925158) (lf 57731139051561) (lf 116559775957036)) (node (lf 51129237020685) (lf 125908377182341) (lf 67076786634802) (lf 14228774996)) (node (lf 99517413499043) (lf 941365585509941392) (lf 3252619) (lf 99517413499043))) (node (node (lf 7379454313395251101828) (lf 3288703017) (lf 122610177917086) (lf 10201096216)) (node (lf 99516071190661) (lf 1531963) (lf 7315742763) (lf 15436513332)) (node (lf 18144022470681) (lf 119311039013063) (lf 136905775456441) (lf 125359358771296)) (node (lf 8412526037914533249156) (lf 990910679573217476) (lf 3326235) (lf 8412526037914533249156))) (node (node (lf 1433759) (lf 3959840803) (lf 7181475939) (lf 10469531676)) (node (lf 3691241495) (lf 102266662387868) (lf 7315497005) (lf 109963645616186)) (node (lf 123705863938201) (lf 1679437) (lf 1007675) (lf 123705863938201)) (node (lf 8486322024707295297670) (lf 136904298930329) (lf 3244363) (lf 8486322024707295297670))))) (node (node (node (node (lf 1597573) (lf 468400752277372964) (lf 6241869851) (lf 3342673)) (node (lf 5435957261) (lf 12550856883) (lf 15369789603) (lf 116558702215196)) (node (lf 1253401) (lf 105015911309487) (lf 139104127639781) (lf 125356808634426)) (node (lf 1008894837821505680) (lf 5167947789) (lf 16846119099) (lf 1008894837821505680))) (node (node (lf 13221798021) (lf 58827831877675) (lf 51132995575837) (lf 12080701492)) (node (lf 1220629) (lf 12148056213) (lf 1062975421309026468) (lf 123156577386536)) (node (lf 1269787) (lf 46734143692805) (lf 7449944145) (lf 16912449603)) (node (lf 24741763391493) (lf 1712209) (lf 8188182622) (lf 24741763391493))) (node (node (lf 40134926016521) (lf 7449468967) (lf 121510330736797) (lf 1884295)) (node (lf 46732801122309) (lf 101717107974297) (lf 136904835915977) (lf 138550008840236)) (node (lf 8117288054694580748428) (lf 927851487757353094) (lf 2056419) (lf 1884239)) (node (lf 125905692598437) (lf 14698586323) (lf 3326217) (lf 125905692598437))) (node (node (lf 42334217805837) (lf 97318457409704) (lf 53332622835744) (lf 116558433779736)) (node (lf 117110136348821) (lf 9224227823600260169882) (lf 9224444023324234498218) (lf 13087719478)) (node (lf 2214830105) (lf 8560262138234951729288) (lf 1153058410315186360) (lf 16644866148)) (node (lf 30239724216359) (lf 6308905030) (lf 3309863) (lf 30239724216359)))) (node (node (node (lf 1597587) (lf 101716168319113) (lf 53332555817045) (lf 3285391)) (node (lf 14026940553) (lf 12550824083) (lf 1876069) (lf 16644276252)) (node (lf 13745371906056) (lf 105015844126878) (lf 139104127590573) (lf 13422362691)) (node (lf 2885984291) (lf 15906480325) (lf 8389607532) (lf 2885984291))) (node (node (lf 581639) (lf 102816082649251) (lf 105181121531399715726917660) (lf 12483354682)) (node (lf 29139004465171) (lf 3691397142) (lf 8781695141208057757862) (lf 138549740404776)) (node (lf 10404368998033204142098) (lf 97926090784102505085681668) (lf 59380607877168) (lf 116561655005256)) (node (lf 55528088969221) (lf 5436448785) (lf 141304224751841) (lf 55528088969221))) (node (node (lf 92919001325701) (lf 12819226795) (lf 6510338139) (lf 16912539772)) (node (lf 117108257235091) (lf 136901614297241) (lf 136904835899561) (lf 13087703092)) (node (lf 10805829783) (lf 44535120453701) (lf 1859763) (lf 16912449615)) (node (lf 99517413499013) (lf 50583239802948) (lf 3244303) (lf 99517413499013))) (node (node (lf 385041) (lf 3691421747) (lf 9445746397716005191888) (lf 16644243480)) (node (lf 17044108140563) (lf 12550774941) (lf 68726792478821) (lf 123157516910646)) (node (lf 2214797329) (lf 1695949) (lf 2056315) (lf 16913465468)) (node (lf 100616656707747) (lf 136904298930389) (lf 3326251) (lf 100616656707747)))) (node (node (node (lf 1409359877) (lf 8560118009301034123428) (lf 51133398294557) (lf 10200743943)) (node (lf 1543675923) (lf 3557179412) (lf 486445941139210276) (lf 100066832859176)) (node (lf 119307280507029) (lf 811075) (lf 7449960495) (lf 15033172035)) (node (lf 11476967587) (lf 663631) (lf 141304224768237) (lf 11476967587))) (node (node (lf 1630343) (lf 486415151055323172) (lf 139103053766869) (lf 1695879)) (node (lf 29139004497941) (lf 101717107957927) (lf 1908841) (lf 13087637548)) (node (lf 18143888236565) (lf 117111478853765) (lf 811091) (lf 16644636744)) (node (lf 88255274378863047984037892) (lf 6510223377) (lf 3187075) (lf 88255274378863047984037892))) (node (node (lf 110512261243017) (lf 8781505959783715651750) (lf 6510338079) (lf 98966247473176)) (node (lf 86321931657349) (lf 136901614182553) (lf 1117020815994978472) (lf 116560312827956)) (node (lf 12819095703) (lf 468418346611146760) (lf 16712130743) (lf 15436775508)) (node (lf 6641602578041397330052) (lf 117112149942421) (lf 3178773) (lf 6641602578041397330052))) (node (node (lf 1695889) (lf 3959873587) (lf 9445746397715736690848) (lf 98966515908636)) (node (lf 2080579607) (lf 16980025517) (lf 7315693613) (lf 138550679928886)) (node (lf 123705863954589) (lf 1794243) (lf 8389615675) (lf 123705863954589)) (node (lf 127005875298467) (lf 136903762026649) (lf 3342663) (lf 127005875298467)))) (node (node (node (lf 11074084997) (lf 8560118009301034107016) (lf 53332555767837) (lf 11274616839)) (node (lf 10403111059) (lf 12148170917) (lf 130307497435301) (lf 109962437656616)) (node (lf 7969822190145161576596) (lf 1859779) (lf 131407344681134) (lf 1884227)) (node (lf 29139809902627) (lf 1712335) (lf 17249050861) (lf 29139809902627))) (node (node (lf 40133852209157) (lf 8707655931444491223180) (lf 123709890928797) (lf 15033491552)) (node (lf 46732801155093) (lf 9076653869361651925142) (lf 7047028777) (lf 123156845821996)) (node (lf 414348759850500116) (lf 7822338331541218279556) (lf 2056439) (lf 15033172047)) (node (lf 125905692565667) (lf 1008921229322190992) (lf 3285391) (lf 125905692565667))) (node (node (lf 1155085) (lf 401453) (lf 1843297) (lf 13087473688)) (node (lf 117108257235077) (lf 67074169126954) (lf 7449960491) (lf 16644472884)) (node (lf 2214846493) (lf 119310502125705) (lf 141303956185305) (lf 15436873824)) (node (lf 8412526040113556504708) (lf 990910679573217428) (lf 3178789) (lf 8412526040113556504708))) (node (node (lf 1695903) (lf 12282405043) (lf 6778806307) (lf 13087506460)) (node (lf 100615582834835) (lf 138550948823212) (lf 68726792429645) (lf 12482895930)) (node (lf 123705863938193) (lf 5436448837) (lf 16980599019) (lf 123705863938193)) (node (lf 1384489) (lf 136903761928345) (lf 3260747) (lf 1384489))))))
set_option maxRecDepth 524288 in
private def p830429 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ea2fac6210be917c631185f087af00941eb4189874206221bdc63706f50c6e01b831a8c63095441a45ef874217ba1a5c3a106950d1e1d0834686930e841a4434587320c4c1a2437b8c620dea008c01106f5001e003837a801f003c1bd40138e32004a34ec7290025197e32f80128cff1c9400946158dce004a308c6cf0025182e39080128c0319fc00945fb8e3a004a2fac69d002517c635b801286ef0ddc009431b8636004a18ec31d00250c6618c8012863f0c7c00945c38be2170a2eec5f10bb9171e2f885c686db182c1b640718c1601c2000c60b0001178e30885e28ba718442fa45cf8c2a17ea2dcc6150b71172630a85c886db18041b640718ba601c22e0c5cf00e100062e080008b87170c000483589c2147a3c9c2c50f251f8616587e08f9300ac42447c7897e20d20e6c0070399033e18f80ce8f8310ec41e4435863e10d23cdc31b0f910f5e18c83d683130c6c0c4460d84ee0aba0f5c02d03d507a601681e8865f0c44197404b8052012a1a2c02f06890ee61cb83b88bfb155c3cd45ef86361f1a19fc319067d0176018805c80b300c402c405b8062016a1dec39f07790efe1cf83be820700cc0814105806604120fdc03503f507f601a81fc86830c641a0451d874a147228fc3a50a3d14861d2852088bb0e8c22e434b86360d2a1a3c31b068d0d2618d83488ba3174403845d984ea09cc0d585bc8b7316e4000404d809a0852240c36d090217f4308860c8b7702443e042998a720a62186c26501050c2e09780010b76176203ec30d00fa0c2a2e2c22906da17142f74847908e0a5a43ac653035a19aa439c45b08b21eaa1e6c3cd079d0476053811c90e3144c25a44a9838e12a2307c0c5052d11de1d1839f08ed17ce2b8859088970dbc1b9844a8b6f16dc2f945d18c1e1742437c1ad0d8121b62298704879b14dc1e6849490d70e941d084b28fc30afc15e81010fc121a628985a890cf06cc0d286a890cb00d401b84b287d70f0c1f54863876214ba2ebc4830955014602885d690c308ac0cc46138ae216aa2dac6130b6a000242fc0ed06860faa301c60306d92176169856a90b716cc2b44859835a12ec105479b85921e6a42bc44907bd1efe21f83ed07c9094616082bf04a21efa42ac2a90aa20f82429c3ff09a6015c1b34851883a0f42427c277108521361fc856c909709bc14a484981ea03c43bd48478a760f42422c1ef0f51210e07c82ae908313cc2c745cd8b9a01c241fc2d70f0120f62a4847907160f72302c4c70ac9172e03886050c26172a41dc1f5102520e60fa82bc906f17f41b6483584c20124105483387fe15aa418c3250972125a417c4bb0072082a416c4950a6e0f4a415c3250f7520a619283d4904f071c251482587f2208e266856490430124089481f859e20761fe8568903702fc1e9481983de0af240bc339094d17fe30485bf86da16fc2ff481583ce0ab221ac547090a10d42d24813858203b408648118a5a0d4c28983430969073640181cd0436128c252838f00420cfa3c5c1790f15203627d880c901f12dc24b81b3035a1b0c2648692901b15dc2c742b1805600b4158430385ca0c0a1ebc3d7067d202e29a85a8901309bc15641338aa60b9c1e381550265201e21e83ef07c9078605f829a83b3076400281e08baf073410d40c9800203242da86130bad2016241833509861292401c1cd067a1292400c3c707b9138e27185528bf30cc41ee45b78b6e17e41b647ff84e20a520c4c34b09960d1a0c2c18500e606223fec3c307d11fee05f82970a760f4a3fcc57d05bd1fde29a85aa8feb14c424a47f38dbe06b43b347f184a6093410e47ef8a6a1642098c3350941029609880a48fdb121c25145fb8bf60db23f5c4e90fd315c42c745c58b8a180a3f3c4530b551f6e16b84d30fb51f962a683de8fc708740ca821e8fc307cc04147df87ee036c09047dd8aae15aa3edc3ff0ad91f2601b87c88fb3120c25047d78a1e128a0a9c46f08f2054c0c147d5871e0e342d247d38a1e19523e8c3fd0f711f3e3de836706d20ccc1df47cd8ae214042c747cb8aee16423e4c56b0f8f15541a547c5866a1292131c1b904c607b410c47c383de0a2416042c38a8a0b0a3e0c24b0f7f054404147bd873e0e841b440cf8a9a121c06783e08f770f0c1e945e98c2a17a238ac71500251ee62d7856c8f6f0ffc1fa87588f6b0cd4250854d07b9033e0678012814b0f2405246fb8df618bc00947b385aa0b4435645e58c1e17923d8c5570ad11ebe2aa84c10ac91eb616984cf0ad91eae038836d0b9a18542fd47a9857a0b040ab81028f4f10fc1ef47a587de10f41ef47a38aaa13042b3455f8abe12741f047a185aa1e7e1fb856a8f3b107c0b684628f3709fc15f47998b06154a3cbc483098a12b23cac45308c51e4e13f81f5057a12c4259848904aa147a3c8c3c70aa51e3e06783c907bd1e3621485908f17060404147898336128a2eac0710b8a17523c3c1a505291e1613882968f070b3c3c0c3f70ad11dfe16485668efb050409f8065025604a43bdc00100e216e430a85cc8b7b00042ddc5bd0b7511061378296886b10d4220837a8ef300041b685bb0c2217f20bfc43d0b4905de0bf817701051dde37e87070e061dd619283ce86f30de4009445581fa11543b9c3e90a760aba227c3ab084211a2209c413089e118a3b8c33507b9) (ReplayFast.packedGroup 6 0x9842cc888d0e6e0f043e9c4c30ed516662ac876a878309fc2cc859f05f21a3c05c876b090612842a9832107820f4a1acc4830ed5097603683590dda097438186670dae09c43e987870d79232e1db84668fa70bec3438789816e1e122dbc89b0ea9097638186670f120bdc35e85570592159c25b825d1152012439784c70ead0cbe2db832e8f1316bc442875286b301b43e9878906b103be2638708813704ac077809a918b0f0c453487b800e21ea437c1a510dd1e263c488cb017e133403786fd118a0bec33d88c782ce20823c4c0bf0f12231a465c06f0e0e23260d681e0918f1e1438388b9835a0a6a3c4c8b9017e1e22462c6b5034a0782461c0f30b791e263c287930a1e169414d85470f11230620787aa917f0d0c28984aa917316bc05f87850e0a1e4c1e188b585f622d2409c4c10e111e4e35a856f834a0a6a1acc35900da1f4c130856f0dc61b2c2ab82c90ad2159c25b88a900921bf41fc88b88adf1f4c13087930aae204c31388850db215bc1fc86d1068e012425f820b041206340f186d30d9a15f436e85a90b56144c1238515089a116425981eb08ea13042f083a70db6173c27a852e8adf159423c8473096e0e9c226852f09d216942b785aa90f31b5443c48138aae0984164827f05f2159c25b88a90092204a45ec1a90925204e2ab8567096e15a4130857d117a0fe439a87a3102522a613f820b0412066c0f182a90582029c076810e9027155c34088a902ce02e440948bd8806131c3f3875e91770af41608157013a040a41ac17102ce1a223c9c6c905f219e441a87929027081c0f1881286b316bc03687d306b21b2c45cc70507860be445ac8a70cf50d660368358914f02e420f83d086b30d642aa85570de50d663e988a706b216bc456c8850ebd0d662d783590336167c42f88851159217e24184c109450d663e3835904c222d416485af0f8e22e4263827f078615f43f385a90eba144c25d820703c60b0442f84ae917316bc459c8850e610d662d784c1116622d416484c10ad615f4241859f09420d6445bc869095522d62d788850db122ce20186d111630b242b548af85f21a32456c6d90eba06a4455c2f70d7d22a6368873303520bdc35c48a78b5e229644286ee914712ac25882530a3d221e103820b03c600e4258836708f60c8424a47d38cb6221c3e988750ffd228605980c70ef11f4e336848309821ffc0cd81a50fa6128a44fc25d09ee218a44ec4e90a2614aa44dc48309821f5a443c6590cae221c2ab82c90ad2227433483f90cc2226433587a30cd9226644c889b106122762b3856908be100c263866c913706a444b489989ee225e17b8654910f221c32d4353890614bc29684e90a261284255832106860d4a44ac4c70ad5174e2e085d30689224e25e832510591bee00386fa9123131c2564849800e2122447c45108ae1eaa446c049097e082a3e4c113021a010c3e4425b84b6018c11d48798022003c0038610834f0bdc36f406d834e01b43ad867105271c34037c0bf0f0901b6137806d0e06222c32d406d84de01bc43c888b0c721c4c39d86bd034a0a4c05b80bb00d921e63c3865480df09bc11a887905f6222c34380b7052606ac037488b817e0a5a43cc26f0cce0bec3078650834f069c445870c80db1834078806c8e2b13dc418406d90f201b438a488b84ee210c338488388be16ca373c3ab0f5501be13b86390e261cec2be860d0e2a0ab43fc85a901e201bc0f284df0c3b00042f68228834f220c0d346198aaa18120d3c1a70c320be43654619909e0be432b41a785561b9c0d3861d0e52186238ac2770e2a1832444c1e5025a1712441c8830ce20bdc32b48878b5e19a4442c57d0fcd220e427870d05ee1b2a37dc011001e1bea43dc011001e180238ac83d0559069e0d38699089f1c5434b41a7889e1b9c0d386f50cb219e441ac0b902ce044c02486e907f220d20d3c44f0dce21ec32d86510cde069c1fc86691103107c0b68794834f09dc3368555068e0f0c15681e31101006e0618065064e01040d3801a910315f42d48513096a21fe23d853c90f721ec373483d83ce20f243dc72910f521f60b3872490f7213c33d487984ee15f43fc82e10b56089443bc40906152126008800f0c4520f60f287c8889f1b9c22786f50dee1964371867902ce1e4c2d788358dde1e6e20f87948f2715f42d5844d08a611cc377444f889e19ec4278650889f113c34c8715909e194a227c7290caa19c432d865d0c2e198c337825904ee1b3c33687150cd2107c0b6844f08d2118c2be87f908ae11442d483b709be1eaa394c16701721c9607c810c8e431304241871d894a128c1c7c38f067d1c660868113007a0124021870f0e561bf436782770f92079415647158aaa16bc23c85650f5e0e9c25b866b09ee14ba373c7030dda213c33346cf84ee20520aac6a10d361dea04fc155013e041235bc54907bd0476076811c84570a1c11581b903de06642a082c1057a0404183808300a6099410a469d84e609d42de467f89e61aa232fc5950b1e10642158573106d177e33981ad0d1516d613782ae895f12bc2a084b289ff0c641f141b78b6a16f42ef883709fe06da31fc5590f2518ee1d0879a802718fc00946378c9e1a72315c6190cbd188e325867e8c2b18ac30a46118c4e1842310c63b0e29182e323860a8c03187430045fb8c86)) (q (ReplayFast.packedGroup 6 0x22e434c423f81d61c0c383809109d208fa19dc1e1103508fe11f832511c508fe35a84b7092e203c0d486cb05a61a62075c0eb0467132438442118dc6054e0d6884a81d71a640488707096e13a40a982f705461ad440381a901d5054e0a9869883bb02dc14d41538e0e1b2c0d6809109d2054c40381d9814e0a6a0a9c4b701d70c8424b40918b5e1c0448481d90e060fbc21e85a50a9214fc2c0857f0d6e0f742b285690df60a8c19d839107161f0408c814502a603ac17e807501220034119823f042207720ecc5af12121c1c0ec89250a96157449086cb05a60bdc40e86990d6a196c0d48709098e242a490c4b70e12131c26486fd0d320c940d682990cb60b3c42586e2853302fc14c481b8cb609bc16786e28a9716bc38383c311fa15a41fe83f90cb61bf419289210b4a152c1e9881b014e0aa43654921881a2482492c7070b5e249437e83f9124524962d7891d0cb60ff4491c8fd0ac9247619289199232247c33d491985f20bec36586b5122306cc0f041d98b5e242448e85a50a7e07642b3856507fa246432d41d983361c1c2d781d90ad20ff41fc865b0dfa0c9448f867b05f2244248fc3c301720f4a0ecc19b0542084436581d905f6246c33d491d92121034221867b123a247c077892187860f2c3bb491f8b5e23f42b3491d8542066c365891b818a0a6a48cc19b054224460f086ca921316bc380843512121c0c4888699099e128c0e581c70d960bf422185a50a7e15942b383fd059a196c48bc35d0dc524262d78701086a0fbc21e85a50a9214fc48483dd093a1592488c5af1222196c1fe89158f5e1c22488c1ff0b5e1c0421a810712221bf42668825109a128c2ab891385420b62488c8c70cf60be417d86cb0d6a243e0d287c6921b0fbc2b44469883e0ec40b6846892171f1c37e49098e0216042bf88f9102e1bea141c283058a211247dc701086e23ea483c2d50f461c22482c2d30396133c15485450acd207616a881c9207155c16485a10ad123e638085070a1a1bea42ac5b30f5d0a161548855050a0a0c47c4901890612c247fc56b11fb155438448fb888a1bea47cc33d06312176269885c853306b414c81ad092923de06d83de91eb00941a040b5807a02d408948f384fe0b1c160423184620662478c0f701e61dea13dc27904f616e2477c335094a23b62a683e091d7232447348e991ca239e409870691cb15c442048e381de1bf22d3c4530b4d23861f388bf0b4d237e13f82c90222044c07680a7058205740f1819b0409237628088bc8eff155425884ab04a7094c0fd45dd8aae1dfa26ec2e1013204be16f82e109ba04bc2ee8602918f02e4463484d899a2132071c4cd07f222c2068c68d01c60342458c55711610576164827f055104a6094815d027d236e36884c70db9034634680d10c152366226861284fb09f423f853c8487091c121820681eb09dc07a82ae91af20dc23f85bc91ab13cc383482d8ab2122c0fb84ac865b0cb40d7882c8bff1a2417a86be885b17fc216414982920b82469c68901a2038c009458d884a13e42c641a188fe0682468c4830986128a467c2ad107a0aba466c487094d225601e81af04150e161c286028efb082c0c6820887a30f4425645f583d608222e5c5cb077117963a88011000e003c31b41658086059408945db8d3a20da0d0c1a1092510be2bd85aa87a3078c0cd8206878b0f141e88385085d145e2dc85bd0b9a145c41b45c9872e0e74296459b85ee0be433a44eb863a0c7c2a943ab8756106c230438587a20e141e9442f8b7e1824217444f8b72178218ac31506220f4a205c04302de044a1e2c3c5080a0f420a6c57d029a16aa1c9c39d0736169a18bc315062e14f204dc57d0a3216a202fc05f0d321abc356809b089d01b6351806c86bb03e42da43598a2612b2149c53d055a16a423d81e310e109762be82770c1a0ab43fc82e10b5616a407880f5048e0644204812f03d217942ed409b8d320d6404d86950aae0b242b386530d4a09741ae869f07860a4c354832507a50d762ab82c90ad20fe419943598d3216bc199c8850d4d0a4e26086aa84bb02e4113c2f90ce5026e352806f0ca501b60038011001e17d202fc06d00be1dbc37b85570ce2026c16482270ace098425b82c90aae1db42638739046f0124454422784c20b242ab86710b661db41128739009212fc454422587f2225204dc6710eb60a4c3704087897e218a02fc06d04ba1c2c02f86df0cde01bc3ac407189d611f424940698a2a13ac295405f80d21c2c3a6866f0eb2021c2a3857f0b02212417b82f90b361b14347826102ce02e43b588210e6e01c43b384bb09ee06a4297823b00be125a043c6f504fe1d2c32487230b4a0bdc17c84e90d8a1a3c13081670172021c3b384bb035214ac12d823b046e081c1238067044a089c0f5877d0bc2105c2e7408782ce02e42d2874d0a1a141c424876b10421cdc2cc84830986154c205857d110a16a43b0851308e611d41ae84aa80e30ccc26184a080bf017c19083a7072501a633786f50e161d2c32487590e4609841ac876709760bdc36284f7035208ec11b8493092e081c2978383010e089411185390a6e0cb40f585e10bce17242dc807100d202a404d43c18926081c23d81e309590d66337875906b20be43478167017220843e9873686b31d6433783c10336167c1ac84a28783) (ReplayFast.packedGroup 6 0x216420e83530e0d14b614c87030846155c2b4856707e60fbc37e870507621074130852d0d31107625b80590e1a204c38384f30a5d0a662ea87b107fa196c21182990e0e23ac34c841d0dfa0164386862d0df21bfc3c98415084a20cc276883691d7155c16688c3899e159a419c0bf00921f1c087819f0356230a3d8c05910361c3220ec5d500b2107438642998baa016438682990dfa10761ff83f90cb6214438242998972016438685d508460f0c20e870507fa196c14c86990e121dde1668242883b0d3424783cb083a1dda3c9c7ef1115175621185570aca1754167865b059a23ac34c45d588461ec22d3c1ad092d158e25d87928847169c38284230dfa158c2b085d48ac7169c38284230dfa0fe447b870300b21c342b1865b0aae15ac45882cd0d961a6446480bf0e0e1c243f588d103360a6a211c0590e1a20cc34c87e900b21c3427484fb09e61ad438381c7084523de47b86fd11f60b3447c48fb91ee1bf42d3870507de155c2b5823311f320cc34c48f78b4e1c142ea85a70e0a0fbc02c870d0ac21ed2473c19b03b11ed62b885910fd2103427484f30f6a1c1a471c4d3116913b627685730b1d22d61f9856a914f146428a87aa90a30f0c05f8850911f122428f4887803a008c10d4883899212ca436c255061d176614b85d905350d4e25f83529067158c32d823f847e066c3e345638e12158c167855707fa15ac02c870d09822394383481b8e0a1ff620e85f28f2706b4103471981c2074414245d58aae089438445a780b2220a2b1c0590b65149e16a8832885f2164473423f80b208fc386442390be1c2211fc7e90e1213a4279885f0e0d024621185f2810f0ec423340598122021c11f856100b21c141d8886d0a4e10bc371452790da0d3431783470e120fa432d82d50d9620240f184af06c7144c2d64059847e01641b1434583c6202202cc05901221c6202cc08700b21c2425d870709061bf411f855b0ac2024438285130a4e12ac1a1886d068a143c250833510350d8e34c82d705a60b341b1865a80b31bf4048886d00b20d0c1f385330b550166043809110da08fc2ad85630ac2162c02c82d705aa0b3c34c86cb0dc6098440481e30e1212c42418707035a221a02cc65b00b2098434c82d3059a0d8e48b86ca80b31c1432d81710cb6119c23183a7081a0da41b180390042044408980f9014e1b8c16682c90d320164365820b011621640cd805f11de1c1a1a2c6b5085e1b8c1a2865b05ae0b5434c86cb04de1e1a217c2cf0cb60d160b88466867f217c19f84a0847f10bc04887050c5a1be437f823f068a058c0b881730cb60ffc1fb86fd0e060ec41d588a10b9a169c2e7840f08c1169e2bc85150b4d0d1623383b10dfa0fcc38183ff0cb60edc31686ff111e1ff407b85d5068917de2bc87928bab17dc2ea88a18a3216b2447c3f310371c0c407c3c307cd10be47e856b085e08cc34c442f91fa15ac473809111fa15ac3828709098e1bf41d8842f08a6119a217c0910e0a23f42b587190e12131c37e83b10a2a146413084b70c5a1be437f816302e614bc27a842e8f2715ec3d5442f911e10bc3d5471990da16b237dc0df07c2008409046e7886e0f7a302c3b70dcd0fa607c88430a760fa22d1c3e90a661f9a2aec40f0836228219fc027067d08fe048886c810f021c34c823f0d960b4c296423f810e1a6411f865b05ae14b638482438aaa13242b3423f810e1a6447e835d0dc60b341198566810f08fc37180870e06090c365826f0c1e19ec17d87870d690f661d884bf0a59090e1218707010e1c0c04882f90cf61c1448388c50cb5090e043870301221c141ec86cb05f219ec23487090dfa131c12143d9847e0842075c4f70a55021e11f86e301221c14043870701d60bdc0a986ca81d71ad427b855c810f08fc371808705ee1b2c137829501d61c22043c23f0dc6021c2d1844911f60bf424288130942128c1ec82a111fd168e11f86e3010e1c042d285470b0215fc37d833910261282043c26101221c1427485a311f20f1c30287930cb61c641f980870df91c661ef8771014e1c623c9c3f707be036c07082fc8c0b05c40b6865b0cf60fdc47b455d84c212ec384854b10c61bf22a5c55507e61812121c3c30486229c32d424387fe248a11fc557047e12dc25d84bf0bba15942b387070e121bf436582cf01d60fcc32d81e10e0508fe2ab823f0cb60b3c3c087030ad2024438283ff0dfa0ec4048870504c214b4121886d08cd090e04887050c5a1be437f816302da05cc33d82fb05f21ad436581a50f0e0a6c121827504e6031c3bd423f81221c142a5855704c2157438388130bba15942b386cb06a61bf41f98703047e0f0c45a86b486a70ec41a987088abb13dc35a82f705f61b2c33d81ad03b9152e2ab80910e0a152c2ee85650ace1b2c167865b0aba1bf41f98703078602fc45a87928abb0984431454b81de1bf4130809110c61c12075c19b034a217c28786b4812316bc07580910e060fbc4914299864a0a62048c0eb0b5e1c242aa856507f21bf41fe865b0122247438340918b5e03ac38485550aca18bc1fc83470122141c19dc483114503ae2d780eb06761c0c3848555098e13042b486fd0e0e0ff419289190cb50cee07585af07de23f42b440eb902603aa11fc1a506761e1a075c70701d61c0c11f82f705f61b2c33d80c50466))) (q (q (ReplayFast.packedGroup 6 0x18dc30086210be215c427d84290b250c0e0fb848b057a0c0c0cc448d8356067c2de43c580920d120dcc28d091606e4430435983c60d6218ac54d0941087e18a83c4801b155410f400b80160032115c00b04550076169801c800715640014231891a08c2135c3a1074a12ba133c26700ea09aa3d8c55711bd0f161cd83c48a2f0e7428b45a388a6168a3d4c4bf113d0c8e188832281431564050470b873a229a302c3970c0908fe016823e876700ac4784283873621ca04ec54d01390036006828284a307fc02f422b859608aa0aac61f02a9073635a825080a301440e6426580160eca00ec8eb00390136132804c8e130b341614003859a000a383c555110508c61468230844b1554112465f8e9a21220c4c037031117be01b85ee869700dc1a54349806e0d22205c0590e15043e087840b007a197a381c0dd0dff072415446fd8a8213343e246f98a8a0b4c154412380e6014c08281228b4f13cc2d346e38a82128a1c7c28b0c450dc63b581c583ea156419f404d838a0132028c4d100a10d1e26884a0867f131448042498d6a1ea210fc4830956228c1b884e1067d086e01b834680b7002402d821a83e70a1c0f98307057902761ee83df004a027418f41fd89e61bc427484fb10be071c359401d899e1eb446181cb120a150400e84a509460f6c1c7401d800a00744438025043e1294124848303f911ee23d81e3096118b624581f109590ece006862c81a305743c680d086530ecc233432386460ca43bc453388a61f9c29983e682af0b040ab82bc8a4f0bac2934447879210e42a882a8887306ec0e4831c87c7200c19e83e3090a111c21c80068a4f149c2c7438d881a16521a0c3e107be0e341a046b5806600d4160469983360aa210bc217003e0872316c289108915de144881887c7200c072854d07c515ce27d87e886cb0e9c01c83648ab70fe43dc45278aee0162280c3210f7513be17684e3910a0162259c57d0b5510be28984ae86bf0f7c1ee80d506310c6e3f181fc856b09dc15a426982e2208201fc0bb007e044a0efc11f003a048a081c2890635023622e84708013085c046821a800707d4264856b000600240ef82bd0576153c144803309620c6c1a3835f07fe086c10e87f104d2040a186c0c5016e199a0efc4c90ad600240fa8255111e12c401b834706be0ffc10d821d09661ea2004c1f50992220c2568865068e153c1ff87a8800710bc264856b03ea21ac0018009001a0a2c16082bd02ae138c44184ad06be120c10d821d03be092c18644e383ea028614582bd04aa0b04050888f09c6147a259c289050e0c6c4368269838a01cc134442f83ea09fc1608033099215ac435842f043a18fc1afc35f068d10be13f81f5057a0b040ab824b0486132431f830f068e0bb411285b288471a1443d40a3850e155424184c10962228c25581f70b0a1384272855310be128417380a3004e0c72161c555099215aa15dc2c3057510663a685070a1a21221a9c57309de163a14cc3d30a6e1242119c3b108c1070e23e88d6829f10642ad40ef8596040409140af824a053c09040ad834606d434e85b9015302bc14b405981521a6407782990dc602b402c82d30d9609bc2da8109052d0166054869904660a643718353015a00e405486990846078c10d819b00b2212c365405981521a6402c81c30e19108e14c86e301de03e415941c38396070c280435380b21fa438642798ae613c42c740ad885e0a6437180ef01f2044408780ad0e060fbc05381670cf61e9c2a184b306a6149a056c2990dc6016438680ef0c5a1be437f80ad017a108c2e18279108510be0778299085e1b8a280c6b50a021c1a259c2990dc602a434c80ef05a60d74365423f83ce07943bd40a981521c0c259834301de0a6437180f907d502a611f86fd07e602a402c87b50e19197e13d85cc89670a6437180ef01f202a402c870d0ae21c242aa82b303c621a4259423f847e03ba293c0ef05321b8c2b583ef085f1c140b8834581f20442108c32111d9042e05680bd0b7102a6384826100b21c34260870709e603bc26386fd009212dc14c86e30c5a1be437f82090f8e1df444a842f03521b2c35a852f076a20f417a867b02ce197c08580a90b7903be10886fd01de016438685710e12163c1a2848311a90d1614c86e300b21c342b8865b04221bf42aa85270d9616a42898345095918be1a284b08aeb036c1f242118cb6084434c82d70c5e15d238ec4cf0ad518be02c862f0e1915d611988fe8ac3150c1f0455b8aea1642208c5910b1e0e242088836884715c430985a90fd2164420284db0712180a108c65b08460b5436582110ab6158413082990dc609bc0a982950e0e1c740cd81e304061c24241878390be2274256471d8532202437142118846196c16a86cb04221c1c38480590e1a1ebc317c3fd07ee206c381421185320842211c4230cb514b62798496884707fc1a682990c5e0d1c38484230e0e0164472870c884715542608483083a12c43bf83f7000a065438e441d8aaa13042b5429988460a6436585dd06a70164474870c85330a6434c82cd0a590a6621182990e06175432d8353083a098438286fd07de012442c89150e0d17562ab87828acf0a6c14a80bb0d39107614c8703084610721a9c52d059a1a64167865b05321c0c211855706a61bf420ec54b0e110d4e13080490762) (ReplayFast.packedGroup 6 0x20043ad474d87ee17c41ff800d0e9a1cbc3eec7dd0d0d22360b680868e9b0ffc3a687f49003220434847f591021a023a6c3ff07ee1d243a68601064a06b43fa87e68e9b220434547498d4a2204339473d87ee17c41ff873d0db21a5436886d70ffa1b8417d86b1001a1ea436d473d8e921a9c40082fb05e61afc39e80588e931d3443987fd0e921af417784e290e71ff4352474d90de138c17982ef0e9a1b1a437c6af107b0bcc27148018ec61f863a98731001a1d74300883c8e9b114c3de47498e5e1d240068754802b1d843568453002a1a3c3c583f506f31f7439b40a585e21d4200ac6df0e820fd410d875101b61924391874b05e60bbc052874d0ede1b143118571002a1e1c13c83788e831b7c3ac87fd0e811f760b687d788a6021a3dec7f70f0d1e2e3ce87588ea322142054749834a12f43a4474d8ab2122c0fb82ef096a1b142898410814b0a1c07f80a48e93237429c82948e8b15bc36247418ede0bec17986c508161cf60d287fe89bb06ec0e486228293052426e472d855207241a04711858a07d413f848b0376093a007c0d501d213aa003c0070022003a380c38f0c4607dc15e45fb838e1f5a288c5110a12197a007c00f0c550aee003800f002217ea0efc2cb0c960b0415d81df071d15d622485748dd710ec32f46bb894e1444284865f086620020c3c075030d015602a86ba8dab015404146bb82f604922ddc26107b1077e02781df024216ec01182148693132426983488d4712c4257854f057a095444746858afe16041bd442f83c60d0c2174665816612320c4c4b5031212b2081c54f03ea12c410b81028c7f13a427d84a3038e1b12081c28b02050dee19e833906f6003c008831883d7179c0f54337866e0f921c7c289071d142e0198035057501b6285806c8baf120c260819b0bad18d615c84b08bbb10f423445a590ce21bc349449b87ca126c2d245d789d2128a18ac335062a0cb203bc07710e50f8e03b83e2800f01dc003400f80ee003a115c0770455004603b80108b7701dc2dd455f80ee1f820e6c077039910d603b8434894301dc3c5447780ee18fa041c077010505de03b8176804b0f7401283de88eb10dc222865e88d30f741ef87d511e9112e047809504390fa63558735059a238a1e2c4c9098e1a7a1d2c57f0b02197a1c0c03509610ad60d286c2801b1304006426b88c60e04233407f850e0b0203bc74d00fe1d4413587410b5e01dc15a826b0e820e943328077059a0b4c375835d0da90e9603f87510b5e01dc16b82b584861d22135c07f0ea201dc229874904d619941f483a10e5a1cf41d88461110a107c38082f30d0909ae3a4826b0dd603e415a43a18992155416b879e856b1d2413586eb00ee0e841d2870703c60f1415a870088470b343ee43e980ee134c1ff87bc878b1bac03f875110120bb436a43a387fa0e7e2d78568872b03143c2407f8ae201fc420874480ff01fc3a6407780ee1a8a135c0770d4607d4264826a80ef01dc3a641fb89420a6a03bc07703f61b521bac171010d0dce246883680ef01dc3a4436f81c20b541fb87a1050a157c0c1c1c103aa02061e4831c80ef175c3a280770d760bdc472875080ef01dc04087510b5e13bc3a040818bae1f343a2407f8bae1d2203bc63501021bac0fd86d500ee1d0422983e90cca0b541ca856880ef0204375836f06e60dd4446842303f61b5403f8077103a19940c1816708ee0fe41e2872c8103223413081fb0daa01fc03b839f0746155c16485dd04fe15a425b84690cca060c3888741121a0fe423a872d0896012417680808e230dbc1b98375111a108c0fd86d504c211a43328557059215a42ee84b71152012439683f3118a1cf2234c557059215a41b7837306ea108c40e85d507fe1d0439e84690e5918d62aa8748872b114c3888635072a0ffc1fb872d0e7a12fc1d885ad11421d2428a85d708aa1d14192835708c20eac02388c0911b07ec36a82f905ea1d442b986ba8823202c3c341fb8e92175c3a281fb035a09843888635052a0a6c42c856304e6005e13a880b002e16e428c84108baf13042eb41fb83fe0aac3a481fb0982054c3a24081810201fc18782bd03c60822441c0ff058121ee13b82ac83f70e8404083a50aaa12ac135848b03f51ef602b87bc8baf0e841d285550bad219617988648a43095429048658eda122c2aa81f1099212b443282d3059a0bcc37086f7051a212c0cd8199046208bc28f48658aaa122c0f884c9096221ec179886490f722d410d486583e2155424584c909621d6c432886b0ad521ce0ab81f3010521ae1fc821a90cb06e43638555091607c426484b1058617c433885b30b26230c37089110ed121861fc84c706d521262b885a8908b1554448483d864a169a419c4ad096a131c10d4821849a147a0dcc1f10371206e36e81ad0ec920663b384f30edd18c626386310959205e1308694902706fc28888168fe3195c368888d0d291f8e2b887e68f77180425c86a88f731d7435386d902a61bba3dac73302a61ba234ec7e70ddd188635584bb0ec9180625d84bf0e6517c61ff821a8b270b4c12145898fde0a5a250c0c10d390cb61f98770817b02f419644118bc207aa1bcc69d08210c0e1648557054e038406e80d9019a09fc35a830305d20ddc0fb848b049f055c15e8199049e0c3a1bbc4eb06f20ddc2c443038606)) (q (ReplayFast.packedGroup 6 0xac01682b28aef005437a4117822e0fdc3b081170e9a0fdc42b4117826a005408b86a70aee0ffc2f8886f0ec61f8436c85ff0f9a22763ae84e70ebd1f863f0875e90df0ffc2f8886f05f21b62437c6ef0d4e1d7c27387c382a61d722bbc761022f1c8408b85768e1b0be434a45778fc621ba08bc721002a17c41ff8577107a045c3ba889d0fc61db4273876905ea1c3208bc775022e1f8c370411784de1ff415887270e9e1ce43b684e711c612f408b44e78aaa1304273477f8ffa1bda3a0c00d0de515de2bb86ec8e431ab43a088a70eb111ee13b857d10f611ec29e4253896212ac0ca82528e1b1ea436345778ffa221424d86f689cf120c3bf84b1000a0654390449b85e6016221cc2ad055e03ec11f43e98a260f160f184ae85cb0d0401383e0837709fc165808100e20a2a040c057009e00c407082a90376072c0408340839b03fc0e6811e8517038409082a90e0600cc0dd843906320f820c3c1ef0aee121c06bc24f05ca0662038c0cd01fe048200ac01500e2126c384875f01ae01c424d855703fe061c22988ed07d1061e0c380d780e2035c0278053002a01c4165849b0aae01e4145810107890a2e2ab82cb0f861c3408f81cd0516182a06bc01500e20b2c24d855700f2035c06d80af024a05ec1e2c8d70105035e00a807109360b2c2ab807909ce04041e288f1010605ec09280d70c161d5c2bb87fd10ca0c3a478c55711af07cc27144e785960f142ab81210f86139a24dc49b0ec1215e3f1876e8feb144c0c4449b802a01c43b5855903ea077c07685a280ff036c42b407b85e21b1203cc033006a01e403d850b00fe0c3a1e2c0ff01960482191c6b7093501c603888d70aae0b3c00a885a80e30f1435388d70aae0b3c00a856b00e205443a9875f083a131c3ae8731115606a43fa4071878a235c2ab82cf002a15ac03884c70ebd01c61e286a70db2235c2ab8015059e15ac25b863d0e7e1cc43af841d0eba06b414a80710a7209cc13a87f7092a116419143c591ae155c16780150ad20f142d946fb85d2073c0de834107920dda1b0c0ed0df60d020a8c2f90aae0b3c13f86b51162038448182ed05520f941ef802707920c740ca8157057a0c3c0a88075024a0d8402e43c591ae13bc1e248df88ce0ec439743c591ae237c2ea83c50b6522363b480910d150f1646b88df11e223dc27188d708a6155c167879f078a0bcc446867291ef1aac478c8d711be23c422988f710511ac617d86b091ef155c167879f11b60bcc446867691e3235c27188d711be23c400a88d705e60b3c20e85570f3e131c22988f7035a23d247bc733111a1a2a478c6dd0aae0b3c3cf88f1099a114c40d88f58fee0a52478c4e305e61cd422988ed911a1a32471c7fd0ed1237e00a88d711be0b3c2ab885a91bf235c2c588df10de1d2246fc01511ae237c47184e291d30bc435848e38aae0b3c2b584c7083a12dc17984530d061cbc44686868d07114c3ce868291bf1d5c442845300b21e74179868c91af1d8446b875111aa1dbc17580910d1d235e35688d70d1e1b7c0b6864911bb1c8c05484530e461d2c3f385790af609ac41b48d78dbe1d4422987bd119b0bbc36248b58e9a1a3a439c0910ed920a644286ca8cf70ba436340a98cf609d405447ab84d6104c3d5408b823e022c0e647b7835a1ffa386c0cb0c15061e386875682a305440c3830e8237046c0ba808289ff0c7427f411b80a605ec08d44e781ae182a00ac0150ebe00543db87d709ce1daa3ebc7fd0ed91ede00a874d0e1a203c273816d0f6e1f5c39b480f8d1e0fdc343470d88a61e7434644e787ee1d5a116c22d09cd1b5601886d48dff143c46646838cee19f430d86830d0e1a0408b868a8653122c37f831e839315640fa88f301fe09fc1638157057a1ad415482ed03760724187831f04aa06220b5c8730d5d025e04b80c882d305ac194415f82be05a42e0467b891a07ea2e9c7ff0cca1e122aec453101d0e661cc85d288ff0c4c29941fb83f60a5223ec8850cf50f36442870c822f0c940d6811686871564143807f0b061ad40fb84ea822f125408b889308fa11fc2ae4117864a0f3441440158ab2005413f82c7068607d435188f301fe045c26e82a8868700541a18761116a1a3c46a80910edd23561768750918701cc0a8811b003e0172460c0cd01ba188a45ac015068622d244fc0d905d60aa4187801f113d22d63b082eb0ea1229e17c88918ffa1dba3eec4530ffa1e7434847758fc61d6a1a1c3ff0be20fdc006889106861cc43a986890eba0f0c3ee815d03361fd43b184290ee91fd617b87150d7d1f762ac80cd01ba045c00981f711e50d0e1fb83ff06861fd4397434387ee1f741ff85f107ee0034277845306860ba4450c4b300b122461fb85f107fe0be417a8890913f01cc02e4891801a22443ae88e50ec52246448872f113b1ff439c4891868620863ad878b91ca1d521a1c7fd0d5e1b1c3d48768802b156400a81f50d461d841a183f504361cdc229833f0f162234347478b8ece1d84472876f0e9b0bcc3a844018d1e0f9e229878a86871a8c3ac8761059607d42008057099608741e1845303ea156439e834307cd1cf625884af09122082351c2cb03ea15642f884c90d45005600a83f70e7a1d3436c86d7111f220433b474d8e7a0fdc2f883ff0e9a1a9c3a98689018a22e4006875c9003) (q (ReplayFast.packedGroup 6 0x1f9c2d6841308ce15e41d540cb8b6a03f42298168815b17342e080ad03f5015606580550ee9032e00c80cb00aa08cc02a81f10ffa1b841e682eb0fb907c602a80cb0722006444287fd1002086c02c82ef03e10e4600a877e846716cc3ed41f18d8e114c0f884cf085e1f5a065c89100ab0154119801901960b5c1df83ff0e5e0e4427786d68723114c39d87130c7216d407e883d07210efe161875686930d2431d43918d0e05a60b688090fce16b40b48579048e1eaa18dc3bf00ea025418d844a8467220402a801901960b5c11982c3110a126c346423387fe17c4119839107eb0be4176847c872319dc147c2f3105108ce442805905e60bc433a81f1001a1a320f8c453101216b40f185130e0e1cd40f887648197032c3ac417b890a141c25140cb91aa1b7c02a801901960bec1fa868e81971b14065876b098a132c3b381f10e6d048e0cd884a82430e741cd85ac8197114c217876a80ab00542bb80550d920bb4452805880ab15dc00c82d7002a1bb409086b30466220433c80550de206cc38a86e909a615ac2aa86f280ab0b5c38e84cf0bde1d0402b87cf02f60154065812284671bb41ff85f10dd21d0437881f183661c52090c0150241058e0f884b082ab071c37141218dda114c3ce8400822f0be433c4019822e006411986d902420e443b04121851e006411986d901c21a9c00a86ef022e0554176870505ee1afc12c82d502c61d740d4860d01da20bc0904233851e0f2c00c86a70c7a1c5c39f82330ec60ede2b883ad8c261fa4149c5f30b52136c1c48405106e02a4216428f8032005408b8155051e0a4c36c839185aa00ee01d875e85270a443af85b30f5e1ee2147c0190ea60f0c0aa80150dde045c11986d905aa1d7c2aa856b05da131c382821b0afa09dc149423380321a9c00a86ef0f86006435380150dde09bc3c386bf02aa143c3af885f03361ffc178870482c710743af415580321d8204bc28f0aa502462a1854d10460cd426681310b3a0f92035c5430a9a20242d681e30a2620ca015c21b095d006601580190fc61aba015c02b003208cc08b87e3087100ee2aa885a8057005400c803b012209bc11981630796045c083802b0b6a20240a981e5111a01ac04b885510e5024637b80910cf100ee0b1813500320f2c00a8107007609bc01585b510120794035809784de0a5422081ab012d01ae3938571062d00ee3f186f68033005401d8233003213bc34a401988a61a5c30f869b0d4220f4339816d101216d43f385ad01f603f42bc857b048e212c220818d003216f40aa883708420eb4232406185f60e44035403b846600541db84e305da1b2431286cd0da6114c179867702da1fdc3f385ad055a0abc2bc857b0a3209840f280fb01fa181423284210e1620dc2de806100750ede1198163002a0edc39082f104de1e1c22988f50d86066c2d28805043605aa1dbc233002a0edc379440185f619e21dbc453076d0ec624583b087a7133409843b78f7a23d4359819b035a226c37843b1851a1e62119c23310ad0eae1238604846708cc46a86de8467215c35680150dea08cc0b68809005a2372119c0150dea09bc3c3868f05f61b120b5c4c10906155412988a30a0e217a0b1c3d3002a08cc34b86a502c61a0c34a84ef02d5058e119816b08a6058a0b9c70b0bee16a20b1c2330ce61c3411986a50762058c0b9861f0d361a842d685ab0a320eac2fb43b184661a9400a869708c6106c207861f0d3616d407e85ad08ce0edc385423387a6045c1d8823308021154048875a88ab107c34185f308711006229816d11021fdc3ab855508021b5c16a856b098e237a200c78702a623d435e87550336226a119c3b107a600543768453002a045c20086c905aa107c37985550ad6131c11986e888031fdc30743b188a6166c343840107a6045c259867705aa19f430d868d0aaa15ac263868108aa0ec2259c68704de1ff425987870d2201643d4c2f10ce9166e2cd877508a61ea23f0c2d50ad11ea62cd84010f520f4a21cc76d0aaa10e437047a9822e12cc2d980590f520bac30986e08f531f5c3d7815311c51e6e3b6874d91ca1d923a4c2d50db9166e229859a8e4301642be85a90d6315f413787870ffe205428a819f03560c5c015860d05c20b7c2ffc0990c39166e1e982f31141157617c86b088c3036416a811e8763021c1d885ad075605cc230840f0e15139e10d84e6885f20242ae842f0b59100600a867908a6100221cc2d510b5100600a84010c261bda200c2f90d921ef417d86b287cf202c15643d387ce0f4a01dc03b01110fd63ac86830dbd0f4e390868e869f07040ea8622822f0d3c1fb81170ec10de622981690ee61f9c3fb85ad046603f41568247084217da08bc34f07ee0fd408b83cb06f2203a1a7c117002a0d3c34484010ea60f4c3b18429885217ca1e9c6ef07fe17c43a983c308721b64398875f09ce1d7419282ed0e0a09dc2be82e107a614ce09d83ce8a6306a438a44398d4e1d4c06288b9113910063b0834f822e1d2408b801508020d3c21c88810ee910e63f18690869f17c41ff859b0bfe05b444087130e761cbc229875709ce1d5425e84550fce14cc3fb816908ce10e4298834f035e1252341c0c5088117fe0b6879b0dd9166e2f883ff101e1a0434684e70d1617fc3d4859a8bff1a0434584bd0d05100608b84008057) (ReplayFast.packedGroup 6 0x1dac0718734837b0ff4112839f0e71047e0e781bd0c4503761fd84a1023e049408086d481af033406e855904fe072411288c10e0207dc24580d683930a2c39b40d990821d92058c54709161c0c275405d869a017c02e821b01620dc42ab83fd0e3902c613f80b10ed615640fa82bd0582055c07f80d90ede072417687111181036632585710f1a0a3c347832905d621b40c440b18aae0ff42118709073e12dc3b2876d0ae20364158819b02b901761a6827f00be017405881c30ed61dbc2ac833105da0aa41a780ff11e60c6c15f43318906156413f80cd11820d3c0fb82ed049d070e2ab83fd073e10743b640b180ba017c18186ad0ece1dbc17b86c503520be434784bd064a1d2c32487230786125c28184bd064a125444983cf018602c420b81c28607155c1fe839f0eda1da41a6855707fa0e7c145819b06061c543638063039e06f431b80ff0bfa23cc18dc8c303f20c3a181c55707fa0e7c181405d80ba0c6c3b585590ae20d3413f828f05520d3c07f88f3057e230c0fc830f05d610a4347431b80be0ff420e857101b205740e081d50852182c34680ff02fa047a06cc0d90f1a1a3202ec57100ba1d9c3e6878d04250a3e06c878d0d1d017602f834d0b160ff445884d50516066c25b8571051e017415884290d150176145855700f20ff413f82eb02fa118409280ff003e01741bb807503ee227c15e42b1864a14b2147c0a701b21e34415868a85170c0c0ae424985ea1b12109c6c505ea1a3a081c1f50992155c384886b0e0e1cf40508103049107c6264870910d611da0c3c8990cd50616285855f00a6060409240678ab220e2031c2ed0cf5017e03183cb020a1b640c2876305da1c14016866900be1a9c42786ef00ce1d820c2c063030e1bbc0c28760830f018c1e581050db200b433481f105d61c1409a85710e2e1cfc13b860d01ea0b842c8858f01e2101c212812e830b018c02f86a70796041436c82d303e204d410986bf04fe155c3e6875d0396061c469815c80bf018c3b08063005a19a41e581050db2084c35f81ff05161d8c17c8689030a02e402f428b8796041403186d904261afc0f884fb0a4d08ce0b785cc84270bdc17a81f10ec505ee43d83590b51052629585190f9104fe13b81490c1904a60e087ec80c70f2c03187fd079a0f2c031810502521ff409f841f02e70bac348413f8796018c3fe802d042619c2094c7fd0dc1018e016817b046605cc145828f026a061403180670dde0bb4427870480cf000c3af4063817222ac02fc2ed0e0a15f40b3863d0e2e162c02f85a9081a04fc0948141025a018c033870a851f05cc11982f90d110a2e3b08173846605ec46283f4824304840b9427b84f6233a119c1050db20a3c447421382e21e520fdc2f90ca105ee082817b005a19a4277865682f700b433741758b8e181a0b4c4cf02f504160ba810502d200b433387530eb615c439d87130c72184c22885a90fd217cc26d8389106e159c0cd84e909e61d5c42f875483e310a4344418d8b120a5c20a85da82eb05a4082802d031a05d4016818d017e16cc3b181f10d4e07ec22086ee83f71ddc3af41f191921d743af81e103db175c3f4418d8cd21ff4338416982d200b4082818d0cce1a1c05b829b03f607c40f6875683f71a1c05b86bd0ade07c635281f108821bb20f8c0030ead07b60cd81ad0b6d063609a81690ea600b433381710e761c4c31c858b08a6232c057c26b015e118a0b4c105005a05a4334806f00b20bcc34486830dde07840cd875f00061a9c0d281ad0d7e226c3ae418389a6108a0b4c16902eb02fc14b85350fcd05a601688810ca20bcc0b1c8850cb504163ac8105005a1d8433788510edd051e2ac81f50f2d0416016866f0eb21d84037840b020a107c08dc2f30d1d0416016866f0eb202fc42340af815e10c430485bf0af216ac2d484570a361742057c57b08a216aa040c335100a060c1f0407f81be033a039c4c90916058a01dc047047d00b6039802d00fe1d8c00a80190ec20b5c04086d9007602bc37740c18a9e0aa2057c5f10ae216a43af85130992155438384ab03c6120c43d875d0e0a0ba43e686be8103006401680150dde01fc3b082d70ec61d4c040803a813f20242d481e30fe9020613785710be20f0c3af84c90aaa21fc317407f80fe01ce016801900e60e843af407f805a006403f807305ae0b0c3af407f805a0054377801900e617c403f86d905da1c143a983c301021d7c2aa847a810313243af407f802a00b403986ef0ea601fc1ff85f101020bec35f40818dde212c0d9875d001a1d7a03fc6830d1101ce016876080ab0f1c3734031898a1daa016c0550062006401687e307421db2018c857005b015400c8015005a00c41fb82d707420d240f886dd01c201842a28551107e16841ef406181c2020414583c900c100c646a803080c30aa40e5872c80631b7c016c055003200540b483a10de609bc018806102da202401685b508a61f9c07d85790af623d4220818d0182048423f826b0ef101861d0868c80630b5c1fb80db00fe15d422480310792027c082807302ea02bc0a3804f00c100c616b83f701b601fc22487df023e15342a88543079200c4027811b0f3e13fc0f682130332088411787f900b107c616b83f700ae134c429836906620c6a0b4c57704de0ac439184530b6a03f445a816d1012))))) (q (q (q (ReplayFast.packedGroup 6 0x5d40a486510d1a15543f041758cd61f842aa87648293117c025c1a904b212ec27b825b0476082c29780650706012c0ba83b8822f16bc176803d91b61b742aa85648037017c07185af0796045c00d82030e69006e08b803d00362324399411781c600f400d811700de016208bc2f305e2231c4878674807b006c02f80e30b5e0f2c01e80bd04061b7205ec5af0796080c39a83cb0b5e080c17c88c70d1900f605e86d10036038c01e86e905da052201ec7330c661c3c39586010036038c2ab82c90786061c01e804305da01642be809b04fa16ac1d9845b07320faa05ec6010036038c08b80e3017a231c34582f30293213c02c40bd864a012413085c9017a0d5c1aa83130342052208bc0490c02045c36d86f10aae0cc61648186822f18041a48331118e045a1a4c8170092231c33b820b03521572198c601046f0b242ab8049030f0984454401b80be038c2d783cb0036061c1018237027e1bcc13787870d860bc439042378796017c2d7866d04070d243d741878b5e061c09f87b5030e16bc09f820304de054c3c386c11096110406282fb0bbd080e37881ad0ffe016438a82f10d65061e330866b10ea1ffc0c38058835f0bcc32841878e2a0bc432a401b81c60f2c0c381af09ce1cd437982610c8a1d1c38f86dd05f21a3417680590afa09dc43d860d05c216ac0f280fb0812006c17b86c2803715f42d48515097e073c00d84fd0ef106be0c3805f01c616bc3008203046e155440e86c90db61b4436986250d9a06bc02c8331035223a2198c71511d108de26a87490fa1080e30086170cba198c32b86610cb219ac17681af0cb5061e02f80e30b5e0f2c2ab813f0cae1984164856910d619b4006818682e70e6c309413f8aae207a078c0f9009209643f4820902de141427881e705061dca071c0e3027e1abc10180f102e6130424180bf03c2066c1d5417391921da2087c77d0be903c609f805f01c61abc10186e1046e1bdc2aa80f10ed2130424180f581f2210c1f588bf101503c613087270c9a12ec44a810f02e601642be827701ea21ec30682e10b560794078887682e7043c0b941a184c212ec44a8049064a0d5c29283b51016233a0a4c4bb064a0ed42488539119d043e13084bb00d222543a787270c9a059c05c814909ea043c29a857b055e0ab441b80f103ca16f2087c74f0e4e19342d485ab0a3203e4421845b021d052625d88950e9e1c9c0d08148860712ec13081a901ae13dc28983c0846f09842aa83cb05920d6411287390c0208da101c13f0d5e038c338830300be09842aa83310ed207242608483059e1bdc42588090336078c101878286630ff413081ad02a6216414d86f70072029c06282cf024a05f4348430380be04fc3a787270c9a1abc07185550dc20b540e48225037a1da430083030dee0cc402c81af84ee15f4130806910f61b3c30682df05c216a42d581e5029a102404c81af09ea13dc2e241af906214bc0d783b50752145a198c53100c504fe2b880e3027e0cc430f869b0d420e4434a831b0b22109420a84ed0fd220dc274885f0336159a1d5c50109490e4618d87e909d213ec42f81d10d250dce33f858e86d30b7c0c881e8866315c41c9813f0ae2038c19880bf109214542c4888b03c216343f4841504ea066c0d684e910be0ac432083728663038c2b8878d04c216a42b987e90a26148c27484f306220cc21acc555083a092c1a4c86b001904fe2b8839301c6017c09f865306921fa4274867f10be07240cd82cf10961a5a1a4c05f0d2a0b540e4831b8cfe1fa209fc0e3064e09842b8805f0b5215cc3c6858d0fd21644276851309d213cc291841506221904345871b0d8220dc09f85d305de016209fc349027d0c462aa831a827f1bc4188871b027d0d2616781c906631b6c345832985ea1b02193c2610ae215542d487e90a2613a427985230cd60c6e260848307a2217a188c6db05d61a2a15ec29509da176a158c3110e3612ec2d340e38eda038c355418d853606ac0c640e38ae2038c15882bd059e19143a3871f0dba19b405f884903c214540d5858d03190b0602180490b950ac62b882c90de61e3438f87470ae21fa427c84fb0d86164420a82e9027f04fc02c40e38eda1aac07182b1057b15c437986450e8e1c7c36e826f10921fa428a84f90b22105442582970cca20da158c5710fd213ec361878d05330bd434640e381c61aaa147c793084a02fc3fd8327053105be0b780450221038e071855700be19143a3871f0eda15c43c6828f0dba02fc464876504961cd43e387930356109414cc4ed03190a3e34682f5051715cc361424b87f213342b540e38d56038c3b6421d8ade1b1a071c79b091e038c2b887470e3e1b74214868d078615cc36182ef00b209c43ff85910b1a13b40cf853d082a1202071c05f043a038c3cd421d80ba19b20fbc88700b5076e0fc81f70942076c00f8124839f15f42d482e10b5614bc096814b076a0ea438540eb89220a6429c85370a660b82029c0530249035e12f80ea8163015c0fa84cb043a15640c4882d0a9e0c7c15e888704960372004c27f01ae15640fa8079057a0b040ab80ff0162062412a808303e21cdc26e84cb0011035e3b5873507fa060a066c0e30ab201e40e4873701ae0cc406640d78392156413f80dd055207e4441834e819b0724066834f01ad07261fe841c81c7) (ReplayFast.packedGroup 6 0x346004801b0dea1a0c06840f58a32079c1f340d18036034402d40c7882e109c0904009801203d40ba805d8166006c20586490e4615f413887850ffe16ac16f82e1018e063c02e417580b6006c34782f90dbd0556262817481eb0024066c05b0036046a029c0530105031617987a880bb052c43b400982aa006c062805d081600241ca86de80bb031400d840b0d5a0e540aa805f08be016c00d86df058e017407a80cd00961d9a127c1d1049d00a61cb802880ef0a1c03b4289837e1bfa127c29f0df502c616580b084870a24127402980520b020c2c2cb0309018616880608427156438040778d6a01da101c5550c6102461f98090805f00bc1cc4071858e01c20fec4cd062902762438812806700cc04e40738aaa01ca0d3c34d0f750636261821a82eb120c2fd4155803619ba068c2ed0dbd031602d80d1003603120a3c2ed11d1031617682f10dbe1b1406280e385360a5c0d980e3101503d60d386c481a3016c00d82ed05e21b1400d86ad02ea1b7a059c0b304ea0a5a02dc01b0ede006c02d87e9103203443b540e38ece1dac289814681a31314241863e817f15cc362400985a2017c02e800880b7016c00d876e80b7016c00d86ad003621241ce87230c9215c427685f30b1a063420a80c7016620dc24682bc80b7006c3b7801b0dbe15c43c685730425016636f86c505d2102a00dc01b00b2133c02f83cb017e16bc02d88eb01c603441da834d04060f42068c01d0b5e0e4406886dc81c716bc1e0866d01a30d3410140bf817e017c00d80e3020e1db408186f706ba034205fc0e301a202fc00d80f508821bcc0fe87e881eb034407181070036017c11981030e6a1d1c322871f051d034600d805f00b2038c12182d30dba120c2aa83cb01a2055426780f484870f2c1ac876d0dba10a414c86c303ef13ec1a441558de61b24169835881a3041c2ab82cd02061db436e82650ae2072c06840e380b2006c02f83cb02aa19c4071876c82ab0f2c02f801b00b2133c0aa835909060b5c2b987e90caa13a44134155899e19b41fe82d70ae61fa438e86c309d20552071c2d706b1030628784350bf5016e16b87d0803b16bc16983cf0039014626782d30396016c0fb80c100a1016602c876500b2017c07185af0036164c12186db05ae0b3433580eb86ba1bc202cc0eb01c6006c02f8059061a0ed602f801b079a0f042d783b507f218641e8c35d0de50f362d783fd05ae1f6c1618734878316bc33683c10cc10c362d78233027e040c39a4059879a017c00d83d107ea0d3402f85af0036086c1e1830d08860bcc02c857d07f60ff40be83ff88e611342d543fb85e601643368555099211ea186c30d07fa0b5c161868d018a20aa186c3cb0ca20c3441543f58cb21bcc16b84c90fa10f462d7813f020619b41e6c0bf105503ae02f80e3003603ac1c8c5af07221b4436e83c187f218621c8c5af05a6164c1e7873481d7017c00d8391020e03ac36e81030d9203e41e0860d00b10f061798677064b059c05c810c81d70c9402f85af003612e42c982f70d8613dc17680590afa03ac45743918b5e0e441e683c10b2619b439a881d05ee0ca438a819b1056029c37c43cf89a6156a1e0c2d707810f362d784d30fb6156c1e0c2d30cad0ee6330881d0da10ed61ae86e88723195c36e83fd05ae0b0a071c0e30036017c1c886db076a041c05f87650206110437843b58036017c33583fd05ae0eae16187648723006c02f8391020e2394370876d02060e6e1ae86f682070b34081423387f2060a0b0c16104650e4600d839105ae239433843918036017c472867107fa0e0e161876c86531b0c1c1865481c7038c00d805f072201641cd876908521a2c40683288737016400d805f07361db40f883a9909e1bda1cdc0590afa21021c8c2e907221da41c9c5730d810e4647282eb0eda1a440f8816701721c9437b40e38036038c02f438387fa0b0a071c2d301c60b0c3cd43498fd21db2071c3fd0ce200f6472866a8037006c1e5805f01c600f42d7834907f2186435543498b5e080c35541498f5e1aaa01ec01b01c600f40a483490d290d5e17982f106ab19cc2d281dc869301bc0f0805905e216920a4c05f01c6006c1768059007a052411d8227909e1a5a0a4c6a907f21a7c192891f044d00f600d805f01c616bc329813f0d2e0ff4354803d0d2a1aac30c869f02921a4c34182fb0ce505264338714807b006c02f80e30b5e0ff43f085550d55006e02f80e30b5e006c1fc86190292041c01e8825109a155c16c82ed00b20c4e42786f2807b017c00d80e30b5e0fe430c803d06920c4c02c434980be038c01e81490b5e006c1fc861905e60686148881b022f0774346403d81c6017c2d7801b07f218640a48621069a045c02c805f0b5e0fe430c834d007a1d940d0823b0afa0984322871f0de609dc40a87f905c221ec306889500d206442ff423b8aae0b241cf41a180be117c0d482590afa13dc1c986450b5214642d5823b117a082c29783830a720b040a582e08293038c02f85af00360fe430c8149104a133442685570cda0b5436e86f304de1e1c361850f02461b8a0a4c0e300be16bc00d83f90c320d340d0805902920c4e3db8764829316bc1fc834d029200f20d0c2f3022e1d9434681ad123505d60d2891a829316bc17c814905ee19543f085550d8505262d7823505fa)) (q (ReplayFast.packedGroup 6 0x1bd401680e10c96192439182610ed6012c3b3848301021cdc25f80850ede10f41ef83e50a860c8417682f908161a3c13b857d039e0ab42d4852503c62042042c76b0c9603840408737097e00b42c585b1010a1a3c0be843f0117236423940858b1616c42b882610e961c8c07a86130b52113428a808509f213ec36282e9081609dc43d82df11120b82042c5950a5e10341d3846e809700b407088e50ede10f41f2832105ee1b1401ec4bb035213dc24b403785aa199c05982d5009619a401e867105a60b24042866d0aaa13040b584830f5e00dc04580810435022e04582a5053a04a43e284a50a1a165c1eb855281670b5433582d5007a19c4151804b0cd2021416986530cda225c25d81a909ee01f41088496810b0b541f9808480fb12ec13081a901a2035c103866100c3144c0f1884480970b5401e867105a6194c22f83ef0b5e10f415182f705f21e9432a86510a86159402583230cd500f616a82d30ca60066193866c802b002401e80190eb2192c070802d08be0fc400a876f05f210f4347878f07be154422382a905ee1ab41a786c50ece012e12c84bb01a2012a010c40d0be5005601e800900321d640708571002a1bd401683f10c9623943b38285069e0f243c783e1081a0cd424e85a90fde144c156876b03c600aa00cc03d01660064030802d07ee0384066864f0d5e111c05c802080c300b4070858b07ee018403e86ab01731c740e586f880c30c6c1fb80e10742191c223802187be0084092846d103a1f6c2a280608043015c0278340803300f405981ff017200641fb80e1019a193c3b68555039208943c081bd0ed2180406e86c70042031a06ec26101a313dc0d4849704160d4429740cd8746150c3d240b983fe00f400c803d016603842c583f7002a02e403e8647050a1c640ea81c10d86182c27d838d0f1d00862a883df07c20d042368020817303842c583f7017223943b286430aaa08942b986c1018e09b42a88361055d031e12782a881732394378402180420492059c009007a00b4059875b074615543ab40b3805a1d5c0e4878a807b00540048667007a19ba013c3ef004d00f632c86630cba185c01e86710cda1554059856b073e131c334866105f20de432840b3807a19c41f783f30cd202163308453010e05b40fd40278fc619a200ac009004e02cc04287590d5a06ec1f88014810b02cc0138009010a02e41fb81bb0d5e01d40a840b98aae1d6c1d18014810b09fc2ab86b5001202cc0138571010a17541fb836f03760dca042c6a5010a1d5a059c0270cde194c001866c80b71c24336402784fe00240ff805b016602e43ac864b0ede038417b82a905da01bc3b580c3005a10f43c783e50fca0d3c01381db0426055c1878255096a12b41ad821a81870fc400c40b9816607fc2ab80b90746006205cc00900b602cc13f85570d6a07fc3ad876d01c217543d083f706de0aa42d984b7098e1da410d824f05ca1b1c0ed854d096a144c06b40b38012016c333866f0ce201d42778668811703a406a862a80eb0fbc11d405b80b601be2ab859880b701d40ff801900ea162c13f800900b6022c3ac80e107e201bc154408b84fe1ad409f807d06de1d5a02dc0750b160024045875900b61d9c3e686c4811709fc35a85710b1607fc1fe878b01c20aa44728765044a0b94127821b0a9a076c43484b480eb0024333866f007b00f43364071871204ba01ec5710b1600f42d987a3108219aa01ec3ef083a00f2037c34f01fe022c038405b84fe1ad407082a907e2093c08f80dd00ea0732004c0b300b60024037840a816700bc063405b8036016c08d80c3001202e4017805b018e006c32487230e96078414b80b3088214d429d82730dea038c3fb85a90d8a1dac28a81550ece06d42e184590709031e00d86de8187006c004802f0172016c36f86ad01320784463819b0fe61cdc28788d10ed5026636f87450d5900be017801b0dea016c02f8729001102264058842805f006c02d82f90d1e002400d802f0d5a0b1413f816701721dac2ac883a805f016c00d8009005e1bd407c832500bf0be4347402f8036022404c840b0afa1564391864b0c92017c22f82ab0012098402d858b020e0f2c1e180c30d1e110c128815b02ee09040fc85ab0b52116c2898515005e031c24184b5031a12b2063c7230c921d9c10f84bb04fa042408585e1021d00be1f581110092010c01740c3801215f40b380b9021a03dc04d85ab0b52059422c80c70e160f541c3814081330bb402d408980361daa042c6a30e1101f63d181c90b6501760f885b30b25002602d800900fa006c34782f900ba1b7a03ec0090199019613b857d06d221ea004c0d10012006c37a840b0c921c8c3a582770afa01f443d860d05be0b8404d85a90322026426f812d03d217842f185e90b72173c0af822900ca109c061814080fb0344205857d0036002437a82770e961c8c3248261102a21ec30682df05c216a40f2814d0132137c096807d018604e409b823f0b86000430185ed075e08a404484fd0402096a03ec01b00121bd4068840b0afa16a4090827705c2049c16f84df0442183404c887b102a19bc03e805b010a017a090c01b0d621b7a042c08501db0bdc36240858afa16a428985ab089a053407681e303fe1d2c391864b0c9208d41338257094205640418085047e0a0c063832b07a9) (ReplayFast.packedGroup 6 0xec18483070942014a020c287000e1cdc3b384b9003e005c3378019005a0fc410d82cb087a1e3c06f862303de08ac36284f70ed601bc24583b1068612d40ab83c7022a144c22e8471074e14a200bc0070cde006400a86df005a007c21e83f10f1e1ab402080470c46005c19a828907ca1b14053856e802f010415580070d5a1d9c25d8261002a1b7c3378019005a007c21e83f10f1e011c311818b0c921c8c14d82950ac6005c105404781be0cda020c0070cde006400a86df005a007c21e83f10f1e02b4030862303161cdc356874b0c921c8c13084bf052a081c10582750fee202c1238041008e116c3bd4061867a0182056c0070ece1cdc00386ad097a005436f801907961d2c32487230159007e06e80070ede006400f80b3066a13442b987e90d8a13a425440dd800e005436f80cd0166007c00380db84360dc2066c84b0de902ce00380a98ede01ae40c87e880c3037c1f2403b87e206142a183de803f001c3b78571002a1b7c337802d00320fc41e5845f0e96192439186ad003e1d9c01b868f0ffe036c21f840b0fd216441f287a707120ce41e3865f05de1364362842d08b21ef201bc5710fd216440a785a90712136c0548836803f001c472876e8033001c008c0090eb1001e0038019006e01ac00882d70742133c38e8541005a1f443b685730652071c3f584a2802301ac01b8015000e0064059802d0022007c34b86ab0aaa1ebc26084830b5e1abc2b8862f0436202403085a8803f02cc0168019003e16bc04287af0e8e1c7c379873504c212fc40485b501f603f401d820b03360694361850f02fe10d434284a6803f02cc0168019019a133419a80d70eda15543d78483100a1f640cd80dd086610ec23585e506d61424270801f03ae065425640dd83b20f9206bc0210fd607f2066c0d70eda155426084830436033206bc02d08be0f2c10d809d01a315542608483019b228c25582530197138442f409d82e615c4322871f06920a4c3094011816600b400c8557059e1e7c0e181c900421c7c3a3857100f200b422f83cb109215cc28a86c30022184c3f485910816116427c82710f0a0b8409d842c810b10f42d788250a860cb2008c78f050e032400880cb0a3a14842728085057d00463c782870192032c2a680110a1208b2008c3c706f60f9406f831d013a0042065c3dd0932154a064c5490b0a161c05cc37b07b902ce00c8695005a1b743d785af102e1b84036c5710b52144c3f484e90a460c42035c037000e006401680b300da1da403586a905ae01f2035c06d002a001c01b806b005a02cc3b485af0baa1bc421e80190eca15542a583a30c02098440481e3010215fc2c086b7057604643e04081887a05fc23484e90a9a14ac10d887080db02cc0038037005a006403682d707421db403ec5af087a0f3c040839e80db0054003803700d602cc0168019017203243578697019601f402ac43d0b5e015440386b70faa01b40bf40cb8b4a212a01dc041007503260d6802d0ffe102c061c1530976098437986f70b5e152c37482f101a21aca05cc02d0796155c2ea82cf0f3e16bc25b874f0e4e1934357876d044a1ce4056c261035a0a5414d8859040e09cc13a87f71016010402382470192116c05640b3800e00dc05983a10e9902ce00a8007006e01ac47286a90e861c6c320802d0123117c1e583b6810b15342a482ef026501ae00c86db005a239437085af087a01ac16b83cf107e02062a1853f08d101ae01688e50dc216bc21e85d50d92006434a86dd0aaa152c1dc84bb04c200b436986cd01a203d447480690d9609dc2be887b05c20b7c2d581e5089a1024114847308de17b40c0836d06fa0ef201bc007003200dc016801b00d602043ad85af0f5e1d5a040c01b005a02042b8801b0e261cec31c845f075901ae00d801900d61bb43aa815301031a9416b83be80d7006c01682cf00d61d540e4875680d7006c1678557005a0e8c472875a80b7006c3ab4037802a009e00486d680330ff40164007802a195c00c8653004e00dc338866d0992006c33385550aca16bc334845300b6196403e8055000e01ac1ef4007888a001c244880903c61fd42d6407d814e110201bc0270032194c32b857111ca19ac26784230cb220242d4866d03c6144c2aa8796804f00643298657004e19c400d866707de19a40b1801b0cce185c32e866307de19a41f98661006e196406581ae806f0fcc10d8557059a099433684c903ea1c1c39e80a1042e18aa013c01b004e199a00cc65703fe00dc00c867100fa0b64040841d0cd90206335807d02a6196203ec01b0cce01f433480b304c202042228437000e141c24283d30cc216ec25f8513062219b2040c0b30036199c130807d0cd219b420e87af010212fc3308805065a239c0484081890613042ab80810a260c4425685970a1a141c15b808481030f64040852a816701f433481ff10ea114c47a407d8aae16bc2b2807d098219b2042c791000d01f600d86670b5e10f40ff866b10ea19b42a587ff0cb6160c17884690caa153403e40818cc213a40fe404b8702028a01bc6570036199c040804b006d02062aa866c80970fbc334845307e6086c2d6866d0a26120c26084aa806f07fc43a801b0cce0fbc334866b0ffe196c22983f30cc2239433880870f7a05b406240158012005401b87590cde0b1c16887b30186))) (q (q (ReplayFast.packedGroup 6 0xfbc2aa84230ae2086c04f808d8aaa01cc45186150b0a023203cc03b008e0fbc02584cf084601e4036409d86ba19e203cc3d10009012e036803b000a012c205807903da1ffa038c2710ae20b8430987850fd21f2c0a58409015601c203cc2710ae201e409a86ab0e3e19143ff819f03560b84309878502961024055830a8097011c1f7803b000a041c036829100960b6420e845f07960274355404b87de155c05184c10906107410d84b10572120c26085570095028e2b9807905de1b0a03cc6ab0e8e1c7c32280370d1901b602383ef0ae200ec002806d099e108c03c840b01661b2436e8555014502ce1f784cf0846041c02882d303c6107404bc87b0de501e603c83ef099e02c42b886dd0aaa120c40185a90a2618b4308808d8792025a03cc3ef099e108c0e582d305020aa420e80a701ce1bcc43e868c80db00ec002808d081601e42b8806d0d2e1aac2aa84c10147120c0bd406d80da0c4a048c261090613042aa8049097e02443e34079811a011c1f7803b000a041c2ab80790da21a5440b8049097e1b7426084830fe20246104819b03c61e0a03cc03b05921074355803b0592107445884b70aae01e413f8047000a024436181d1018e03a406a8377090e090c0f18735009209841044091846a0a2a046c0470076001404683ef020e028c16c80908147028c174806d015b15cc349406d84c201b2051c1f705d21b0a046c0470076155c0468627015a1b742608483043618d405140b18b0a161c064843b10f102b61f78091883a1b72046c3ef05921074174828a811716cc4754047808e0024044c7e30ea5011e01d8005020e011c00d808b01120062045c01b0d4a006c397801b04c2212425f85130eae1fa4274831080c3159c24680ab0bb1011e02380090dae0b4c03040898206016a023c0470107002403fc26100da1d5a030c3590ead011e00486a48083006c36b403b800a00ec02080470d5e01841cd80778b661ddc3b640618082011c01d8015000a01dc20586af00c21bdc033825c80ef010401d8769002a011c357806503661b1c00280610dee01ae03382ef0d21019e05b844080cb018442586f680c30fbc384876c808f00ec0208739000a0124023402d805a0f7a023c7690e7212f40d682610415010601d8005008e239407586a90082001408381030ec901760d181b5036602dc14b87e906a6053c13a81b680af1f8c1ae86ee808f00ec002801511ca1ccc023875d00a7114c1ba40478e861c6c3208090807700ec3708015000a011c35782d300a61bdc07c80570b461d8a02bc3ef0705014e01d86e1008e1abc02e876c808f00ec00280470dee1ce407c864d0e4e1d3c3b48261009f012425e820903ce04440b78161112a09ea026c2590415011e01d8739000a1da425e82370dc100ee47286db002a00ec354804105a60fbc1d5403b807601063f1875c80771ccc002804900761a2c17a83928077059c01d83450de100ee1f78557059222c425b8186804b00941af4033887e1e9c016c3dd004a034c18c402b8d921b64010c0f90b45007e3f1875e80330d74376401781f202241f482b2802b0024410400788661baa002c0170336001c33780150dbe00b400c83f10c96001400f843d0f1e011c311802b0d5a015c01087670366014c36286f50066102c3b584cb04c61284306811d088100ce01683f1087a011c3c7803b0c4500ae36f87f3034a0cd414486c4803f001400b819b000e19bc016801907e2192c3b7801f0d5a01ac010c33509a21f1403f88ee803f001400b819b000e19bc00a86df005a00641f8864b0fe6069401083350d8a018406786ba800b001c0028041009e1ab400f8007002a006436f80050082013c356866f005a0fc421e804d090e00ac03286f50816062c00b86490e461b140d880328057001c02786ad000a19bc00c80150dbe00b41f88041087a0134243801703360a3406d86f51012078c1188199045e147c3b584c50055013e003866f0032005436f802d07e20014020843d009a062c00b86490e46069436282f105f6102c347857d04e21fe4170809b0b52137c114812b091a17aa020c019000a005c0cd80070cde00b43b78041009e0104003876f00320014337802d07e20134243876b098a18fc3f44065800e005c0cd866f059607bc0378242809f10cc21d865f090a1dac26284a30a2202fa026c0610f1e188a020c0070b62005436f876f0cde00b400c83f10e96192439186ad004200dc347817d0115008600380210edd001600b819b000e19bc00a86df005a00641f886490e461d9c3f981b3036a068c35686c5016610f43c782f10816001437a80338136183403280fb089d001632582cb04361dac03781f503be04040208005009e01340198215010609340c4403b83721daa00fc1550ed5005e00a80070dbe033400f80170076014e003866f00ae0064016843d07e21e3c02382cb00ce192c029876b016221b4109406782f203ba029c0070cde0064016843d07e21e3c023862303de0e3c165864b0ed601bc1d881f302ae01dc1e384a10776023201dc017000e086c1b8801f002e001c3378019005a0fc410d82cb087a1e3c325803b0ed601bc0fa81df02020104002804f01be009401981250aa212d4250825500cd0106311821309160c3c12a84b48077001c337801705960064016801f087a0fc432582870082) (ReplayFast.packedGroup 6 0x14e4162806f03ea124c45d8698801b0034205857d00061d9c39b86ad097a0014024821b09ae09843b585a907d20822006c01f00061ab4002800b0dbe1fcc0ee811a80170bb400f4003801600bc006801f000a000c00980170816005c027801d0086014c13888430ddd007610d81c51159005e00e84cf002e133c10d83d10aaa120c40188a3011a048c0b4401784361b2400b86dc803b086c0e280348027003400184cf0016086c017801f000a16bc1f7843d00e2030447585650102150c0bf87a507ba143424f801308160bf40a28479077a023c04a821903c6025a009c3ef0b5e133c2b285430f4a029c475821b00260d742d788eb017d004e17986c910fa19da001c00b001a007c002801d0006102c009857d03fe013c01d813504ba1a72009c1070aae0b341328885059a155c10d875f099207d4383873d042e0284009404f90521b6201dc35d0d921bbc01d8678800700d4001804f0087010c374404f8006014c36c86ef00ce012e179868880870d7436840358e6a014c3af401d801600bc006801f000a16bc1f7807d059a00d400e80378626102a01ac5550992159200ec3ef00fa0b342d7858305e6022c17885430aca132437980f9003a16d436d401d8dba1a3404f86c28017007c006802f000a041c10d801d099e01440e581e3006a05a4176840b0016025c2aa833a8017155c005804a803b007c006802f003a0014176840b1166007410d8043006e221426480170ddd00de17b80368087086c17b8037099211da01bc7650d8612e427b825f10c61d7a00ec2d3003a0fbc03e402f805e003410d801b019a001408387570206132400b86ec805f00dc00682d3000a041c20182c3005e1d5a01bc00d003e16bc2c9805a801b007c0028037009e102c03b800d116615f43f380910ebd003603a85af001a0fbc21e87af010205fc28780430e6902062a4857f0b0202e2006c01b001901d603a8081019601d40644081815e020203ac0bd0436003403a82f902d61cd42be80490d1a059c049400d843600343ab404f809e01de03b86a702e21a9c22980870d3d01de00d86a50b5e0fbc0a4404f84360bb4059804f00ee1b44398835d08a61ba42ab87350982120c1b184aa80ef013c03b8261097e012410581a501220bc4361404f8b5e0bcc1f782f10f5e010c368868101461ae2021c7c7056a1b7201bc01f000a00dc2058043009e1a7c36887b70e65033608286d6809f010c02780cd00a61a9a066c04900ee098444288590eb9013e021801b009e1a54352805587de1e143ff80a700aa1692027c0430092013c21e83ef0b5e15f4049815b07fd013e00d86d70f6e1d52021c043009e032e4598075109e1ba2027c04f0666013c064c2f9009215f441a826102221ec407c869c809f010c17c8075044e01d42be8601009209842e4809302ce1a2c30d867d0cf203e40274093887a0fbc2d785ab02261134053847308de201c1c580930779010e0218080818f006c3a940af8036031a040c01b0e5d010e00d86a50c0201243ab8555109e0cc4376403b88a602dc3fb8296806f00ec17680810796162c01b869f0da21cac38786330e661cc43008261035a114c0b881dd0416010c057407780a61b6201bc2f305e200dc03b8354806f00dc0a340818b0616bc1f7808b05e2150c2b284b705e6135404086d10e661a0404f86b88103160c04083570d29020602482610412078c040403b85da006c352803b0dad031e0298752817f01c437940b380361a9436b82f305e21a1c35e80a3816e15ba04fc1b303b901de0d3826100ed022e2d785dc80ef012410581ad0bbe1d7405b826880771d540d682f303ba1a1a01bc6950db612f4024802c803f007c01b86f5000a00ec39b821b00ee00c601880170ed501de002876f0e461bd407c835d0dbe1924356804902221dac0b3868f0492005c25b80f0806f007c01d80db006d01662b9876e806f01dc1e5801f0ede00dc2058737000a1ab4024874b0c921c8c10d80590d8a022c34782f5008e1b7a045c005009215c43a586490e46059c08880f30c2616a405a811308b215c43f485f30712136c09d860305c60b840c985c280b315c412c88850c2616a422c851300f2027c3f485f304f20e242164037803e1ab43b7874b0c921c8c02c86df006e1a3c002874b0c921c8c46687870f7a15bc139827508b202ec2e1808b0fd1016600f829105ba016400f8737000a086c024876f0ae21d2c324872304b2184c2d484590a2601e404f82eb0d1d027e12c8167016a044408980f30b86022c2ca842b027a180c26f823881171414278860280f306743be8205096e0f143b54077803e0042036c7e30ec1013602e81dc8077007c054402d8352013200fc0050076007c03c802d020e01dc37b835d01f201b43704079803e00ec01680090eb6086c3b68071899e0fbc2aa848305860cfc45184ab041a032a016c01f0d5e007c39c803b000a02443b6401f807600140168071003d01ce42786ee80e3022c3f181070dde03e41ae86d900db01440f182b28097133c21181cb02ba0f6c07480d5063e1292023c78904e215c418b8070803f00b401d821b008e034400f4047843615c42ab801f0982120c45b402d808e00ec002806d009601e404f840b0f12133c24188030aaa0fbc211821b013a01cc19f862f087e185401a83c90059027e26784831006)) (q (ReplayFast.packedGroup 6 0x74435d40138006003436f8001001600443b783ed00250036000800300160044003833507da192c002800d0d8a1aec0e981bf0336188c0ee83c900661a3a003c3ed0a9a12140038770802713ec2ca840d0ee20f241a788050ed5004600180a8801b000c02c400b80060042004c54d09160092001c00900060004002800b001a0064009802b002a005c442840b05e600ea00bc6ef00361d7200ac3f309a6005c00a401b909611040d980b70d7e0bec344401980120bb42058885000a000c00482ed081601cc006c00100160024001818307e6031c46a8012801700240008005020e00341f9800b099a005c2b2856d0aae244c37e40178b3e16840fe400b8012000c002800b002e00ac00c801b00421a5a00dc0050ea20bc417980210d66028c33c40178012000c00282ed08162214039400b800200341f98009000a155c00b80190036009c00586a9110a102c17882f30d26027c339400b800a007c3a8817105e216940ee800b0189009e00d8001002e006400484c7003f00140138750803700040068017003200140b883cb00120d3434a86db0da61b34442845308160bcc0a386770352096405a841304d612ec27b8069065e125a00cc00900060014353875d0db206b43ff81dd0096102a00bc001001a0fcc004800305da22c420584c711590036001800d00270414020400d8006031c46a80088017114c2b780a7052a118c29a853b081a1f9447040098006000400485b3001613340068013019a0fcc00ac54b066a15b42b2834b06ce083c37e40138002000c2d9800b001a00243d683f301121d6a006c0010016133400185b3000a041c0068291020a0fcc2b685650aae0b62006c001000616cc00584cd000a00341f9856d0aca155c37e82a100550036004875b00fe1a92005c0030b660004002800d09a6002c08283f30a96108c02b876c801b000c2d98001002a152c005800d0ed9002e00185b3000200542a5800b081600b43b6400b8dba0ba43b68013003d000e00083f9003216bc30c801b000602143ab400380020fe400c85af0c320014001800b04660f42005c00b00020fe400c85af0c32001400180270816005c17d81a100a9005e3b280170d85009e17882f30b4a045a005c00107f2002c00cc0030522000400c8027005e00c426982ff0602071c21f87c50a9a0cb2018c031000200640018291004e00bc32782330dee001401a806b060900d619a84d3087e0f8c3df8865065a034c18e40318002006406b802f805e1da40018019004e01940d986c7000208cc37b81ff000a01ac033825d081500be0008027046607fc002800302e600bc023840a805f05cc2b9802f05de027403381dd0de21b94314805c805f0d7435940278002009c266801900060a4401786af006210fc19681fd0a9a1f1401a823d05fd00d619a87bf014e0bbc10e403180020a4418280310ed900be00c800101ae009e00080050032000c00687690d5e06b43ff81dd08161a4417786c701861db42ab84c706050036002800d081623943a18046801b0034350861f0d361aa4026867305de02b2006c2b111ca19043a187e90ae613e4360800d05de1a2a00cc01b0eb6000c00d800508be000401386a504660062013c5710e261cec31c83ac801b13b40a78061106d000e0018001001a16bc2a586dd0006000400685af0a960fe4002823b05da00da006c0010006003401384cd006a10fc017832d03fa0bfc2a6823d0f8900d600083050dba00c619a8805047a1f62017c3f901620cd4266843f0f7e0cb40fe80e50286034c2a685510c221f140cb819505ce080c36e40278dc2239436d400d80020fe40068335004e0a8415385610495009e26683f90dfa23bc151824a801b0034205800500020fe4013876d098e22c41d4402780020fe4013402d8afa0362013c57d000200144208765098e22c442786f0801b0ba40068063003f2394360400d8002003416982250eda004e3e68764801b000412f85730ed21abc27b84bb035200b4297849700720e9c19088610ed9000e00083f90006002e2d780090c321d5a001c001004e0024001875b00fe1a9416982250ead000e001840b0afa00243ad88410ea9000e00182ed004d000e001802705d2002435e40038006002c11a800107f204d418280090eb6020c35287570aaa2172005c01b0eb61f343aa4003804e0bac00486868003000c00986df0016102c00f87370e961c8c00280010d8a0bec34780b702ce09c42be81dd05be16a401f8113021a09140c78045076500060008003001a086c01780048003002c205800300261b7c138857d04361cdc3248723000a1ab40248259034a15bc20880ab0176144c03c884305be0814000822303d5004e0028003003e0be434782f70d8a003410d80130d5a00be01883710de9004e005840b0afa000c00281670b52144c39b821b0c921c8c0248259016a01e4088884f01e600042f3809b097e043a005c0030016007c17882f30d1e000c36f8005016e1b14006821b013200c407186f4801b000c3b3800d0dbe001432487230026102c2be8271002e0b7c04d85a90f0a1ffc28a80ab0176068c30e401d8d8a005e0d987fe8027000c3b3800d0dbe007c002800305e20bcc362809f0d1d0036005840b00061cdc3b3876b0972007c00686490e46001408382f705f21b14347825f09ee213c0e786f504da) (q (ReplayFast.packedGroup 4 0x1421b8475083212143e98130800b002c0008003002a1d9c19a800d000a1d841f680070ee20f9400983c7014e1b7c20c856f0021001600180090dea008400240158006004c36f80090dea001400a80670d1d004e00180090dea0034176840b04ee003e42180048013000c004800b001a000400786c5000a041c00980a50ec1003e001800f0dbe00140838001001a002c0048013046a1d84229888508160bcc34780b70132134405b8171066a07740cd88050226119c1a58364801f00140838001000600340058009001e004e19a843d07da001c3b883e50aa2150c1e483c70832129c1a3834f00460b6c31181951175002600180090d1e1d9c00986df002b003400182f305f6007420540138006003402f800980061d9c0028009001e1b7c05b8785081600340018005013e01ea007c0030ec22354006400980060034002876700121b7c05b809f0f0a1b14178840a80130034001800904be03b2004c003001a03b40018767001a0bb4205800504fe0004001800d001600541f6843d08be192c2be809b0b5216ac3b5806f0a2600242a983c908b6004c416800f066e13fa00ac3ed087a15242fc83a4802713dc25b84cb0a5e1ab40d4803d04160dfc0144011868e1ab2006c0030ede01b4005800300020fb40088335000e003436f80130d8a) (ReplayFast.packedGroup 1 0x6002437a800d00021b1417b86df04de003a000c00b0002000c00a8767001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok830429 : (runProg 6 (evenMask 217) (s830429,get4 s830429 0) p830429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h44 h51 h56 h58 h63 h94 h122 h160
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := posOk (f:=f) (i:=160) ((endpointIff z 31 (by decide)).mpr h160)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u130 := (R Z3330 u207 207)
  have u136 := (R Z3395 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s830429 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z973,(R Z2270 u107 107),Z3668⟩,⟨(R u71 Z332 71),(R u121 Z1268 121),(R Z2511 u51 51),Z3968⟩,⟨Z525,(R (R u94 Z1549 94) u96 96),Z2771,Z4055⟩,⟨Z802,(R u37 Z1907 37),(R u121 Z3137 121),Z802⟩⟩,⟨⟨(R u65 Z65 65),Z1023,Z2344,Z3900⟩,⟨(R u65 Z428 65),(R u94 Z1325 94),(R Z2588 u122 122),Z3988⟩,⟨Z596,Z1712,(R (R Z2857 u120 120) u127 127),(R Z4094 u51 51)⟩,⟨Z868,(R u101 (R u71 Z1997 71) 101),(R u94 Z3200 94),Z868⟩⟩,⟨⟨Z157,Z1129,Z2369,Z3927⟩,⟨Z457,Z1391,Z2675,Z4011⟩,⟨(R (R Z678 u30 30) u142 142),Z1761,(R u121 Z2936 121),Z4119⟩,⟨Z899,Z2064,Z3325,Z899⟩⟩,⟨⟨Z258,(R u56 (R u32 Z1200 32) 56),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3948⟩,⟨Z482,(R (R (R Z1470 u30 30) u31 31) u157 157),(R u101 Z2729 101),Z4032⟩,⟨(R u32 Z764 32),Z1860,Z3096,(R Z4150 u60 60)⟩,⟨Z916,(R Z2167 u122 122),Z3500,Z916⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z995 u28 28) u148 148),(R u37 Z2291 37),Z3746⟩,⟨(R Z360 u136 136),(R u121 Z1276 121),(R u121 Z2525 121),Z3973⟩,⟨Z548,Z1591,Z2786,(R Z4060 u51 51)⟩,⟨(R Z810 u96 96),(R u37 Z1913 37),(R Z3155 u127 127),(R Z810 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1046 u5 5),Z2348,Z3905⟩,⟨Z441,(R Z1338 u122 122),(R Z2593 u122 122),Z3993⟩,⟨Z602,Z1728,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4100⟩,⟨Z877,(R u56 Z2023 56),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191),Z877⟩⟩,⟨⟨Z161,(R u71 Z1161 71),Z2374,(R Z3933 u60 60)⟩,⟨Z462,Z1424,Z2682,Z4017⟩,⟨(R u7 Z716 7),Z1814,(R u121 Z2940 121),(R Z4123 u51 51)⟩,⟨Z904,(R u121 Z2100 121),Z3373,Z904⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1232 u96 96) u120 120),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3953⟩,⟨Z486,(R u94 Z1531 94),Z2753,Z4038⟩,⟨(R u32 Z772 32),Z1869,(R Z3101 u122 122),Z4156⟩,⟨(R Z940 u51 51),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3519,(R Z940 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1011,Z2332,Z3854⟩,⟨(R u71 Z368 71),Z1288,(R (R Z2562 u58 58) u178 178),Z3978⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2798,Z4082⟩,⟨(R u1 Z823 1),(R u101 Z1938 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u1 Z823 1)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1067,Z2354,Z3914⟩,⟨Z447,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2644,Z3999⟩,⟨Z631,Z1749,(R u57 Z2923 57),Z4107⟩,⟨Z881,(R u56 Z2028 56),(R (R (R Z3312 u96 96) u120 120) u127 127),Z881⟩⟩,⟨⟨Z183,(R u71 Z1172 71),(R u63 Z2385 63),Z3939⟩,⟨Z472,Z1434,Z2689,Z4022⟩,⟨(R u71 Z739 71),Z1831,(R u121 Z2944 121),Z4129⟩,⟨Z908,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3386,Z908⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1242 57),Z2483,Z3958⟩,⟨Z496,(R u94 Z1535 94),Z2762,Z4044⟩,⟨(R u32 Z777 32),(R u101 Z1892 101),(R u63 (R u57 Z3106 57) 63),(R u32 Z777 32)⟩,⟨Z947,Z2262,Z3613,Z947⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1019,Z2339,Z3896⟩,⟨(R u1 Z398 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2570,Z3983⟩,⟨Z584,(R u101 (R u65 Z1692 65) 101),(R u63 (R u56 Z2815 56) 63),Z4090⟩,⟨Z859,(R u37 (R u7 Z1971 7) 37),(R u94 Z3188 94),Z859⟩⟩,⟨⟨Z141,(R (R Z1100 u30 30) u150 150),Z2362,Z3921⟩,⟨Z453,Z1372,(R u56 Z2659 56),Z4005⟩,⟨Z657,Z1755,(R u57 Z2927 57),Z4112⟩,⟨Z891,Z2033,Z3319,Z891⟩⟩,⟨⟨Z188,(R u32 Z1193 32),(R u63 (R u43 Z2394 43) 63),Z3943⟩,⟨Z478,(R Z1441 u96 96),Z2700,Z4027⟩,⟨Z754,Z1846,(R u121 Z3040 121),(R Z4137 u60 60)⟩,⟨Z912,Z2154,Z3445,Z912⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1250 57),Z2487,Z3963⟩,⟨(R u43 Z503 43),(R u94 Z1545 94),(R u56 Z2767 56),Z4051⟩,⟨Z791,(R u101 Z1899 101),(R u63 (R u57 Z3116 57) 63),Z791⟩,⟨Z961,Z2266,Z3661,Z961⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z974,(R Z2271 u107 107),Z3670⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1270 121),(R u121 Z2516 121),Z3969⟩,⟨(R Z541 u107 107),(R (R u94 Z1550 94) u96 96),Z2772,Z4056⟩,⟨(R Z805 u96 96),(R u37 Z1909 37),(R u121 Z3138 121),(R Z805 u96 96)⟩⟩,⟨⟨(R u65 Z69 65),Z1025,Z2345,Z3902⟩,⟨(R u65 Z431 65),(R u94 Z1326 94),(R Z2589 u122 122),Z3989⟩,⟨Z597,Z1724,(R u56 Z2860 56),(R Z4097 u60 60)⟩,⟨Z873,(R u101 (R u71 Z1999 71) 101),(R u94 Z3204 94),Z873⟩⟩,⟨⟨Z158,(R u7 Z1139 7),Z2371,Z3928⟩,⟨Z458,Z1392,Z2676,(R Z4012 u51 51)⟩,⟨(R u94 Z684 94),Z1765,(R u121 Z2937 121),Z4120⟩,⟨Z901,(R u57 (R u43 Z2067 43) 57),Z3327,Z901⟩⟩,⟨⟨Z261,Z1209,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3949⟩,⟨Z483,(R (R (R Z1471 u30 30) u31 31) u157 157),(R u101 Z2740 101),Z4034⟩,⟨(R u32 Z768 32),Z1865,Z3097,Z4151⟩,⟨Z917,(R Z2168 u122 122),Z3501,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z996 u28 28) u148 148),(R u101 Z2313 101),Z3756⟩,⟨(R u71 Z365 71),(R u121 Z1277 121),(R u121 Z2529 121),Z3974⟩,⟨(R (R Z567 u28 28) u140 140),(R (R Z1601 u96 96) u127 127),Z2788,(R Z4062 u60 60)⟩,⟨Z811,(R u101 Z1932 101),Z3158,Z811⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1054,Z2349,Z3906⟩,⟨Z443,Z1341,Z2641,(R Z3994 u51 51)⟩,⟨Z605,Z1730,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4103⟩,⟨Z878,(R u56 Z2025 56),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191),Z878⟩⟩,⟨⟨Z163,(R u71 Z1163 71),Z2380,(R Z3934 u60 60)⟩,⟨Z467,Z1428,Z2683,Z4018⟩,⟨(R u7 Z720 7),(R Z1817 u107 107),(R u121 Z2941 121),(R Z4126 u60 60)⟩,⟨Z905,Z2117,Z3382,Z905⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1234 u96 96) u120 120),Z2475,Z3954⟩,⟨Z487,(R u94 Z1532 94),(R u56 Z2754 56),Z4040⟩,⟨Z773,Z1870,(R Z3102 u122 122),(R (R Z4159 u51 51) u60 60)⟩,⟨(R Z943 u51 51),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3521,(R Z943 u51 51)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1012,Z2333,Z3866⟩,⟨(R u71 Z369 71),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R Z2563 u58 58) u178 178),Z3980⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2806,Z4085⟩,⟨(R u1 Z828 1),Z1957,(R (R (R Z3183 u30 30) u58 58) u190 190),(R u1 Z828 1)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1075 u69 69),Z2356,Z3915⟩,⟨Z450,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2645,Z4000⟩,⟨(R Z647 u69 69),Z1750,(R u57 Z2924 57),Z4108⟩,⟨Z882,Z2029,(R (R (R Z3314 u96 96) u120 120) u127 127),Z882⟩⟩,⟨⟨Z184,(R u71 Z1174 71),(R u63 (R u43 Z2388 43) 63),Z3940⟩,⟨Z473,Z1435,Z2693,Z4023⟩,⟨(R u71 Z740 71),(R (R Z1839 u44 44) u164 164),(R (R u121 Z2945 121) u122 122),Z4133⟩,⟨Z909,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3388,Z909⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1244 57),Z2484,Z3960⟩,⟨(R u43 Z497 43),(R u94 Z1536 94),(R u56 Z2764 56),(R Z4045 u51 51)⟩,⟨(R u32 Z778 32),(R u101 Z1895 101),(R u57 Z3110 57),(R u32 Z778 32)⟩,⟨Z948,Z2263,Z3632,Z948⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1020,Z2340,Z3897⟩,⟨(R Z410 u137 137),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2579,Z3985⟩,⟨Z593,(R u101 (R u65 Z1698 65) 101),(R u63 Z2821 63),Z4091⟩,⟨Z864,(R u37 (R u7 Z1973 7) 37),(R u94 Z3193 94),Z864⟩⟩,⟨⟨Z153,(R (R Z1102 u30 30) u150 150),Z2366,Z3922⟩,⟨Z454,Z1388,(R u56 Z2660 56),Z4007⟩,⟨Z659,Z1756,(R u57 Z2928 57),Z4114⟩,⟨Z892,Z2055,Z3321,Z892⟩⟩,⟨⟨Z189,Z1194,(R u63 (R u43 Z2401 43) 63),Z3944⟩,⟨Z479,(R Z1446 u96 96),(R u37 Z2703 37),Z4028⟩,⟨Z758,Z1847,Z3085,Z4138⟩,⟨Z913,Z2158,Z3446,Z913⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z1251 57),Z2488,Z3964⟩,⟨(R u43 Z509 43),(R u94 Z1546 94),(R u56 Z2768 56),Z4052⟩,⟨Z795,(R u101 (R Z1904 u69 69) 101),(R u63 (R u57 Z3117 57) 63),Z795⟩,⟨Z964,Z2267,Z3663,Z964⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z991 u28 28) u148 148),(R u37 Z2278 37),Z3689⟩,⟨Z334,(R u121 Z1271 121),(R u121 Z2519 121),Z3970⟩,⟨(R Z545 u107 107),(R (R u94 Z1552 94) u96 96),Z2773,Z4058⟩,⟨(R Z807 u96 96),(R u37 Z1910 37),(R u121 Z3149 121),(R Z807 u96 96)⟩⟩,⟨⟨(R u65 Z70 65),Z1028,Z2346,Z3903⟩,⟨Z436,Z1328,(R Z2591 u122 122),Z3990⟩,⟨Z598,Z1726,(R u56 Z2862 56),(R Z4098 u60 60)⟩,⟨Z875,(R u101 (R u71 Z2000 71) 101),(R Z3205 u122 122),Z875⟩⟩,⟨⟨Z159,(R u7 Z1145 7),Z2372,(R Z3929 u51 51)⟩,⟨Z459,Z1422,Z2677,(R Z4014 u60 60)⟩,⟨(R u94 Z690 94),(R Z1788 u51 51),(R u121 Z2938 121),Z4121⟩,⟨Z902,(R u57 Z2070 57),Z3328,Z902⟩⟩,⟨⟨Z264,Z1220,(R (R Z2459 u64 64) u176 176),Z3950⟩,⟨Z484,(R u94 Z1475 94),(R u101 Z2742 101),Z4036⟩,⟨Z769,Z1867,(R Z3099 u122 122),(R Z4153 u51 51)⟩,⟨Z919,(R Z2169 u122 122),Z3503,Z919⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z998,Z2329,Z3769⟩,⟨(R u71 Z366 71),(R u121 Z1279 121),(R u121 Z2532 121),(R Z3975 u51 51)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1602 u96 96) u127 127),Z2796,Z4063⟩,⟨(R u1 Z814 1),(R u101 Z1936 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z814 1)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1058,Z2351,Z3907⟩,⟨Z444,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2642,(R Z3996 u60 60)⟩,⟨Z609,Z1732,(R (R (R u56 Z2884 56) u64 64) u184 184),Z4104⟩,⟨Z879,Z2026,(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191),Z879⟩⟩,⟨⟨Z179,(R u71 Z1165 71),Z2382,Z3935⟩,⟨Z469,Z1429,Z2687,Z4020⟩,⟨(R u7 Z723 7),Z1818,(R u121 Z2942 121),(R Z4127 u60 60)⟩,⟨Z906,Z2126,Z3384,Z906⟩⟩,⟨⟨(R u7 Z304 7),Z1235,Z2477,(R Z3955 u51 51)⟩,⟨Z493,(R u94 Z1533 94),(R u56 Z2755 56),Z4041⟩,⟨(R u32 Z774 32),(R u37 (R Z1888 u5 5) 37),(R Z3104 u122 122),(R Z4160 u51 51)⟩,⟨Z944,Z2260,Z3524,Z944⟩⟩⟩,⟨⟨⟨Z35,Z1017,Z2335,Z3868⟩,⟨(R u71 Z370 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),Z3981⟩,⟨Z573,(R u37 (R u1 Z1677 1) 37),(R u63 (R u56 Z2808 56) 63),Z4086⟩,⟨(R u65 Z840 65),Z1958,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u65 Z840 65)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1076,Z2358,Z3918⟩,⟨Z451,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2646,Z4001⟩,⟨Z652,Z1752,(R u57 Z2925 57),(R Z4109 u51 51)⟩,⟨Z884,(R u56 Z2030 56),Z3317,Z884⟩⟩,⟨⟨Z185,(R u71 Z1175 71),(R u43 Z2389 43),Z3941⟩,⟨Z476,Z1436,(R Z2696 u120 120),Z4024⟩,⟨(R u71 Z742 71),(R (R Z1842 u44 44) u164 164),(R u121 Z3027 121),Z4134⟩,⟨Z910,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3390,Z910⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1245 57),Z2485,Z3961⟩,⟨Z499,(R u94 Z1543 94),(R u56 Z2765 56),(R Z4047 u60 60)⟩,⟨Z785,(R u101 Z1896 101),(R u57 Z3111 57),Z785⟩,⟨Z952,Z2264,Z3645,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1021,Z2341,Z3898⟩,⟨(R u65 Z415 65),Z1317,Z2583,Z3986⟩,⟨Z594,(R u101 (R u65 Z1703 65) 101),(R (R Z2853 u120 120) u127 127),Z4092⟩,⟨Z865,(R u37 (R u7 Z1974 7) 37),Z3198,Z865⟩⟩,⟨⟨Z155,(R u94 Z1120 94),Z2367,Z3925⟩,⟨Z455,Z1389,Z2663,Z4008⟩,⟨Z670,Z1758,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4115⟩,⟨Z895,(R Z2060 u120 120),Z3322,Z895⟩⟩,⟨⟨Z190,(R u56 Z1195 56),(R (R Z2434 u107 107) u127 127),Z3946⟩,⟨Z480,Z1447,(R u37 Z2710 37),(R Z4029 u51 51)⟩,⟨Z759,Z1849,Z3087,Z4147⟩,⟨Z914,(R Z2164 u122 122),Z3449,Z914⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1253 57),(R u57 Z2493 57),Z3966⟩,⟨(R u43 Z512 43),(R (R u94 Z1547 94) u96 96),(R u56 Z2769 56),Z4053⟩,⟨Z797,Z1905,(R u63 (R u57 Z3118 57) 63),Z797⟩,⟨Z969,Z2268,Z3665,Z969⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z992 u28 28) u148 148),(R u37 Z2285 37),Z3696⟩,⟨(R u7 Z338 7),(R u121 Z1274 121),(R u121 Z2523 121),Z3971⟩,⟨Z546,Z1590,Z2784,Z4059⟩,⟨(R Z808 u96 96),(R u37 Z1912 37),(R u121 Z3150 121),(R Z808 u96 96)⟩⟩,⟨⟨(R u65 Z71 65),Z1032,Z2347,Z3904⟩,⟨Z440,(R u94 Z1331 94),(R Z2592 u122 122),Z3992⟩,⟨Z599,Z1727,(R u56 Z2865 56),Z4099⟩,⟨Z876,Z2011,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z876⟩⟩,⟨⟨Z160,(R u7 Z1148 7),Z2373,(R Z3930 u51 51)⟩,⟨Z460,Z1423,Z2681,Z4015⟩,⟨Z700,(R Z1813 u107 107),(R u121 Z2939 121),(R Z4122 u51 51)⟩,⟨Z903,(R u121 Z2096 121),Z3359,Z903⟩⟩,⟨⟨Z267,(R (R Z1230 u96 96) u120 120),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3951⟩,⟨Z485,Z1499,Z2748,Z4037⟩,⟨(R u32 Z770 32),Z1868,(R Z3100 u122 122),(R Z4155 u60 60)⟩,⟨Z922,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3505,Z922⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1010,Z2330,Z3823⟩,⟨(R u71 Z367 71),(R u121 Z1280 121),Z2541,(R Z3977 u60 60)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1603 u96 96) u127 127),Z2797,Z4079⟩,⟨(R u1 Z817 1),(R u101 Z1937 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u1 Z817 1)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1060,Z2353,Z3908⟩,⟨Z446,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2643,Z3997⟩,⟨(R Z621 u5 5),Z1734,(R (R (R u56 Z2885 56) u64 64) u184 184),Z4105⟩,⟨Z880,(R u56 Z2027 56),Z3302,Z880⟩⟩,⟨⟨Z181,(R u71 Z1169 71),(R u43 Z2383 43),Z3936⟩,⟨Z470,Z1430,Z2688,Z4021⟩,⟨(R u71 Z736 71),Z1819,(R u121 Z2943 121),Z4128⟩,⟨Z907,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3385,Z907⟩⟩,⟨⟨(R u7 Z305 7),(R u57 Z1239 57),Z2482,(R Z3957 u60 60)⟩,⟨Z494,(R u94 Z1534 94),Z2758,Z4043⟩,⟨(R u32 Z775 32),(R u101 Z1889 101),Z3105,(R Z4165 u60 60)⟩,⟨Z945,Z2261,Z3525,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1018,Z2336,Z3895⟩,⟨(R u1 Z389 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z2567 u58 58) u178 178),Z3982⟩,⟨Z576,(R u37 (R u1 Z1678 1) 37),(R u56 Z2810 56),Z4089⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1962 7) 37),Z3186,(R u65 Z843 65)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1098 u30 30) u150 150),Z2361,Z3920⟩,⟨Z452,Z1369,Z2647,Z4004⟩,⟨Z653,Z1753,(R u57 Z2926 57),(R Z4111 u60 60)⟩,⟨Z887,(R u56 Z2031 56),Z3318,Z887⟩⟩,⟨⟨Z187,Z1177,(R u63 Z2392 63),Z3942⟩,⟨Z477,Z1440,(R Z2699 u120 120),Z4025⟩,⟨(R u71 Z748 71),(R (R Z1844 u44 44) u164 164),(R u121 Z3029 121),(R Z4135 u51 51)⟩,⟨Z911,Z2152,Z3412,Z911⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z1248 57),Z2486,Z3962⟩,⟨(R u43 Z500 43),(R u94 Z1544 94),(R u56 Z2766 56),Z4048⟩,⟨Z788,(R u101 Z1898 101),(R u57 Z3112 57),Z788⟩,⟨Z958,Z2265,Z3651,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1022,Z2342,Z3899⟩,⟨(R u65 Z424 65),(R u94 Z1319 94),Z2586,Z3987⟩,⟨Z595,(R u101 (R u65 Z1704 65) 101),(R (R Z2856 u120 120) u127 127),(R Z4093 u51 51)⟩,⟨Z866,(R u101 (R u71 Z1988 71) 101),(R u94 Z3199 94),Z866⟩⟩,⟨⟨Z156,Z1125,Z2368,Z3926⟩,⟨Z456,Z1390,(R u56 Z2666 56),Z4010⟩,⟨(R (R Z675 u30 30) u142 142),Z1760,(R u121 Z2935 121),Z4118⟩,⟨Z897,(R Z2061 u120 120),Z3324,Z897⟩⟩,⟨⟨Z247,(R u56 (R u32 Z1197 32) 56),Z2435,Z3947⟩,⟨Z481,(R (R (R Z1469 u30 30) u31 31) u157 157),(R u37 Z2716 37),(R Z4031 u60 60)⟩,⟨(R u32 Z761 32),Z1853,Z3095,(R Z4148 u51 51)⟩,⟨Z915,(R Z2166 u122 122),Z3488,Z915⟩⟩,⟨⟨(R u71 Z331 71),(R u121 Z1265 121),(R u57 Z2497 57),Z3967⟩,⟨Z522,(R (R u94 Z1548 94) u96 96),Z2770,Z4054⟩,⟨Z799,(R u37 Z1906 37),(R u121 Z3136 121),Z799⟩,⟨Z970,Z2269,Z3666,Z970⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p830429 ok830429)
