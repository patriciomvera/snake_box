import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11544002604) (lf 155653) (lf 155653)) (lf 216195324652584968) (lf 14698586323) (lf 1153054011597390000)) (node (node (lf 1695919) (lf 548928) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 14832853203) (lf 140754468946140)) (node (node (lf 963857191810515078) (lf 17046683727) (lf 963857191810515078) (lf 963857191810515078)) (lf 1126004372998013082) (lf 53332622835744) (lf 3227927)) (node (lf 53328528793625) (lf 876621) (lf 8255299691) (lf 3309935))) (node (node (node (lf 4630683653) (lf 17046929534) (lf 4630683653) (lf 4630683653)) (lf 58827831861283) (lf 121510599237829) (lf 16712130791)) (node (node (lf 10805715081) (lf 1695811) (lf 10805715081) (lf 10805715081)) (lf 11215841098488869093392) (lf 12839492372788973043788) (lf 9445881521099734106334)) (node (node (lf 1269787) (lf 139652339056726) (lf 1269787) (lf 1269787)) (lf 35738154827808) (lf 7181492323) (lf 3195179)) (node (lf 725166411895472272) (lf 1053962173398220994) (lf 13429788191944845393964) (lf 1105984))) (node (node (node (lf 22541666230281) (lf 138549740404776) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 122610110881991) (lf 8389615723)) (node (node (lf 12013707411) (lf 16644595832) (lf 12013707411) (lf 12013707411)) (lf 3959840787) (lf 139103053652125) (lf 1157564759124410592)) (node (node (lf 121506840682651) (lf 16644964472) (lf 121506840682651) (lf 121506840682651)) (lf 55530505183301) (lf 1876164) (lf 3211591)) (node (lf 12013887651) (lf 15906611405) (lf 139104127393965) (lf 15301640199))) (node (node (node (lf 112161730035853) (lf 139649520484396) (lf 112161730035853) (lf 112161730035853)) (lf 130303739125901) (lf 136904298930329) (lf 16846119099)) (node (node (lf 10537345173) (lf 14227767375) (lf 10537345173) (lf 10537345173)) (lf 311318) (lf 123710025195735) (lf 3211529)) (node (lf 6375596059) (lf 98531217821735768159698950) (lf 1108016365720617126) (lf 3178845)) (node (lf 56628003282983) (lf 53331750363153) (lf 140203907735783) (lf 10201071640)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 468400752277356552) (lf 14698569875) (lf 811091)) (node (node (lf 5435957261) (lf 1695808) (lf 5435957261) (lf 5435957261)) (lf 16040452263) (lf 14698569883) (lf 69827243663455)) (node (node (lf 18143619768329) (lf 125358553464916) (lf 18143619768329) (lf 18143619768329)) (lf 68723570860077) (lf 123709890961617) (lf 3244315)) (node (lf 53330676293657) (lf 876611) (lf 15906726059) (lf 3219847))) (node (node (node (lf 188423) (lf 11274838056) (lf 188423) (lf 188423)) (lf 10994736881380318601250) (lf 990910679573217476) (lf 16577781975)) (node (node (lf 14027071633) (lf 14228676692) (lf 14027071633) (lf 14027071633)) (lf 132503030849705) (lf 139103053766869) (lf 9445881518900173848766)) (node (node (lf 87421711769747) (lf 136354475212896) (lf 87421711769747) (lf 87421711769747)) (lf 4362469408) (lf 1876069) (lf 3178801)) (node (lf 1008894837687255184) (lf 7315529805) (lf 139104127639781) (lf 1597575))) (node (node (node (lf 79791760533807327459983364) (lf 11543273516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 33538124898341) (lf 9076770979996205891734) (lf 8523833435)) (node (node (lf 7748434236364146507923) (lf 17047249022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824099) (lf 1826911) (lf 3162371)) (node (node (lf 88521223348365) (lf 139654620758136) (lf 88521223348365) (lf 88521223348365)) (lf 55531042086981) (lf 61029808365639) (lf 3195211)) (node (lf 55528357404707) (lf 1695823) (lf 9298226494919463764140) (lf 1966087))) (node (node (node (lf 385055) (lf 12482838586) (lf 385055) (lf 385055)) (lf 1062946280693907596) (lf 1117015867454570648) (lf 68727732019261)) (node (node (lf 954848893111279762) (lf 15033172047) (lf 954848893111279762) (lf 954848893111279762)) (lf 136901614182553) (lf 140202699612375) (lf 3326221)) (node (lf 10805829783) (lf 44535120453701) (lf 66527500755017) (lf 3162463)) (node (lf 88859811084653856798556166) (lf 123709085556881) (lf 9372026984762365821102) (lf 10201194520)))) (node (node (node (node (lf 1597587) (lf 14228357204) (lf 1597587) (lf 1597587)) (lf 96768366002312) (lf 51132995624981) (lf 2056439)) (node (node (lf 3288604689) (lf 15301640256) (lf 3288604689) (lf 3288604689)) (lf 26941189365801) (lf 68725987057755) (lf 8523726942)) (node (node (lf 17593863946248) (lf 138552693194836) (lf 17593863946248) (lf 17593863946248)) (lf 1423205656265465900) (lf 8302034753247350751392) (lf 3277089)) (node (lf 10625756967207516225552) (lf 1679555) (lf 68726792478821) (lf 1278087))) (node (node (node (lf 1237127) (lf 13892911144) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 990910679573102740) (lf 141303956054201)) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 139103322218709) (lf 141304359002337)) (node (node (lf 120407060603027) (lf 16107995236) (lf 120407060603027) (lf 120407060603027)) (lf 581699) (lf 486445941139456068) (lf 3195197)) (node (lf 3422855203) (lf 7315628109) (lf 132507057823949) (lf 1105999))) (node (node (node (lf 92368641532038) (lf 116559775957036) (lf 92368641532038) (lf 92368641532038)) (lf 59927477755949) (lf 136903762043093) (lf 17114833147)) (node (node (lf 1243006692703223812) (lf 14362001480) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 12349489300) (lf 69825498701911) (lf 3227907)) (node (lf 990879889489084556) (lf 97926681079912863791333380) (lf 495453140528414758) (lf 3342667)) (node (lf 55528357404677) (lf 909391) (lf 69826438324271) (lf 16912449543))) (node (node (node (lf 1187975) (lf 117660227125306) (lf 1187975) (lf 1187975)) (lf 3288719403) (lf 6241869907) (lf 68727664902204)) (node (node (lf 47830433718291) (lf 15435874383) (lf 47830433718291) (lf 47830433718291)) (lf 549472143847866394) (lf 9371950412022486253726) (lf 3260687)) (node (lf 12819095707) (lf 468418346611163204) (lf 66527500738601) (lf 3318163)) (node (lf 783718705347707014) (lf 1728595) (lf 132507192107185) (lf 123155503644696)))) (node (node (node (node (lf 2483101701) (lf 15436316774) (lf 2483101701) (lf 2483101701)) (lf 32438747504683) (lf 50583239802900) (lf 2056371)) (node (node (lf 9731940489) (lf 16912449600) (lf 9731940489) (lf 9731940489)) (lf 26941055115281) (lf 68725987057741) (lf 141304358756543)) (node (node (lf 119309428072601) (lf 126458199326806) (lf 119309428072601) (lf 119309428072601)) (lf 139650796044462) (lf 9445746396616225063072) (lf 3309861)) (node (lf 88521223381137) (lf 1925327) (lf 68726792429613) (lf 11543830572))) (node (node (node (lf 13745036271621) (lf 125355600674856) (lf 13745036271621) (lf 13745036271621)) (lf 129205167022243) (lf 51682885648406) (lf 136905708208312)) (node (node (lf 5570224147) (lf 15436636262) (lf 5570224147) (lf 5570224147)) (lf 483379) (lf 139103322218653) (lf 141304224751857)) (node (node (lf 981871590655615122) (lf 16108011622) (lf 981871590655615122) (lf 981871590655615122)) (lf 1630403) (lf 486445941139210276) (lf 3326269)) (node (lf 6644129827) (lf 15906513101) (lf 132507057627309) (lf 14362001415))) (node (node (node (lf 112711552868493) (lf 126455380754476) (lf 112711552868493) (lf 112711552868493)) (lf 3984712917445207425036) (lf 136903762043033) (lf 17114816747)) (node (node (lf 117108257235091) (lf 1966152) (lf 117108257235091) (lf 117108257235091)) (lf 3422871575) (lf 69825364418591) (lf 3293443)) (node (lf 2214846491) (lf 1630279) (lf 135255904018598) (lf 3342673)) (node (lf 25841275035683) (lf 1958095) (lf 13503584176538449985582) (lf 10470227992))) (node (node (node (lf 1302663) (lf 16107651130) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 8255168603) (lf 141304224768237)) (node (node (lf 5838725143) (lf 16643981391) (lf 5838725143) (lf 5838725143)) (lf 105015911211163) (lf 53332689952801) (lf 3195157)) (node (lf 14966841503) (lf 468418346611146760) (lf 7449976939) (lf 3309933)) (node (lf 26940786663461) (lf 6107619411) (lf 1153054011731837104) (lf 136349643374616))))) (node (node (node (node (node (lf 286725) (lf 12483526714) (lf 286725) (lf 286725)) (lf 468400752277372964) (lf 14295916691) (lf 1007715)) (node (node (lf 927837191354318982) (lf 1597504) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 16846135515) (lf 139105000063196)) (node (node (lf 1253401) (lf 17047347326) (lf 1253401) (lf 1253401)) (lf 1126002723126591642) (lf 53332488618016) (lf 3277079)) (node (lf 53330676293663) (lf 745551) (lf 7449960491) (lf 3342703))) (node (node (node (lf 4630814725) (lf 94569274638376) (lf 4630814725) (lf 4630814725)) (lf 10994736874783114616866) (lf 121510599237781) (lf 16712130775)) (node (node (lf 11879456905) (lf 1597519) (lf 11879456905) (lf 11879456905)) (lf 11215908654132681342992) (lf 123709890978005) (lf 9445881521099734106302)) (node (node (lf 1270046982769172498) (lf 125359358771296) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 4362567728) (lf 6913024035) (lf 3260715)) (node (lf 1008894837821505688) (lf 1679437) (lf 132507057873125) (lf 548871))) (node (node (node (lf 40133852274697) (lf 139649252048936) (lf 40133852274697) (lf 40133852274697)) (lf 26941055131685) (lf 9076798002144061571270) (lf 8389615707)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 1532083) (lf 9298167940976811344076) (lf 1157564759124345056)) (node (node (lf 86322065875085) (lf 16913399932) (lf 86322065875085) (lf 86322065875085)) (lf 55531042054213) (lf 15839568068) (lf 3227975)) (node (lf 97867944738979) (lf 14832738445) (lf 9298240007368016167084) (lf 15301927012))) (node (node (node (lf 253969) (lf 12482773050) (lf 253969) (lf 253969)) (lf 130304007577741) (lf 1117015867454570708) (lf 9372081034554964132026)) (node (node (lf 117108525703317) (lf 14228774996) (lf 117108525703317) (lf 117108525703317)) (lf 12416524441) (lf 140202833862875) (lf 3227913)) (node (lf 6375596055) (lf 963883583311200390) (lf 66527500755045) (lf 3195229)) (node (lf 6912548903) (lf 12396576851988690042896) (lf 140203907735727) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 1278024) (lf 1204359) (lf 1204359)) (lf 101716705222823) (lf 8043744303020015894674) (lf 811059)) (node (node (lf 2214731785) (lf 14227767360) (lf 2214731785) (lf 2214731785)) (lf 16040583343) (lf 9224371956933029675162) (lf 69827176546398)) (node (node (lf 18143619751945) (lf 126458065109076) (lf 18143619751945) (lf 18143619751945)) (lf 68723839311917) (lf 123709890961569) (lf 3277083)) (node (lf 53330676293649) (lf 876635) (lf 16040943787) (lf 10200743943))) (node (node (node (lf 319495) (lf 13087604776) (lf 319495) (lf 319495)) (lf 96218878664867) (lf 990910679573217428) (lf 2039929)) (node (node (lf 14027202705) (lf 14362001475) (lf 14027202705) (lf 14027202705)) (lf 97318390276241) (lf 121510733455517) (lf 9408965512754617893054)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (lf 35738154827808) (lf 59930162520133) (lf 3260721)) (node (lf 1335331) (lf 6241755205) (lf 130307900350637) (lf 589831))) (node (node (node (lf 79791760605864921497911300) (lf 13087637548) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 59926403964965) (lf 9076798002144061472918) (lf 8523833403)) (node (node (lf 1220629) (lf 647240) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 53332690034775) (lf 3187075)) (node (node (lf 121506572181645) (lf 139654889193596) (lf 121506572181645) (lf 121506572181645)) (lf 46734412128261) (lf 61029808365607) (lf 3244363)) (node (lf 24741763391493) (lf 663631) (lf 9298240007367613317292) (lf 1966215))) (node (node (node (lf 647199) (lf 12482895930) (lf 647199) (lf 647199)) (lf 129753983303820) (lf 1117015867454554264) (lf 68727731888189)) (node (node (lf 1237015) (lf 15034081376) (lf 1237015) (lf 1237015)) (lf 136351858360472) (lf 122610245099679) (lf 3162383)) (node (lf 12819112095) (lf 40136939708425) (lf 66527500754985) (lf 3211615)) (node (lf 96218610196643) (lf 132505178579089) (lf 9372022478413690945710) (lf 13892780056)))) (node (node (node (node (lf 1597603) (lf 14362574934) (lf 1597603) (lf 1597603)) (lf 101166412513416) (lf 46734814781461) (lf 2023635)) (node (node (lf 5436088337) (lf 15435874368) (lf 5436088337) (lf 5436088337)) (lf 35737416622125) (lf 68725718605909) (lf 141304358985967)) (node (node (lf 17593863929864) (lf 139652204838996) (lf 17593863929864) (lf 17593863929864)) (lf 140200551866543) (lf 9445746397716005191840) (lf 3326241)) (node (lf 88521357631641) (lf 1794253) (lf 59930565189677) (lf 11274616839))) (node (node (node (lf 1368199) (lf 116559507521576) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 1761367) (lf 140754200477912)) (node (node (lf 3422724115) (lf 15301640259) (lf 3422724115) (lf 3422724115)) (lf 797232803100295312) (lf 123709890928797) (lf 141304358969585)) (node (node (lf 120409073885339) (lf 136354743648356) (lf 120409073885339) (lf 120409073885339)) (lf 680003) (lf 486445941139456036) (lf 3244349)) (node (lf 2886000675) (lf 7315496973) (lf 132507057823917) (lf 1695879))) (node (node (node (lf 1207006482650996740) (lf 117659287601196) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 59927477723173) (lf 119311441764505) (lf 16980599019)) (node (node (lf 1243039678052057092) (lf 15033172040) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 12349489300) (lf 53332690001951) (lf 3252619)) (node (lf 990878240020267148) (lf 125908377247941) (lf 468430992672604198) (lf 3178833)) (node (lf 10773096719422698307588) (lf 1712335) (lf 69826438291503) (lf 16912539772))) (node (node (node (lf 1302673) (lf 123157785346106) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 8255152219) (lf 68727664771132)) (node (node (lf 2080579607) (lf 15436734566) (lf 2080579607) (lf 2080579607)) (lf 549472143847800858) (lf 1843297) (lf 3293455)) (node (lf 14966579355) (lf 360328107062231048) (lf 57731139051561) (lf 3342687)) (node (lf 1035923583082487942) (lf 5839167571) (lf 141303419347121) (lf 125354526933016)))) (node (node (node (node (lf 4630585349) (lf 1966236) (lf 4630585349) (lf 4630585349)) (lf 32438613270563) (lf 46734747664404) (lf 1728691)) (node (node (lf 10805715085) (lf 17046683712) (lf 10805715085) (lf 10805715085)) (lf 35737416605713) (lf 68725718556749) (lf 140204310388959)) (node (node (lf 6789122479188201341064) (lf 16107880534) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139650796044446) (lf 6913040483) (lf 3326245)) (node (lf 123705863938201) (lf 1794243) (lf 59930162339885) (lf 12482723847))) (node (node (node (lf 22541666164741) (lf 126455112319016) (lf 22541666164741) (lf 22541666164741)) (lf 1053937981860438178) (lf 47834259308566) (lf 140754200232120)) (node (node (lf 3025491222364862709779) (lf 1966147) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 417827) (lf 139103053717709) (lf 141304224751841)) (node (node (lf 981886983952621714) (lf 136354877866086) (lf 981886983952621714) (lf 981886983952621714)) (lf 1728707) (lf 15839568068) (lf 3350935)) (node (lf 3615787041520735256611) (lf 14832738501) (lf 139104127590605) (lf 14362402902))) (node (node (node (lf 112711552966797) (lf 16107536428) (lf 112711552966797) (lf 112711552966797)) (lf 3984766962290204688396) (lf 136904298930389) (lf 17114816731)) (node (node (lf 10537312403) (lf 16643981384) (lf 10537312403) (lf 10537312403)) (lf 409638) (lf 105784551419033653416149022) (lf 3326211)) (node (lf 2214846487) (lf 56630687899719) (lf 130857387475110) (lf 3227987)) (node (lf 2751782947) (lf 1712209) (lf 132507192090855) (lf 92369177608216))) (node (node (node (lf 1433735) (lf 136351925076026) (lf 1433735) (lf 1433735)) (lf 495422350444281894) (lf 6376087579) (lf 141304224768221)) (node (node (lf 84023517438318590189256710) (lf 16644694136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 855786745484361882) (lf 53332555735073) (lf 3227925)) (node (lf 8191210140627843104918) (lf 647245) (lf 7315742819) (lf 3211631)) (node (lf 22542605918217) (lf 5839151123) (lf 1085498367919390896) (lf 138548666662936))))) (node (node (node (node (node (lf 286727) (lf 1278016) (lf 286727) (lf 286727)) (lf 468396903785332744) (lf 14698602707) (lf 1007699)) (node (node (lf 1187857) (lf 589888) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 14832853147) (lf 140754468831452)) (node (node (lf 18143619768341) (lf 117661971955796) (lf 18143619768341) (lf 18143619768341)) (lf 35738222026797) (lf 123710025212121) (lf 3162395)) (node (lf 35736342700049) (lf 876623) (lf 4501501009324950700074) (lf 3252619))) (node (node (node (lf 1105927) (lf 102265856147496) (lf 1105927) (lf 1105927)) (lf 10994736881380318609451) (lf 119311307415701) (lf 17114783975)) (node (node (lf 14026940553) (lf 1695939) (lf 14026940553) (lf 14026940553)) (lf 97318524526761) (lf 139103322218715) (lf 9445881521099733975230)) (node (node (lf 1270064574955216914) (lf 126458870415456) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 4362567712) (lf 7181459491) (lf 3309867)) (node (lf 1008894837821505680) (lf 5436448837) (lf 139104396091627) (lf 1597447))) (node (node (node (lf 40134926016521) (lf 102266124582956) (lf 40134926016521) (lf 40134926016521)) (lf 33538393350187) (lf 8191327264458147414166) (lf 8389615675)) (node (node (lf 12013756563) (lf 16913031292) (lf 12013756563) (lf 12013756563)) (lf 1466531) (lf 8265136760400524181660) (lf 1157564758855909600)) (node (node (lf 121506572230805) (lf 17047617662) (lf 121506572230805) (lf 121506572230805)) (lf 46734143692805) (lf 1892455) (lf 3342663)) (node (lf 24741763391523) (lf 15906480269) (lf 8855504637150434525356) (lf 15435874311))) (node (node (node (lf 385041) (lf 12482797626) (lf 385041) (lf 385041)) (lf 96768634470540) (lf 1008925627905638552) (lf 2072701)) (node (node (lf 14295441557) (lf 14362001487) (lf 14295441557) (lf 14295441557)) (lf 16711622825) (lf 140202833862871) (lf 3326217)) (node (lf 423355959239458838) (lf 1035941177349128326) (lf 57731273498697) (lf 3244381)) (node (lf 6912532515) (lf 12396644407632502292496) (lf 140203773485287) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 1278031) (lf 1335431) (lf 1335431)) (lf 101716168335497) (lf 1744981) (lf 679987)) (node (node (lf 3288473609) (lf 14362001472) (lf 3288473609) (lf 3288473609)) (lf 8781505959783715651750) (lf 1810525) (lf 8523825262)) (node (node (lf 17593863946260) (lf 16107864148) (lf 17593863946260) (lf 17593863946260)) (lf 1423172670715281452) (lf 141302345441441) (lf 3326235)) (node (lf 10625612834976808763408) (lf 12175328519692063703106) (lf 1126030764565946538) (lf 10201653272))) (node (node (node (lf 581639) (lf 11274879016) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 972894631594852500) (lf 141303956299961)) (node (node (lf 7674638256168252833928) (lf 14362894422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 139103053766813) (lf 141304359002361)) (node (node (lf 120407194837147) (lf 139653010145376) (lf 120407194837147) (lf 120407194837147)) (lf 1597507) (lf 59930162520101) (lf 3326257)) (node (lf 2617548835) (lf 7315497029) (lf 139104127639725) (lf 1105992))) (node (node (node (lf 92919001391241) (lf 11543314476) (lf 92919001391241) (lf 92919001391241)) (lf 33538393350181) (lf 9076798001593970114710) (lf 8255266875)) (node (node (lf 46730922074131) (lf 1695816) (lf 46730922074131) (lf 46730922074131)) (lf 12416606357) (lf 69825498701915) (lf 3195139)) (node (lf 720662262378037388) (lf 55531042021381) (lf 61029808136231) (lf 3260747)) (node (lf 55528357437477) (lf 647239) (lf 1957999) (lf 16643981319))) (node (node (node (lf 647215) (lf 13893058618) (lf 647215) (lf 647215)) (lf 129754184654988) (lf 1794139) (lf 68726792364093)) (node (node (lf 17044108140563) (lf 15301640271) (lf 17044108140563) (lf 17044108140563)) (lf 1531963) (lf 8265145767599913156766) (lf 3211535)) (node (lf 14966595743) (lf 44535120437257) (lf 57731273269289) (lf 3244383)) (node (lf 127004935774371) (lf 132506252353681) (lf 141303419363565) (lf 116558433779736)))) (node (node (node (node (lf 106663500726406) (lf 15033663584) (lf 106663500726406) (lf 106663500726406)) (lf 101166882300040) (lf 51132995510293) (lf 2023603)) (node (node (lf 5436219409) (lf 1966144) (lf 5436219409) (lf 5436219409)) (lf 35737416622121) (lf 53332555767885) (lf 141304358953151)) (node (node (lf 119309428007063) (lf 123159664394326) (lf 119309428007063) (lf 119309428007063)) (lf 140200551866527) (lf 9445746397716005126304) (lf 3178789)) (node (lf 123705863954589) (lf 1925325) (lf 68726792478765) (lf 11275395112))) (node (node (node (lf 1630343) (lf 117659019165736) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 52232641372183) (lf 140754200477880)) (node (node (lf 1812127763) (lf 15302418532) (lf 1812127763) (lf 1812127763)) (lf 1080961229026295952) (lf 139103322218701) (lf 141304358969569)) (node (node (lf 102815008776339) (lf 138553766936676) (lf 102815008776339) (lf 102815008776339)) (lf 811075) (lf 468429893160960036) (lf 3277117)) (node (lf 6644097059) (lf 14027432133) (lf 139104396091597) (lf 14227767303))) (node (node (node (lf 95118293082253) (lf 123156845821996) (lf 95118293082253) (lf 95118293082253)) (lf 2213825486369090469900) (lf 136904298930391) (lf 16980599003)) (node (node (lf 86321931657363) (lf 15301640264) (lf 86321931657363) (lf 86321931657363)) (lf 1458324) (lf 69825498701855) (lf 3260675)) (node (lf 990879889489035404) (lf 116561924366530) (lf 495453140528185382) (lf 3211601)) (node (lf 10773348923200854310916) (lf 1695943) (lf 13503584176538450182222) (lf 17046683655))) (node (node (node (lf 1433745) (lf 125356808634426) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 6241869851) (lf 563017030879117372)) (node (node (lf 5838675991) (lf 1966159) (lf 5838675991) (lf 5838675991)) (lf 4501275802401721630746) (lf 53332690051153) (lf 3326223)) (node (lf 12819095703) (lf 468414498119122952) (lf 66527500509225) (lf 3342691)) (node (lf 1035923583015338118) (lf 6107603027) (lf 141303419117745) (lf 126454038577176)))) (node (node (node (node (lf 1409392645) (lf 16644276344) (lf 1409392645) (lf 1409392645)) (lf 58827831877675) (lf 50583239688212) (lf 137455463973042)) (node (node (lf 11879456909) (lf 589891) (lf 11879456909) (lf 11879456909)) (lf 35737416572945) (lf 12839366271999406669900) (lf 140204310388927)) (node (node (lf 7969714099905612644488) (lf 136353804124246) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139650795946142) (lf 7181475939) (lf 3227943)) (node (lf 123705863938193) (lf 1925315) (lf 68726792233005) (lf 12483354682))) (node (node (node (lf 40133852209157) (lf 16107503656) (lf 40133852209157) (lf 40133852209157)) (lf 1053944579064430763) (lf 51682885550102) (lf 2056315)) (node (node (lf 10134659219) (lf 1966275) (lf 10134659219) (lf 10134659219)) (lf 417811) (lf 121510330736797) (lf 141304224686305)) (node (node (lf 88521223397525) (lf 138553901154406) (lf 88521223397525) (lf 88521223397525)) (lf 1613893) (lf 1933541) (lf 3178821)) (node (lf 11476983971) (lf 15906480325) (lf 139104127590573) (lf 15033171975))) (node (node (node (lf 112160656195725) (lf 136350985551916) (lf 112160656195725) (lf 112160656195725)) (lf 97318390292621) (lf 123709622493337) (lf 17114816699)) (node (node (lf 117108525670547) (lf 16912449608) (lf 117108525670547) (lf 117108525670547)) (lf 409622) (lf 105785658228184424664121374) (lf 3350935)) (node (lf 6375612447) (lf 98530627489893313900199942) (lf 135255433986214) (lf 3277139)) (node (lf 56627600613411) (lf 53331750395977) (lf 140203907735787) (lf 94568200896536))) (node (node (node (lf 1433759) (lf 138550948364346) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 4501428942933745877018) (lf 1153060609606910172)) (node (node (lf 118207768879251) (lf 16912449615) (lf 118207768879251) (lf 118207768879251)) (lf 1126004372998078634) (lf 53332622934096) (lf 3277077)) (node (lf 1318945) (lf 630851) (lf 7315742763) (lf 3244399)) (node (lf 26940786663433) (lf 102157552558725185994768402) (lf 9445818464107209818288) (lf 139648178307096))))) (node (node (node (node (node (lf 286739) (lf 1278019) (lf 286739) (lf 286739)) (lf 468400752277372936) (lf 14430134419) (lf 1007667)) (node (node (lf 2214731789) (lf 647232) (lf 2214731789) (lf 2214731789)) (lf 12819226791) (lf 14967070875) (lf 2089087)) (node (node (lf 13745439023113) (lf 123159530176596) (lf 13745439023113) (lf 13745439023113)) (lf 68723839311931) (lf 123710025212113) (lf 3195163)) (node (lf 53328528744465) (lf 745539) (lf 16040960235) (lf 3187075))) (node (node (node (lf 73735) (lf 11274813480) (lf 73735) (lf 73735)) (lf 10994736881380184383522) (lf 121510330671253) (lf 17114783959)) (node (node (lf 11879587985) (lf 14227767363) (lf 11879587985) (lf 11879587985)) (lf 132503030849709) (lf 123709890977949) (lf 9445881521099197104318)) (node (node (lf 1270064576834289691) (lf 16107962464) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 35738154827808) (lf 106993846205060452603936802) (lf 3326251)) (node (lf 1008894837821472912) (lf 6241787981) (lf 132507057873069) (lf 1105987))) (node (node (node (lf 40134926082057) (lf 11543248940) (lf 40134926082057) (lf 40134926082057)) (lf 59926672416811) (lf 9076798002144061571222) (lf 8523833451)) (node (node (lf 14161240211) (lf 17046683715) (lf 14161240211) (lf 14161240211)) (lf 1466515) (lf 9298167940976811278492) (lf 1157563659344281824)) (node (node (lf 121506572230797) (lf 138555109113976) (lf 121506572230797) (lf 121506572230797)) (lf 55530236715013) (lf 61029942616103) (lf 3162443)) (node (lf 55528088969251) (lf 8707854109071898083468) (lf 9298240007368015970476) (lf 15436144742))) (node (node (node (lf 647185) (lf 13087752250) (lf 647185) (lf 647185)) (lf 129754184655018) (lf 1117012018962530456) (lf 68727732019293)) (node (node (lf 14295474325) (lf 14362992726) (lf 14295474325) (lf 14295474325)) (lf 16711622809) (lf 140202833862815) (lf 3178765)) (node (lf 10805829787) (lf 8486466157489704943750) (lf 57731273498665) (lf 3277149)) (node (lf 6912598055) (lf 132506252353741) (lf 8855513644349823500462) (lf 10201137176)))) (node (node (node (node (lf 1335443) (lf 1695900) (lf 1335443) (lf 1335443)) (lf 101166882300070) (lf 51132995625029) (lf 67076786634802)) (node (node (lf 5435957257) (lf 15033172032) (lf 5435957257) (lf 5435957257)) (lf 1450033) (lf 53332555817045) (lf 8523825246)) (node (node (lf 13745371906056) (lf 136353669906516) (lf 13745371906056) (lf 13745371906056)) (lf 1423205656064114732) (lf 9445746397716005191888) (lf 3178785)) (node (lf 10625756950164884619280) (lf 1695949) (lf 1941613) (lf 1277959))) (node (node (node (lf 1122439) (lf 11274936360) (lf 1122439) (lf 1122439)) (lf 129204361732267) (lf 990909030104334484) (lf 136905775325369)) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 123709890928845) (lf 141304359002353)) (node (node (lf 102814874558611) (lf 126459138850916) (lf 102814874558611) (lf 102814874558611)) (lf 565315) (lf 59930162274341) (lf 3178813)) (node (lf 2885984291) (lf 5167947789) (lf 139104396091621) (lf 1695751))) (node (node (node (lf 83572548509830) (lf 13892943916) (lf 83572548509830) (lf 83572548509830)) (lf 59926672416805) (lf 123709622509781) (lf 8255135803)) (node (node (lf 46730922074117) (lf 14227767368) (lf 46730922074117) (lf 46730922074117)) (lf 1507506) (lf 53332690034719) (lf 3219847)) (node (lf 990879889489084564) (lf 97926090784102505085681668) (lf 495453140528414790) (lf 3293515)) (node (lf 55528088969221) (lf 778319) (lf 69826438324327) (lf 16644104312))) (node (node (node (lf 9961593105864873607174) (lf 116560715481146) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 6376104027) (lf 68727664902236)) (node (node (lf 1677910035) (lf 15302516836) (lf 1677910035) (lf 1677910035)) (lf 549472143847866410) (lf 9371954918371161129118) (lf 3244303)) (node (lf 10671579287) (lf 57729796874249) (lf 66527500738633) (lf 3277151)) (node (lf 127005338427555) (lf 1008921229322190992) (lf 132507192107217) (lf 117657945423896)))) (node (node (node (node (lf 1409359877) (lf 15302099044) (lf 1409359877) (lf 1409359877)) (lf 1400875) (lf 50583239802948) (lf 2056403)) (node (node (lf 2951695242168969035784) (lf 16643981376) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416605737) (lf 68725987057749) (lf 141304358887615)) (node (node (lf 119309428007061) (lf 125358687682646) (lf 119309428007061) (lf 119309428007061)) (lf 105015844126878) (lf 9445746397715736690848) (lf 3227941)) (node (lf 123705863954585) (lf 1794255) (lf 68726792429645) (lf 11543085063))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 51682885648454) (lf 1153058410315055288)) (node (node (lf 3422740499) (lf 15435874371) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 123709890863261) (lf 141304358904033)) (node (node (lf 120409073868947) (lf 139653278580836) (lf 120409073868947) (lf 120409073868947)) (lf 1614019) (lf 486444291670442020) (lf 3309885)) (node (lf 3422904355) (lf 14832771277) (lf 139104396091565) (lf 14228185172))) (node (node (node (lf 112710479126669) (lf 125355869110316) (lf 112710479126669) (lf 112710479126669)) (lf 3984766962290204688420) (lf 123709622509721) (lf 16980598971)) (node (node (lf 10268876947) (lf 15435874376) (lf 10268876947) (lf 10268876947)) (lf 1507476) (lf 69825364451415) (lf 3285391)) (node (lf 1302559) (lf 125358017388738) (lf 135255904018630) (lf 3244369)) (node (lf 1368103) (lf 1827023) (lf 13503516619794991923246) (lf 17046757502))) (node (node (node (lf 1695889) (lf 126456320278586) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 6376087635) (lf 68726725247036)) (node (node (lf 5838659603) (lf 1966287) (lf 5838659603) (lf 5838659603)) (lf 549471593488007194) (lf 53332690051105) (lf 3178773)) (node (lf 14966579351) (lf 468418346611163144) (lf 1925227) (lf 3178861)) (node (lf 1384489) (lf 5704933395) (lf 1153054011731837136) (lf 16107372568)))) (node (node (node (node (lf 2483200005) (lf 16912711804) (lf 2483200005) (lf 2483200005)) (lf 32438747488291) (lf 117112149942421) (lf 17114800375)) (node (node (lf 14026940557) (lf 1597512) (lf 14026940557) (lf 14026940557)) (lf 11215908654132681343016) (lf 12839492374438441861196) (lf 140203773386943)) (node (node (lf 7969822186296669536392) (lf 138552827412566) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738221944865) (lf 6778806307) (lf 3326247)) (node (lf 123705863905425) (lf 1925339) (lf 13429720636300764741676) (lf 524295))) (node (node (node (lf 40134925950981) (lf 136350717116456) (lf 40134925950981) (lf 40134925950981)) (lf 1053944579064422562) (lf 119311441748167) (lf 8523849851)) (node (node (lf 10403094675) (lf 16643981379) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 139103053717661) (lf 141303956250849)) (node (node (lf 88521223397517) (lf 139653412798566) (lf 88521223397517) (lf 88521223397517)) (lf 46734412161093) (lf 15839568068) (lf 3227973)) (node (lf 12013854883) (lf 13758931085) (lf 130307497500845) (lf 15033491552))) (node (node (node (lf 112161729937549) (lf 138550008840236) (lf 112161729937549) (lf 112161729937549)) (lf 130304007577771) (lf 136903762026649) (lf 16846250171)) (node (node (lf 14295408787) (lf 17046683720) (lf 14295408787) (lf 14295408787)) (lf 3355754518) (lf 105785658223678075989245982) (lf 3178761)) (node (lf 2080595991) (lf 98531217785703672605851654) (lf 1108016365720617126) (lf 3342675)) (node (lf 3154452519) (lf 53331750395921) (lf 132507192090799) (lf 102264782405656))) (node (node (node (lf 1695903) (lf 139650460008506) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 14967087323) (lf 140754468946156)) (node (node (lf 711652314142883974) (lf 16913129596) (lf 711652314142883974) (lf 711652314142883974)) (lf 1126004372998078618) (lf 53332622934048) (lf 3211543)) (node (lf 35736342749209) (lf 745549) (lf 7449960547) (lf 3285391)) (node (lf 26940786647049) (lf 14430150867) (lf 1153054011731607728) (lf 11275567144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb724a6c615059d 0x134c4a7c4390c1a 0x13041d0495181f2 0x3d421d4953895a) (w 0x255e17182ce92ab 0x15444acc60b05b5 0xd0c20b495b83c6 0x2576434887510de)) (q (w 0x257e0ce81950105 0x17e24b0c2f904d1 0xc540418963855e 0x1eb446682b910d2) (w 0x1bac3c3872892cb 0x244394c06f0542 0xc940f181e712cf 0x23724b4c2db0646))) (q (q (w 0x25b6183896b8cfe 0x25b446587ab12d1 0x55c18a8869110a 0x23344b289630106) (w 0x235c12086a70f5a 0xb724b1c6a10c4a 0x25a64b4896581f2 0x21a444282b912da)) (q (w 0x232c3d589630626 0x235c31388d10d4e 0x258e35082410c4a 0x19144b6c3070ce1) (w 0xc4c434888512df 0x19c4303896892e3 0x202c099830292d3 0x1eac4b4830710d2)))) (q (q (q (w 0x9044b9c8851196 0x25de10882ea92eb 0x20c0fa80e1014a 0xc5411882cf05aa) (w 0x25a418388691016 0x232c3d58975110a 0x16e41d082410f5a 0x25c4466889f0b4e)) (q (w 0x163c2db88dd11ae 0x189431388d10bfe 0x1a8430f861512c6 0x97c4b949698d4e) (w 0x16dc1d088dd12d2 0x258c2c785a70b72 0x1854466889f0482 0x189446b862711a2))) (q (q (w 0x1b7436d49638d42 0x3dc3a889698012 0x190c1d582dd071a 0x7440e486070c82) (w 0x14cc29886710cee 0xc2c2cc851b0ac6 0x21a4099880a92e3 0xe84322848d0916)) (q (w 0x16c42d186710cee 0xc8c14785f90b1e 0xc2c30988cd113e 0x258c426897111aa) (w 0x189c468862511ae 0x232c350861f11b6 0x19c24b1c7ab113a 0x163c29e49718c8a))))) (q (q (q (q (w 0x258e4b1888492e7 0x1e143a5496b92d6 0x25d6004838d0da2 0x16d41d084a50d01) (w 0x233444f896b0b4a 0x11a24b5c96311ba 0x12a4214842f01ca 0x25ee06582d492f3)) (q (w 0xfcc340848d0832 0x14c419e8979119e 0x16d446a83a10a36 0x227c2c785af0b4a) (w 0xc5a4bcc8d1119a 0x19fa4bec07300ea 0x1854309896b12f2 0x189446b861f0c4e))) (q (q (w 0x25ae4b188dd0d42 0x23544bcc5af0a79 0x258c46e896b0ac6 0x187c31288db11ae) (w 0xeec29d49638d42 0x12a425d83a092d7 0x1b4636986d092ff 0x1e2437646d38012)) (q (w 0x2606004806f0d9a 0x14ca190c2970641 0x261628d8983839a 0x202a4c3c2e50c69) (w 0x1774466889f12a6 0x262e02682149313 0x26264b189890d01 0x14524c6c0e505a5)))) (q (q (q (w 0x624469898f87da 0x18da4c8c32502fa 0x624192499388be 0x128c25783a0932b) (w 0x266630f8634932f 0x26624cdc5b30a79 0xcf420d499d85ce 0x19c41238322933f)) (q (w 0x1b7437a49a185de 0x1bd63a286dd80de 0x3943a2c2e305ad 0x269602a826c9347) (w 0x163c0a8848d0cdd 0x99413680a105f2 0x213440580550422 0x29410849a78616))) (q (q (w 0x269c338858f0c02 0x75c18a80830562 0x182c15c855110d2 0x269e3d688cd0c0e) (w 0x26a62c7848d0ced 0x2943f386011322 0x296107821105c6 0x84405282e3009d)) (q (w 0x1eb4191828f041e 0x52052c2db03ae 0xbe4118814d01b6 0x84402a80a104ca) (w 0x202c18a82ad0106 0xc1c1858869109a 0x269c16d81d7014a 0x233444f895b105a)))))) (q (q (q (q (q (w 0x178446b85cd0f5a 0xb7a052c8850bc6 0xb724c8c5510c16 0x26440f280090166) (w 0x12c36f86cb0d92 0x3d4088810d002e 0x28410a82e30fce 0x235c44e87ab02fa)) (q (w 0x2ce158808503ee 0x6244698997131d 0x5c0678111119e 0xb724d3c8cd113e) (w 0x26b646889ab81ea 0xac402682e30429 0x1bc0ae8110842b 0x1b3c36f86ed0096))) (q (q (w 0x2436486cd0d96 0x263c4cb88ce8d9f 0x62400d88d30836 0x1b3c4d3810d021e) (w 0x26b430682bd0872 0x22743d581e703ca 0x7dc466889f1196 0x264446880f5010a)) (q (w 0x2cc10a87e701ea 0x2ce46b88d1110a 0x233c10ac0e705a9 0x6c16e860d0836) (w 0x1bac36586df0096 0x43c0c2880b00de 0x7dc46587ab021a 0x1e1c36f46cf82ae)))) (q (q (q (w 0x1b7e037804b0dd6 0x79c442897b0d9d 0x1b3e46b80f51322 0x1b3c3f382e31299) (w 0x1eb446680b30106 0xb52059c8d10c2a 0x1f9c40586cf81c2 0x20b40f1899101ea)) (q (w 0x185431388d10166 0x178c2e680a50d4a 0x258c2f088d70bba 0x18d2052c98911ba) (w 0x267446d40b385ce 0x178405288d70ad6 0xb8c416498992c6 0xef41aa49919312))) (q (q (w 0x227c07285410a7a 0x7d42f8820e932f 0x265c16982c50a7a 0x100c21545f18f5a) (w 0x17c446a40d981b2 0x178405288d70ac6 0x262441689630bc6 0x187c4c340a59322)) (q (w 0x20b405288db0be3 0xffc22140a59312 0x2626185888492c7 0x264625b84a70741) (w 0x265e2458171062d 0x524cec4010c39 0x1a0a4d3c2c7058a 0x30c07f49ad897e))))) (q (q (q (q (w 0x195c30e49af82de 0x26ce31186389363 0x186c16949b588b2 0xb1c06f82d0936f) (w 0x26ee2c385569373 0x18e24dec3ff0891 0x19fa4dfc2e708be 0x12fc34049c18ca2)) (q (w 0x2716259842a9387 0xb4a4e3c6210c65 0xe7c26349c98c2a 0xb4c30a86349397) (w 0x273e3c48748939b 0x2746037838d0dda 0x4e24e9c2c5059d 0x194c30e49d582e6))) (q (q (w 0x276616282d493af 0x18ea4edc3bb0d09 0xb8c41f49dd85ca 0x1ad448749df85ce) (w 0x209a4f0c9071226 0x186416749e385c6 0x1c2c3bf872293cb 0x279e358888e8e47)) (q (w 0x27a6433879d0029 0x20a4f5c4030191 0x18ea4f6c7b711c6 0x22a400a49ef8d76) (w 0x27c616182ce9153 0x186434149f385c6 0x1c863c4872093eb 0x22524fbc5bd0cfd)))) (q (q (q (w 0xb424fcc847055a 0x1c1a4fdc2c701ae 0x27f637f87078f12 0x13944ffc627088d) (w 0x280e1f9841a9403 0x19fc342865312fd 0x281e200842a940b 0x255a504c5b70cfd)) (q (w 0x269e44f87ad134e 0x282e13f816b0105 0x99413383c500b9 0x146c2b18534941b) (w 0x284630882fe941f 0xd9e310862306cd 0x19c2509c6450ce5 0x285e31f8a158b32))) (q (q (w 0x1a8a50cc2e31319 0x194433e4a1b8bc2 0x27be23089ee943b 0x287e1de83bb0cf9) (w 0x20a510c5bd0a79 0x8c41334a238506 0x187c3568632944b 0x28a632a83a0944f)) (q (w 0x39c1694a2b8ca6 0x28be17282ce945b 0x288a518c2a50105 0x288e17f830302d6) (w 0xbfa519c4d10d1d 0xffc2154a35863a 0x28e60718a37897e 0x1a9251dc2310605))))))) (q (q (q (q (q (q (w 0x20a51ec4e50c4e 0x215251fc313062a 0x21f2520c92b0616 0x1ab43404a43860a) (w 0x291e15c82f0948b 0x14da524c7490719 0x1af45044a4b8afa 0x243435e8906949b)) (q (w 0x2946303868e949f 0xdc2529c64b05dd 0x10e252ac375011e 0x121c2774a5787e6) (w 0x15fc2984a5982e6 0x22c1944a5b8af2 0x1cc0d44a5d811a 0x16d451441a38346))) (q (q (w 0x6a634286810b4a 0x14ca514c63f0ce1 0x103c2984a5f8a36 0x1d1c1c64a618c1e) (w 0x194450d46cb8d96 0x286e2d1853a8e8f 0xc92154c2a90105 0x10042174a6382fa)) (q (w 0x2fc242813894cb 0x29962548a6494cf 0x6a433f83bb1455 0x78c2b682048353) (w 0x159c0f1820294d3 0x14cc301867094d7 0xa401582de94db 0x29c60f182da94df)))) (q (q (q (w 0x19d4539c6030a65 0x29de02388de94eb 0x8fa53cc047021d 0x154a53dc281037a) (w 0x16c1364a7d83c6 0xc14147886114ff 0x1d32540c3250652 0x1d9c36bc38d0dae)) (q (w 0x2a0e18283228e9b 0x2a1649686bd1289 0x240c4a986850312 0x8224a9c8c90ca6) (w 0x16ec29e4a878396 0x2a2e23086369513 0x1072546c0470225 0xd0c20e4a8f867a))) (q (q (w 0x2a4e1a18a029523 0x2a5629a86090835 0x80a54bc1890219 0x13dc0864a9983ae) (w 0x2a7628d85309537 0x2a7e342848d1521 0xe32550c0470411 0x254c540474b8e96)) (q (w 0x1824530858f1042 0x18f4065841b083a 0x240c515865710fe 0xae416a86511192) (w 0x2794171889b0ffa 0x194432b887f0c32 0x38441049538686 0x186416782d505d6))))) (q (q (q (q (w 0x254e4a986510c56 0x2a52530c61912f5 0x1ae44a24a818686 0x21842e08a9f1547) (w 0x23244818a2b039a 0x2a0432889531292 0x2a7c5178842953f 0x19444a989490c32)) (q (w 0x2a7e35d892c92a7 0x261a4a9ca6112a5 0x25144218a618d72 0x254c2b785731292) (w 0x29c24a9c6510c22 0x2a245154aa58572 0x254c49b88c91206 0x1b3c41049538ca2))) (q (q (w 0x2aa61f98418954f 0x2aae1dc83b70d09 0x254e328895311bd 0x322556c5c114fd) (w 0x39c41040fd81fa 0x28141de842f155f 0x244c4bf8a2b0c2e 0x240c32988c912a6)) (q (w 0x45c217497f8ca2 0xdd2502c6170852 0x1bb40374a2b867a 0x254c55789128ddb) (w 0x2ace21285409563 0x154a55ac35b0aa5 0x115431b4ab783ba 0x2aee264844c9573)))) (q (q (q (w 0x260254ec3431539 0x106255ec0f301de 0x125c20c4abf8c0a 0x148429189749583) (w 0x148e1a1841a8a43 0x2b0e169861b0859 0x10b4562c61b05a9 0x19141838672958f)) (q (w 0x2b2e2c585fa9593 0x10aa566c3e106ed 0xb0c16a4acf897e 0x1d463a8838c95a3) (w 0x18e2569c6b90c75 0xb9416b4ad58c42 0x18442da867c95af 0x2b6e312861c95b3))) (q (q (w 0x2b7631285e10aad 0xb6a371c7850dc5 0x1e1439f4adf84e6 0x1e1c36480088e7f) (w 0x2b8631f868e8d93 0x2b8e1fc84cb086d 0x992572c2310385 0x162c11d4ae78462)) (q (w 0x3ac264844695d3 0x2bb63ce808295d7 0x19ca577c0eb088d 0x17842ac4af18c7e) (w 0x24c257ac62515e7 0xfcc21d4af78b32 0x2bee302841695f3 0xf4c2ff4afd8ce6)))))) (q (q (q (q (q (w 0x18443534aff87b2 0x13405646a78d52 0x1aa6075817a809b 0x2c06416856b11ad) (w 0x2c042ba85691075 0x2c0e30b86a09603 0x1a32582c2390605 0x104c29a4b078b9a)) (q (w 0x8cc2c64b098c12 0x2c361f984169617 0x2c3e2ee85a70bf9 0x219e43389911005) (w 0x5324c8c5b90bf9 0x13444384b1180aa 0xbfa589c87310fe 0x157a58ac483090a))) (q (q (w 0x163c337455f8b9a 0xc0430c82fa962f 0xc0621a855285f7 0x112a378c77f0de1) (w 0x1a8a222c4450c26 0x16cc29f444b8bca 0x1bac3c3870e9633 0x636037818d0e1f)) (q (w 0x113258dc56f1059 0xda421b4b1d8c2a 0x1c3c0374b1f89fa 0x2c8626484fc8e1f) (w 0x2742591cb09082d 0x17f2592c4d909ae 0x19ba1dbc3b70782 0x8d417e4b278c7e)))) (q (q (q (w 0x21b45764b298cbe 0xf041e1826895db 0x1cac3bf871084d3 0x1d243c4877a8e57) (w 0xc623a4c38d0bae 0x1c2218cc31b00fa 0xc6e09280090da2 0xbf2368c2330385)) (q (w 0x8c417e4b2b8cbe 0x1b6c39d8774965b 0xbd2293c0090a4e 0xa9c04146db824a) (w 0x13243474775855e 0x282e0538a0a965f 0x99a598c4970cdd 0xd0c1ba4b338466))) (q (q (w 0x1b363668008966b 0x136c1c689cf0ed5 0x1bc6378806e939f 0x2cde1f980f50871) (w 0x19ca59cc4e50a25 0xc44d74b3b957e 0x29661eb8a58935f 0x2ac2533c14514cd)) (q (w 0xa145744ab18ca2 0xd9619c836495d3 0xd8a2f5c3d90bd5 0xf5c27643638672) (w 0x13c61eb84f089db 0xd5a2f4c3d90bd1 0xcec2054357866e 0x13be1eb84ee8817))))) (q (q (q (q (w 0x7c20fac03303e9 0xf642f341f18066 0x7ce01981f28bcf 0x40207fc03101fd) (w 0xf4c1f741018062 0x13e017804e87df 0xd52028c02f00a1 0xce41b34355866e)) (q (w 0x3ee01480fa86cf 0xd721f2c3cb07c9 0xb41af435d805a 0xd86016836086bf) (w 0x12a024c0270091 0xcbc1a7404b804e 0x13761e784dc869f 0x137a26dc3cf09b5))) (q (q (w 0xf442ea44df879e 0x175e1e885d68bab 0xf8a1a8c32f06a1 0xf442ec43e38796) (w 0xff619983fc8bb3 0xb720f4c02b03d1 0x158c52f4b3d8572 0x219e436886694bf)) (q (w 0x261236fc0270dbd 0xcdc0d449858ace 0x148619a85208353 0x2af23a4c3d10e91) (w 0x1b540044abd8052 0x2636c80088dab 0x1ba36cc6ef00dd 0x1bcc03746eb8dd6)))) (q (q (q (w 0xe363a7838c80df 0xff2377c75d07f9 0x1d6c1fe46f38ebe 0x1d3e3c3876887fb) (w 0x1baa382c7870e09 0x1e2437c46eb8f0e 0x1cc63c487308df3 0x1b323adc7890ec5)) (q (w 0x1e2452446cd8f12 0x1d0e3c287428ebb 0x1c0237dc7850df5 0x1e1438b47018f0a) (w 0x1c763c2871c8e2f 0x1b521fec78507f9 0x1dc400446d58efe 0x1be3b8806e8013))) (q (q (w 0x1b921c6c7710719 0x1cec37446e58e76 0x1c3639d870c8dd3 0x1c6a389c73b0e25) (w 0x1cec38f471b8e76 0x1c9e39d87268e3f 0x1ce2396c73b0e59 0xcdc00a47398e76)) (q (w 0xe461c88014866f 0x5219dc33b0029 0xcb400a439d873a 0xce619c8014865b) (w 0x521cdc39b0029 0x228c00a473b8f4a 0x1d8e45280148ebf 0x523b4c89f0029)))))))) (q (q (q (q (q (q (q (w 0x20ac00a47719096 0x1e1646480148eff 0x523c3c8b50029 0x22e400a47899012) (w 0x202645680148f4b 0x52415c8830029 0x1f9400a484b9182 0x220e46280148fcb)) (q (w 0x5244fc8b10029 0x441d04015917a 0x4e00983a08023 0xd721d0c7a90741) (w 0xcc41af435d8662 0xd86198836086bf 0xd7a1aec3cd06b9 0xf341b0435f879a))) (q (q (w 0x1d8e3d9876286c3 0xd8a1b2c3d506c9 0xf541b3436387aa 0xcb63d3832c86cf) (w 0x1cea19cc0350671 0x1ec43af473b804a 0xe863d983a08ebf 0x1dc23b4c7ad0ed1)) (q (w 0x1e543bf47718f32 0x1e163eb87848eff 0x1e223c3c7c30f0d 0x1f1c3d247898f22) (w 0x1e963dd88088f23 0x20aa3d4c7b71151 0x1f3c42547b38f42 0x1f963c687e48f6f)))) (q (q (q (w 0x227a404c7d31105 0x1f2c00a482b8f7e 0x212e00887b2802b 0x220e4448231046a) (w 0x8b411887630105 0x228e19b842e913f 0x1ea2452c4d115c1 0x4dc1cd48a98022)) (q (w 0x22b41658302915b 0x10ba456c6610736 0xb2418148b18c36 0x121433088ad116b) (w 0x22e628f860e915b 0x1d4436b86ef12d2 0x2842377c4cd09a2 0x147430748bd8c2a))) (q (q (w 0xf041de842e9183 0xb2c164839a918b 0x111c31483649193 0x19842454a11888a) (w 0x8c459580129493 0x146434c8510967f 0x2d0e36e87729683 0x57423784db0122)) (q (w 0x2b8419283230ce6 0x1ef44c04b458c7e 0x10aa5a3c8af11d2 0x30c0804b498c2e) (w 0x15c441b40c382de 0x77c16d41019246 0x734104416f8572 0x2d3635c86329697))))) (q (q (q (q (w 0xa5c1914b4f8c42 0x2d4e1de835496a3 0x2a0a5aac5410a7a 0x200c3ff8a83852e) (w 0x188c48c4b579002 0xc144014b598c42 0xd825aec80116b7 0x1a0237ac3cd0dea)) (q (w 0xd1420e4b5f8c22 0x3ac5978a1096c3 0x2d960ed8abc96c7 0x2d9e00980110f6d) (w 0x1a025b4c7090249 0x77c5b24b6b92a6 0x157e2af868c96cb 0x18ca454c0131151))) (q (q (w 0x2d9416d4b5996b2 0x4c008878896db 0x194c32a85c116df 0x206a5b8c6810d0a) (w 0x207c5b88b738d72 0x4c00889e896e3 0x194c32a85c116eb 0x1f925bbc6810d0a)) (q (w 0x17045bcc0130022 0x1a0434286530caa 0x2dc65b8881c96f7 0x27a45bec2c7059d) (w 0x2db459e4b7f93a6 0xb1430e4b818572 0x2e16541885a9707 0xa5c5c3c1890651)))) (q (q (q (w 0x4944fe80fa9713 0x2a0c3ef49fd816a 0x15743e34b8b8fba 0x2e3e2e68558971b) (w 0x4c19c4b918d1a 0x2e4e2da855d0022 0x75c5418859170a 0x2e5615c8a7105b6)) (q (w 0x2e5e00880130ee1 0x184432986551729 0x2e125cac6810d0a 0x18d25c2cb950d72) (w 0x16d443c4b958d72 0x1a14329865516ea 0x2e1c4394b998d02 0xa5c5cc86bb1737))) (q (q (w 0x2e165c288450fbe 0x5540a880db0275 0x1fc1cb805f0277 0x2d5c5c2838f00ee) (w 0x13bc03e85e896af 0x75c22a844d0ac2 0xb6c07587a50f22 0xae459e89ab14e2)) (q (w 0x18cc00880130672 0x19542e085b711ee 0x185c30886510ca6 0x2cd203ec6810d0a) (w 0x33c0894b358ae6 0x23d445d8b65170b 0x624194829d03fa 0x2cf416d890d124e)))))) (q (q (q (q (q (w 0x2e7615c86b90d76 0xb425cfc0eb1679 0x20ac5d0c2c701b6 0x1f65ce807c9747) (w 0x18843568b910ff9 0x29c416d87f503ae 0x1ab43fe864b0572 0x1f603e87eb16f6)) (q (w 0x2ddc5bdc6b910f1 0x1f65ab807d10da 0x11c14e8b851701 0x111a5abc1890652) (w 0x1afc4a14b91958a 0x230c46e8b571256 0x20225cec7fb11fa 0x274c4044ba5858a))) (q (q (w 0x26ac5388b58974f 0x2d665ce82b90ff6 0x2e7603787810bad 0x1a3417b82770b06) (w 0x98c2fb4ba98c96 0x15402d83ef0bfe 0x23745ab892a84c7 0x2d644d5891f08aa)) (q (w 0xae43fd88fd1186 0x1c343b94b579222 0x2d6623d812509b6 0x1f603e8b5710f9) (w 0x1c8e09287230445 0x21c25abc86d16ed 0x36c3db4b77966e 0x2dc44e982d71757)))) (q (q (q (w 0x2dc603e82eb11f6 0x21725d6c0cb05ad 0x1f443d8b711506 0x2dc601d8b8480fb) (w 0x22525c2c47b0249 0x4c4254baf8d72 0x16b45d8c8891097 0x19543428bb38b82)) (q (w 0x16d44254bb58d02 0x1a043298655112a 0xb52425c8890d0a 0x2ee63408bb78c32) (w 0x19545c94bbb8196 0x75c34286810b4a 0x29c416d8b5f1126 0x2ebc44482b9112a))) (q (q (w 0x2e4e4bf868096bf 0x1e1a5d7c3f70831 0x16d45cb4bbd8022 0x2ea5cbc84f10b6) (w 0x2d7a5dfc3f701de 0x101430e4b5f80fa 0x1040c381129783 0x133426a89d09787)) (q (w 0x88c09282f6978b 0x1bc37887250e16 0x2f262db8684978f 0x2d9c5e5c6550d01) (w 0x23ec34285a50b6a 0x1f45af8896979b 0x2a025afc07d10c6 0x146c2a94bcf8ae6))))) (q (q (q (q (w 0x2f425e9c1e317a3 0xd7a5e8c1e30ace 0x22625eac6d90e86 0x2f1203ec07d16be) (w 0x1d425afc3e107ba 0x14d25ebc48f092a 0xa242f44bd98686 0x28ca2f4c5570aba)) (q (w 0x62440a4bdb8c96 0xf8c365875297bb 0xa4013810e97bf 0x2f8e1f3860097c3) (w 0x2f9600880130029 0x170434088f70caa 0x1a0a5f3c5b70b5a 0x10625f4c6530b52))) (q (q (w 0xcaa5f5c3f5091e 0xf8c2804bed8312 0x2fc61218a5297df 0x2fce00980110efd) (w 0xb525fac0f5152d 0x27643bf8bf7858e 0x2fee35c883c97f3 0x2fca55cc6231571)) (q (w 0x5cc2784bf39062 0x146428a815108aa 0x19545f98aab078a 0x1ffc34286810ca6) (w 0xc92278c189106e 0x17044118bfd860a 0x1a04329865517e6 0x188c3194bff8d0a)))) (q (q (q (w 0x1a1c2788bfe9803 0x209c5b58bfb0fb6 0x20cc420883f17f6 0x183a03ec07d104a) (w 0x13c60e3851f1612 0x192c5fdc4d50d1d 0x13c615f84f097ff 0x300e19983350c1d)) (q (w 0x30161e883cf0d15 0x1a3a18dc0b50635 0x58c3474c0782ba 0x11ec18d4c098c96) (w 0xfd423784188637 0x5fc0b1810c9817 0xa740c28328981b 0x301c604810c981f))) (q (q (w 0x4945d44c118c96 0x30563b584da9827 0x225260bc5bd0d05 0xc8a60cc89b0d5e) (w 0x1af447a4c1b852a 0x5fc1924c1d91d2 0x30861478202983f 0x308e089803b1701)) (q (w 0x3096199832f0835 0x1a3c613cc0b09b5 0x1a2a614c64b1356 0x125427b875d0afe) (w 0x309460284190c1e 0x29c45d44c2b97d6 0xfdc092864b180a 0x1bb43838beb1856))))))) (q (q (q (q (q (q (w 0x30443258c0517c2 0x71412c4c2b8572 0xebc1d683110da6 0x1c1436b872f0696) (w 0xbbc09287090e16 0x106430683f71752 0x9dc2e88275083a 0x1a3c34684f70ba6)) (q (w 0x2f843258c051856 0x308c5f58c251822 0xc46612864b180a 0xd2e44786bd1129) (w 0x1dac61443118622 0xc445e1834a875b 0x30140c48c228623 0xd2e6078c250c96))) (q (q (w 0x280c20c83ab093d 0x1d843b784db07e6 0xebe60586eb0de2 0x1c1636b8767093d) (w 0xfcc50184190756 0xeac20d4709984a 0xfdc6094c238832 0x1c1c3ae8c230c1a)) (q (w 0x174438484db0ed6 0x302c1a583af0ba6 0xc44347868d181e 0x30145f08c11184a) (w 0x76c0dd43118c96 0xec01182088697 0x304e13c82da8e13 0x76610f81d90375)))) (q (q (q (w 0x183c07882bf0da5 0xd44280851d09be 0x106c611875d07c6 0x2db210fcbeb184a) (w 0x19343ae4b6d8c1a 0x1dbc5b68c23043e 0x1bc436c873d0ea6 0x2fac61286eb0dda)) (q (w 0xf3c280421f8312 0x2f8410f4b6d8796 0x44c01d8a8d152e 0xca210fc18916da) (w 0x62410f8c2b852a 0x22e41a8421f9832 0x1b2c4b4873d057e 0x2439b4c2d8ea2))) (q (q (w 0x193411082f68e6f 0x1d54369875d057e 0x13fc24a83e30eae 0x3b40af803b0a02) (w 0x2a34086811302c6 0x2f8410f806b0302 0x187210fcbeb184a 0xe9420e42218676)) (q (w 0x1abc4934757874e 0x2a165428c2f8d62 0x2a124f3c9e71135 0x614089421f843e) (w 0x1045e189e71863 0xb5a10fc311043e 0x279e315831185d6 0x133c27f4c338196))))) (q (q (q (q (w 0x27645fb8784986b 0xa40138110986f 0x2ea615c8ba89873 0x300a61dc48f09fd) (w 0x11c1024c3d8572 0x310613a868c987f 0xbda621c6550021 0x32c1884c458b06)) (q (w 0x8240858328988f 0x310e3298c429893 0x87e03e8c33043d 0xc44625c0db0fc9) (w 0x80c00c8206989b 0x314615c82f6989f 0x314e3fe86af0fed 0x1064382cc230e09))) (q (q (w 0x17d41e34c559816 0x312c009805b14fe 0x107419e83110fd6 0x1fc419484f70fb2) (w 0x1a0c32a86530d7a 0x29fc00945f58b6e 0x19543f58c4d18af 0x17d4341828f0ca6)) (q (w 0x1f922fac7d90b6e 0x1fac4ec86831886 0x17d4065815500b6 0x2a0c3ee85b70fb2) (w 0x192c31587f70d1e 0x16f42a145f598a6 0x194c32a8b789887 0x17d43f04b798fd6)))) (q (q (q (w 0x30c210fc07d043e 0x2a3443445f58082 0x21e435e88730312 0x31363ef862b188e) (w 0x14ca629c0db13d1 0x31344314c59838e 0x211a10fc07d043e 0x16bc40b4bb5976a)) (q (w 0x14c12c4c4d9036 0x1bb437482910432 0x123c5e1875d0ea2 0x3154347421997c2) (w 0x182428e84190432 0x2a542998349069a 0x30443258c05039a 0x4c5de4219984a))) (q (q (w 0x96649888ef0b6a 0x16ec5dec8f717c9 0x8645cb4be58b5e 0x2f9412c858f17ce) (w 0x1a1434086530caa 0x16dc2e08bbc8433 0x316e1f3851497cf 0x225262ec53d1121)) (q (w 0x86262fcbb10b6a 0x2f9412c42199776 0x1a04329865504b3 0x19545d84bbb8d0a) (w 0x15c45dd4c618ca6 0x19f210ccb6b0432 0x21b45cc4bbb8b5e 0x86610f807d0432)))))) (q (q (q (q (q (w 0x2de45ccc5b50fed 0x87c10c86850d02 0x87e47188a88433 0x222a454c5b71219) (w 0x22a645488511506 0x2144408828f14fd 0x222c0c48a830652 0x194c32a821f149e)) (q (w 0x22a643788a90d06 0x87a117c22f04cd 0x24342da85a51796 0x8643f688a90d0a) (w 0x22a617582ce8433 0x36c4048c63858a 0x1f603e862b0622 0x23fc00980111011))) (q (q (w 0x86403e881e98cb 0x866066841a80fb 0x3b606680ed0219 0x2cf2633c0b505e9) (w 0x13c43694c6981e6 0x31b606680cf18d7 0x2e9616a82c71749 0x193432783490ea1)) (q (w 0x147c0e384f10a6a 0x31be36e86d90da6 0x31c610481ad040d 0x19343278c230ea1) (w 0x73c1044c738c0a 0x15409d4c758076 0x31de27384e30106 0x95c12a83b300a5)))) (q (q (q (w 0x150a12ac1c50436 0x95e28a83e706aa 0x1b621d9c35d0aa5 0x2d9416e4c79830a) (w 0x76c1014c7b85b6 0xec5434c7d838a 0x31f663e86d3150f 0x30c2292c5250c1d)) (q (w 0x195462b4c3194ba 0x36c341877f0ca6 0xc144118bf90b6e 0xca419287ff051e) (w 0x1af441388370312 0x1f6c4208831107a 0x320632a8bf298ff 0x1a04641c5b50b4a))) (q (q (w 0x320c3424c858d0a 0x2104642883c9907 0x31fe03e882518fe 0x23b445987c113a1) (w 0x2f8461289d0990b 0x36c63187b2990f 0x19b454785429913 0x147c62c4a8f8b1e)) (q (w 0x322e15b82d498b3 0x3236199832f082d 0x323e1e583cf09f9 0x32264028c890621) (w 0x324640a80db1055 0x1834020803b18f5 0x1b2c39e83510836 0x12721a8c03b184a))))) (q (q (q (q (w 0x3cc088473d8e9a 0x1adc49b474d8302 0x1a3429e89311246 0x163c32285790b22) (w 0x1a3435b89009927 0x32561e888e911ea 0xa7464bc1850655 0x1ef445789d09933)) (q (w 0x1f2445d89d09937 0x1f5446389d0993b 0x2d14198843a993f 0x10ec4e74ca193a2) (w 0x414650802d0f46 0x1adc64f83250d1e 0x321c2088c9b193a 0x324c60f8c951932))) (q (q (w 0x19cc24b83b10926 0x19141838c1b0ce2 0x324e2e8868c939f 0x14c420782b90c1d) (w 0x266c4484c958a3a 0x325644a8c951947 0xfcc50180f11859 0x44c347803b09b6)) (q (w 0x30440c88a8d021a 0x1d743b587510e26 0x1b4c16083ac81e3 0x183461443ad98ea) (w 0xeb40ea87090836 0x44c0488c710412 0x1c6c3b580f10082 0x32543a8875d0e96)))) (q (q (q (w 0x226c62381d59822 0x124c24d888f0d6e 0x1914315866f092e 0x1e7c4408887112a) (w 0x2a3a384c309108e 0x30b61888c298196 0x140c27e818109bd 0x1d743aa876b07c6)) (q (w 0x2fac5548bc31522 0x177432c8b0a992b 0x4b40948bb10f66 0x11c3aa83e29617) (w 0x58c26781110eba 0x31bc0c084ff0a06 0x133e64a80cf019a 0x1d44637c3f5082d))) (q (q (w 0x31c410489690a5e 0x1040c38503012a 0x2c2c041826f099e 0x5540a7805500b6) (w 0x325406580cd019e 0x18ac27986c10d0e 0x1e7c4408887112a 0x133e2c787a11112)) (q (w 0x10463880910225 0xd343a880f112d2 0x106420e83f507ee 0x105c1a188849617) (w 0x25a43a88ca587ea 0x2c2c06680cf09e2 0x133c44786b71136 0x30b444885910b2e))))))))) (q (q (q (q (q (q (q (q (w 0x211c40287090cda 0x191431586650612 0x1e7c4408887112a 0x163c2c88c5c899f) (w 0x25a41608c668e13 0xeb42cf824b0396 0x43c0488c710412 0x304407880410226)) (q (w 0x1de43a5875d0ea2 0x6e417740f1871a 0x10444b482bf0c1e 0x1d4407880cd019e) (w 0x223c35b889b0e12 0x19cc24b83b10926 0x22043cf84cf0ce2 0x19144e78895110e))) (q (q (w 0xeb65fb882a8373 0xb1c267c2c50029 0xb143c2470985aa 0x1de2585c2c7139f) (w 0x319e2cf8c5d871a 0x244c35b8995120d 0x191433885790d1a 0x244a653c88b060e)) (q (w 0x11bc48386b715c2 0xec465387510922 0x326433886730dba 0x222c1838c1b183e) (w 0x238445387b50c8a 0x32a6622868c994f 0x32ae0898047119d 0x2432656c1e3040d)))) (q (q (q (w 0x6e663f81b9194e 0x15e4603829d13a1 0x1ff434683250646 0x124c3f887f70d6e) (w 0x19c433984970762 0x1e2c3f186451836 0x329e3f083070fd2 0x1f92657c2c70fc9)) (q (w 0x32c616a82c7058a 0x2a52659c0cb0839 0x1fb265ac34d039e 0x6e663f81b9194e) (w 0x329e16382c513d1 0x32de31582eb16fd 0x32da076c17f01d9 0x7f419441b98372))) (q (q (w 0x8940bf81bb0226 0x154576826f190e 0x27a40aa814f0252 0x1c9c4b481ab18a6) (w 0xfd41fb852f0ea2 0x107465a860d0c12 0x21943cd85f50832 0x2742112c84510d6)) (q (w 0xa5c5f64cb7983e 0x32ee15e860e9973 0x125c5784cbd87ee 0x2ec402d813a997f) (w 0x113209dc4e309ce 0xddc20280eb06b2 0x2ec4313804714f2 0xf6c1f38467110a))))) (q (q (q (q (w 0x18ac09d85150a26 0x2c3c1538c768277 0x150c4484a798a2a 0x11c1bc833d0686) (w 0x169c53c83db110a 0x4ee3d088890276 0x225409d81d51135 0x211c402888f188e)) (q (w 0x126c44388810f3e 0xc1c18484970926 0x6e431586710cde 0x1b6a0eacc7f0c8a) (w 0xbca36dc60d07ee 0x1b6c30782c1024a 0x311c5f086f10e16 0x18ac1c2857b0afa))) (q (q (w 0x15ee249866d0c8a 0xc4406d8c630ebd 0x1b6e643880d0c56 0x1c9c53cc22305e5) (w 0x164e88751000a 0x2c3e3c7880713a1 0x18ac2bd8c470db5 0x306c60f849b0926)) (q (w 0x1b4a36dc66d1932 0x4ea5f0c74b0a3e 0x20144478847188e 0x6e431586db112a) (w 0x1b6e63f849703aa 0x41400287a31941 0x10440a783250242 0x2c3c6438c9f0196)))) (q (q (q (w 0x126c24984970c8a 0x1660f8c1b1932 0x318e1e8868d1201 0x306c60f857b0009) (w 0x1914631866d1932 0x22442648256800b 0x163c2bc85910d16 0x1d2c63680f084af)) (q (w 0x223c44d825718ce 0x221c440879f112a 0x19140dc86db000a 0x124c24b81d50cda) (w 0x1d7a002cc7f0936 0x14f464240f181b6 0x326460d8c1f04af 0x44c54683508af7))) (q (q (w 0x33c12a86d286a3 0x6441488351019a 0x1c4c374874b0dba 0xb044b441918ea2) (w 0xbcc178803b0436 0xd440ad8159021e 0x86c17743518ea2 0x33406786d3057e)) (q (w 0x43a1a8c74b06a2 0xb0406682f5016a 0x82412581cb12d2 0x644020829918e2) (w 0x22043cf875106a2 0x16642ca857b110e 0x125c249849b000a 0x7542c786450cda)))))) (q (q (q (q (q (w 0x764369400598fe 0x183430483f70a5e 0x323420c841d196a 0x71c28f81d88323) (w 0x33406786d3057e 0x223a0c8cc8d0322 0x304444d8c950276 0x4ee44a8887191a)) (q (w 0x31d409d80cd18d5 0x211c3cf89d10546 0x221c3a8872d0e96 0x244104413b991a) (w 0x10420e81130a5e 0x1d2c0c8813b18da 0x4ee3cf8887191a 0x6462ee86590d41))) (q (q (w 0x16442cb8ca50275 0xc244028c2d1122 0x7540028673060e 0x31fc32281b90c56) (w 0x4ee28e8530800b 0xf2c1e683711195 0x75613a87488373 0x80a0ecc15905e1)) (q (w 0x183a151c27904ea 0x22e21a8c2c107ee 0x11c423a8a79057e 0x19142c8859913a2) (w 0x1c941d88307114e 0x15ee3da88e100de 0x1d9c24e81891955 0x326460f8c1b0de2)))) (q (q (q (w 0xe2c62387b511c2 0x1de41d8862b0b3e 0x238464c8c1b00de 0x167e4458c1f0f6a) (w 0x82236dc0db0f51 0xbd408486e98496 0x1b3205dc2c10176 0x42c374410984aa)) (q (w 0x42416080bb05ea 0xcac2388475150e 0x167c2ca829713a2 0xec437688a70af6) (w 0x1b9c32286710ce6 0x238464c8c1b0dd6 0x222c1838c1f0f6a 0x175a002c00518fe))) (q (q (w 0x1fca05dc7210ef6 0x4262c785910a7a 0xc8a085c1d90649 0x306c3c589d1053a) (w 0xbca0ecc7e90fc6 0xc9415f822302b2 0x1c9c0ec810b1506 0x306c3f487e30ea2)) (q (w 0x126c24986710212 0x1f8418386450ce6 0x58c27f41098fda 0x14084415982b6) (w 0x311c20c400598fe 0x892084c6050cd6 0x13945bb41d99866 0xd0c43442258992))))) (q (q (q (q (w 0x266c43a813b04ab 0xb06002886f108a 0x2efa179cc530621 0x3b615e80ed024e) (w 0x266c4b48cb510e9 0xc4406580ed0356 0x21943cd862b05e6 0x200c43187df10de)) (q (w 0x1d44076c70d000a 0x19bc249849b0582 0x21bc422886b10ca 0x762160c00518fe) (w 0xb042c885970cda 0x1f7c437899b10ea 0x218c18588451006 0x424002887918fe))) (q (q (w 0x144378c7f0c56 0x76602a81548213 0x21d2160c51d1305 0xbce2c888791336) (w 0xbcc3a880ed10f1 0x124c338886b10ca 0x21bc08486730936 0x2112179c00518fe)) (q (w 0x218c179857b96a2 0x15ea179c0050212 0x126c3a8887901da 0x218c43588650cee) (w 0x190c320810910de 0x3b60028c7f05e6 0x3b43338c330831 0x21bc63f82f30c0a)))) (q (q (q (w 0x36c3c84005800a 0x266c46a40ed9032 0xbce24b86728213 0x23a464d457b8c8a) (w 0xc244b986708b3f 0x236408488d5109a 0x1432285750ae2 0x15d446a410998fe)) (q (w 0xb1c30e466b8ae2 0x42443446e98812 0x2b22002c0050aea 0x15fc3074109892e) (w 0xb1c16287b68e27 0x1de606d82d48e4f 0x1d4245cc4930ce5 0xbc42be81250e1a))) (q (q (w 0x182420b470d85de 0xd0c2b98a798a62 0x188c22a8632950f 0x155c14481f096ef) (w 0x260a608c6210aba 0x17342a749838b32 0x30ce3018530985b 0x2642623c0e515a1)) (q (w 0x29c24c8c2af07d6 0x29f62b68a7d0c16 0x1b32535c1cd14d5 0x17ea631c2bb057a) (w 0xfec4ba4c6b87b6 0x164c1604c6d87f2 0x31c6303868c8583 0xd7463ac7430e95))))))) (q (q (q (q (q (q (w 0x3256325887c98ef 0xaa264dc6bf0c65 0x6f411d42a98562 0xb2c09782fe9943) (w 0x2cb61648b2c994b 0x1a8a650c2811941 0x27c2144c2870512 0x11444b14cab85ca)) (q (w 0xc1c5bf4cc18c46 0x33160c183249987 0x2eea663c4bb16e9 0x13245084cc992fe) (w 0xb1419b4ccb81d6 0x33361698ac3058e 0x1a824ddc9bb0a79 0x287c1ab4c2d985a))) (q (q (w 0x10ac1dd8356943f 0x33463568636999f 0x2a82669c2c50739 0x1aec3404aa18ae6) (w 0x12d43424cd58962 0x2a2e1738a8a99af 0x18ea4e6c2e51399 0x6a429d4cd988c2)) (q (w 0xd6c53e41a98b5e 0x21b42548cc694fb 0x336e35d8b76998f 0x331a66ec1891519) (w 0x337e33f86850ca6 0x337c5ab85ad198d 0x337e22d8636998f 0x195432984b516e9)))) (q (q (q (w 0x3386436867f0d0a 0x338e1f9840d12b9 0x2dd2670c6bb19c1 0x19543298429077a) (w 0x29aa672c86d0c2e 0x159454e4a6b852e 0x33a62068b5499cf 0x32c40184b91771)) (q (w 0x2ddc43883f30836 0x33a443a83430d76 0x33943404bb990d2 0x2ee4437845b0962) (w 0x19fa5dcc6bb19c2 0x2d5c4224ce18ca6 0x264e173899296af 0x339632a84a90d01))) (q (q (w 0x10da675c35b0a9d 0x33be1ad8ced87e6 0x187c3118b1310e2 0x33c617386351772) (w 0x21bc22f82e715a5 0x2ca569c87919e2 0x21a456988770c42 0x2ee44ca88728167)) (q (w 0x2ce05987df10c6 0x16dc5ba84ad16b9 0x19fc34085a50b6a 0x2b4e43c886310da) (w 0x16d45558b070bed 0x1954329897f16ea 0x21b40598ad30c7a 0x183421c40b390f2))))) (q (q (q (q (w 0x10aa555c0f51356 0x3ac2224ad38952 0x33c6398830e9773 0x19244e84cf38dda) (w 0x33de1ff842899eb 0x33d267cca5105b5 0x1b9c0294cf58c8e 0x16a429e40538dd6)) (q (w 0x2f407f46e78bd2 0x2f6224844302ee 0x1562059cb7b0165 0xc2c1914b7b8c42) (w 0x2b0e0728ac299f7 0x33f602381890221 0x19ca67fc6030cdd 0x3946664d01891a))) (q (q (w 0x33fe67f85309a07 0x30b2682c35b0875 0x132c4e84c2d8992 0x1afc31d4d0789a6) (w 0xa740c5832a9a13 0x2b5422f8b549a17 0x21bc24b8ce29a1b 0x21f4230845f10e6)) (q (w 0x21dc6868ad50166 0x26d44384ce394fa 0x1f7c17387df19c6 0xec4248874a936b) (w 0x19ca671c6730ce2 0x2dfa686c4910c86 0x1acc4c34d0f85d2 0x343c4124d118c3e)))) (q (q (q (w 0x18d24dac7df136a 0x21a2687c61f0d66 0x2b144e249b5936a 0x33c3664d1381ce) (w 0x1ad43194d15819a 0x346635a8b769a2f 0x78c43b86210ab9 0x346e1b1820703ae)) (q (w 0x2e6a4e2c0e71389 0x26d422886330d7e 0x1afc5bb4d1d8c46 0x21e44da8b9b1a3f) (w 0x26d4023879d1a36 0x3d41ad8af89737 0x33f607a8cfc9a37 0x1734690c63f0d19))) (q (q (w 0xd8c56e855710fe 0x1884059887d0f3a 0x21e42b688771a3a 0x15cc43a8b551736) (w 0x71c4ba4b9b9736 0x2c242cb8d1d8b22 0x2a1c06780cd07ea 0x21944358a9112ba)) (q (w 0x21d42b989b50f36 0x2cc43e886f092e 0x21e44cd8d1f10e6 0x2a1e5cd8297108a) (w 0x5dc215847f09dd 0x188c66089bd017a 0x442584c3ff08a2 0x2e6e2648a1101d6)))))) (q (q (q (q (q (w 0xffc0238d238d1e 0x1acc0c4887f0c7e 0x114468f863310e6 0x2cc43e879d150e) (w 0x2a1e3118879136a 0xb82692c60d0875 0x34a607a8d2783c6 0xa1c0f84d2b936a)) (q (w 0x34ac56e88769a5b 0x2c1e58385569a5f 0x21fc31f8d2b10ee 0x21c43ce83631a5e) (w 0x2cc43e8879150e 0x188469388768167 0x2a1c43880f50166 0x318c37640b3936a))) (q (q (w 0x26d624b84fe8f3b 0x2cc4344a878312 0x34ae22d86328167 0x101c07f81750d49) (w 0x139422184450c2e 0x10ec30682de9a5f 0x218a698c0f506b6 0xd6422440b38166)) (q (w 0x34ce16f855301d6 0x26020bbc17701fd 0x13724c0c1df03b6 0x12644e84d358ed6) (w 0x34e622889b29a6f 0x2cc41282e516fd 0x2dfe1728cc28167 0x34ae35a861f1a55)))) (q (q (q (w 0x19c269dc36d0a61 0x10aa69ec6410b2a 0x26ca69fc3ff08a2 0x261a4d9c45105ca) (w 0xab42fc4d418c42 0x105c30286749a87 0x351e30389aa9a8b 0x3526047808b0a01)) (q (w 0x189435081790d45 0x1adc3504d4b8bc2 0x30cc3384d4d89ca 0x353e2608b749867) (w 0x218c185899b1089 0x21a42b7887510f2 0x21e26a8c0b310f6 0x35466a8887d12f2))) (q (q (w 0x353a6a9c2ad14fd 0x21a26a7c86d095a 0x21ec6a888750ade 0x176c2ac4d518166) (w 0x9942d3823e9aab 0x16d4341423f84da 0x18943a34d578982 0x331c42247478d5e)) (q (w 0x2f8628e8be0998f 0x14c26acc60b0a65 0x19c26adc41b0c12 0x19ba6aec6410b22) (w 0x169c5994d5f957e 0x110c22b80fe9667 0x1e942728627089a 0x44009833b0672))))) (q (q (q (q (w 0x2c0c2264d618742 0xf541eb83d90c4e 0x196c3138bc09607 0xa0c14381c29783) (w 0x195c3308c649ac7 0x1814597848a9acb 0x16945b34d6787e2 0x17a26b4c8fb0b6a)) (q (w 0x203c5b745e99376 0x26ee16182fe901f 0x28e10780a30425 0x2dbe1ec83d70d41) (w 0x1bb26b5c2c70f65 0x178c3514bfb97f6 0x35be35686349adb 0x10ac21480df066d))) (q (q (w 0x35ce39687509ae3 0x22526bac6bf1129 0x22626bbc89b0d66 0x25126bcc8950d72) (w 0x285a6bdc9430d5a 0x1ae44934d7d8616 0x12343404d7f9256 0x360e32b89ba9b03)) (q (w 0x36163c380db102d 0x32ba6c3c9f11985 0x1a32657c2cf13a6 0xb143d94d898ba6) (w 0x10b26c6c2c71b17 0x129c2454ccf999e 0x364622086a09b1f 0xfba6c9c40b0c39)))) (q (q (q (w 0x17e42ff83b90152 0x365e31f868a9b2b 0x10da027c04f0425 0x36662688a330c0a) (w 0x366e1a0834712e9 0x2ad24b9c9731451 0x54a55ac5650a36 0x62c2814d9d825e)) (q (w 0x28c0274d9f87c2 0x28e0f68558809f 0x150429e842516a5 0x1eca4e6c9dd139a) (w 0x110a4eec9d31742 0x163c5984b538c36 0xd8e01a83629b43 0x1a0a6d1c5a90cfd))) (q (q (w 0x133463b4da58c7a 0x16b43424c7789a2 0x146c2b285329b4f 0x243c1ff891c9b53) (w 0x36b64e987849b57 0x240c00980110f09 0x128c25780129b5f 0x36ce0f18d309b63)) (q (w 0xb9c42187fd11be 0x18143384db585ca 0x24fc6da894c9b6f 0x187c31189210c42) (w 0x36d62d6867e927f 0x27226dcc5a30a79 0x8d41814dbb85ca 0x146c2b28bd89b7b)))))))) (q (q (q (q (q (q (q (w 0x19fc2c78a9c97b3 0x1ae45044a9d8c22 0x21ee059887a9b7f 0xd9a1b2c03506c9) (w 0xb0c6534367806a 0x359632f8d64994f 0x2dd25b3c8fb16cd 0x16a45f24b7590da)) (q (w 0x2f9e2d68be697cb 0x1b6a625c0e11895 0x16bc29d46db81ce 0x370e6ba888e9b83) (w 0x1bd25cbcbe7172d 0xb1c3bc46f5805a 0x35363138d4c8ef3 0x22e25dfc2bd177d))) (q (q (w 0x16e46a94dc58c86 0x2cfe1648b3e9aa7 0x2c3a03ec1f700f9 0x23d464e4b0f901a) (w 0x327e4808c9e993b 0x31da199c33318d9 0xf3c5e24c6d879e 0x2c961e78b24978b)) (q (w 0x341a4c0c02b1301 0xf3c5af4c77879e 0x341e1978d9a96bf 0xeba62ac3cf18a9) (w 0xf3c37743af879e 0x170c1ca85ca8ddf 0xf541ec855a8b87 0x196432d8b748b97)))) (q (q (q (w 0x3345df4d9b8cba 0xd9e1b38c9a977f 0x2b32636c33118d9 0x309462a4dc78086) (w 0x1bbe60186ee98ab 0x2922601c93f0c65 0xba46844dc98266 0x13ac51a4dcb88c2)) (q (w 0x163251ac13309d2 0x373611a85a70bb6 0x373e2dc85a718c9 0x2af25c7c1d7171d) (w 0xaec0e7829d052a 0x29c41708a69040e 0x333a6e8c1e3008e 0x2d2a6e9c3ff017a))) (q (q (w 0xb245724b4b8ae6 0x37565288a7095cb 0x2e9a6ebc0cb15a1 0x1c3c0c74ba79742) (w 0x16c42d18c648e1f 0x376e02381109bb3 0x19cc2cb849113a1 0x377631f8d5d1452)) (q (w 0x377e2cb84990ced 0x19fa6f0c2c30429 0x16245954de38b4a 0x379609982fe9657) (w 0x197c45a4de78cc2 0x37a60378780916b 0x4426f5cca705a9 0xb526f6c1870082))))) (q (q (q (q (w 0x16943424def9162 0x37ce24b841c9be3 0x356a6fac13302a1 0x37e62b78df78686) (w 0x70a6fdc2391169 0x50c136420d841a 0x17fc1dc85f89bfb 0x380611582649bff)) (q (w 0x1062701cc6d0a9d 0x12e45b54e0587e2 0x2ebe0668bae96d7 0x28ea703c0cf1969) (w 0x232609986611192 0xb424e5c3951395 0x1145664a3b8586 0x24dc3598930959b))) (q (q (w 0x24a435b89409c13 0x27d416a4e0b9292 0x19fc1e0868093eb 0x383e35686511c1b) (w 0x2362708c45906c5 0xc72709c9310ae6 0x159c49c4e159ac6 0x4a70bc83d1262)) (q (w 0x22944204e198b7e 0x387641b8e1b906a 0x387e2e085ad0025 0x28fc45a81711c29) (w 0xb2402d80550026 0x3856118800d1192 0x38626edc0f51bb5 0x38861358e198b56)))) (q (q (q (w 0x28c2711c6571385 0x28c60068ae70556 0x2cfa572c1ed15c9 0x34464805b1c2a) (w 0x385607a84da967f 0x852712c0b11301 0x18f43464e278592 0x8c459f826a9c53)) (q (w 0x9ac70f8dce9c57 0x38be1e081509c5b 0x23247158e1f1285 0x344648e2d001a) (w 0x243a716cb3f0462 0x38c641989090ae2 0x81a719c28f0645 0x9f415a4e35808e))) (q (q (w 0x20d271bc2650386 0x181c16d4e399356 0x38f607082d69c77 0x1fdc7098e3511b1) (w 0x20f416a80e11c6b 0x75c132828f1c42 0x4ac51885a70386 0x344648013116a)) (q (w 0x9ac1648231167e 0x7ca45ac231167e 0x9940e1827d84fa 0x38fe1188b3f0592) (w 0x1dd441e4e4183ee 0xbec0958a3104ca 0x39040068231167e 0x9ac0958e2e9c83)))))) (q (q (q (q (q (w 0x2b9c5058e3f1462 0x341188b3f1c82 0x3844544a31916a 0x16e471b80a702aa) (w 0xb24132826b0782 0x2b9445a8231167e 0x388471a40a79462 0x75c147800d1192)) (q (w 0x22d471585b90386 0xb9c1188b3f04ca 0x29e05382c9059e 0xb6c30685231059) (w 0x70c56881d70196 0x2b9405388391066 0x2cfc7108e271462 0xb2400688c90462))) (q (q (w 0x148e17289d2814f 0xd8a45ac4970ced 0x34e41b148c988aa 0x1aec25c868095cf) (w 0x13042568012967f 0x19142c7896c9c43 0xae416d4e2790da 0x38be2e588f29c57)) (q (w 0x389e47f8e271111 0xe641c78215101d 0x38d659888e3072e 0x85271bc3d515b9) (w 0x238c40782db056e 0xe5c1cc838f1662 0x3d43f54e3f8c7e 0x1444222819b11ce)))) (q (q (q (w 0x3ac1ea83d307ae 0x54409787629c83 0x143472082e09c87 0x38fc475880f1c86) (w 0x12341cb8399071e 0x172c0eb863f0cde 0xf4c2ff8e371206 0x8c412f826107b2)) (q (w 0xe641c785290b92 0x23cc47b8e270b1e 0x32842e5425f91fe 0x23ba71bc3990b66) (w 0x23dc4798e3704be 0x38de310855684bf 0x38fe15e80ef05bd 0x390616a80df0ec5))) (q (q (w 0x238c721cce71199 0x23bc2c78e429c8b 0x3902723c5b311c6 0x389c1188e470586) (w 0x34da12fc25f11ee 0x190c35b88eb198a 0x19dc3388d3d1206 0xa4c14d85ff1452)) (q (w 0xf4c1ec8cfb051e 0xc2c45087af0792 0x23fc12f884f1112 0x44a12fc58f11ee) (w 0x84447580370312 0x299c34085f30d7a 0x1ebe065888900fe 0x3d4466860d1a09))))) (q (q (q (q (w 0x1abc58188e71356 0x3fc3d782ff063a 0xb3c16a82e30fd6 0x3c32b808100fe) (w 0xacc57f47af9c5e 0x1dc52f88fb0d72 0x7342e588f30102 0x7042c787af1062)) (q (w 0x96411e823b1942 0xe6412f8be7172e 0x70647b83970102 0x299c34086af0639) (w 0xbf4040807f05aa 0x8f632b82c30606 0xbbc191824314bd 0x240c3d7c64b04bf))) (q (q (w 0xf6415c83170d4e 0xc14040807f07ae 0x2dba533c86d1112 0x23ea581c6510d5e) (w 0x240c3258a6104be 0xae4182858f1606 0x23ea12fc88910da 0x1abc35c89030f5e)) (q (w 0x1ebe15c83050b1e 0x1ebc5338a2f11f5 0x21b4444825f0c2a 0xe5c1cc8259047a) (w 0x172c47981c10b1e 0xa6c376423d91ee 0x97e191875d0526 0x1adc47589950fd5)))) (q (q (q (w 0x83c1718a291206 0x2bfa2f9c58f0be6 0x222418585f31c66 0x23dc11e88ff109e) (w 0xf6471b423d909e 0x155c0fa45f387aa 0xf5404083d9058a 0x1ebe4a682cf03eb)) (q (w 0x8f43d7820b15fd 0xa6c4e847af91ee 0xc2c71d867094cf 0x2bfe444884f0b1e) (w 0xadc15c82fd16e9 0xe641c7831d05b6 0x75c1cb808100fe 0x2bfc47f86af0cf2))) (q (q (w 0x8f43d781d70382 0x2b74479423d91ee 0x8f611e88308cf3 0xc723d7c0b105bd) (w 0x1fc18182fb0cba 0x23ca57fc2c30102 0x4bc3b181ed1c86 0x163c10a88e315fe)) (q (w 0x1dc50682c311de 0x19c418388889607 0x163c581886d0c8a 0x373c0e085b3055a) (w 0x23dc11e839717ce 0x70c3b14b039062 0x2dd46538aff025e 0xe3c5068889060e))))))) (q (q (q (q (q (q (w 0x2f9c6e780770732 0x8f41568b03072e 0x1de0e0883111ee 0x1c540e981e505b5) (w 0x19dc01183ab0d96 0x181c32186410a62 0x22841e48a5f0ce2 0x158c28d82410b1e)) (q (w 0x16cc47785cb11e6 0x2f9c6e78b0300ee 0x1de47b823d072e 0xb3c107861503e9) (w 0x1dc47d82ad05ca 0x1de47b8831047a 0x239c0fac35b17a1 0xf5c67388e31982))) (q (q (w 0x8f62c788cd07aa 0xf6411e8e3711e5 0x33ea11ec07707aa 0x1d8e44483c9852e) (w 0x9642d98dd9109e 0xe5c1cc823d11de 0x19c211ec07711ee 0x23fa506c6450612)) (q (w 0x16cc5f2884f0ec6 0x1d8e03b88f7072e 0x297c4798a990b95 0x163c42781cd052e) (w 0x2bfe44488ef0ae2 0x233402386cf0fd5 0x2c0e2e581d7040e 0x1d2409d83431199)))) (q (q (q (w 0x228410a88e30936 0x1d8c47785710b1e 0x373c03b823d11f6 0x11bc47b839717ce) (w 0x2c0c14a868f0d1a 0xc1c5ba82c3101e 0x19bc3388399071e 0x18fc47785711112)) (q (w 0x1d8c57f8be71b9e 0xe5c03b823d11f6 0x2286479858f11ee 0xb0c45082151c89) (w 0x19c41838b75101e 0x163c1cc838f0c7e 0x2f9c6e7888911de 0x8f447d876315fe))) (q (q (w 0x228647b839700ee 0xc0c28a813d15a1 0x2dd46cd880f0d6e 0x38d4183848d11d6) (w 0xf5c1c786710cde 0x2c0e1cb839907a6 0x2c0e581860714e1 0x186416183170d55)) (q (w 0xf5c1ec8b030c2a 0x19e4444808100fe 0x2f9c6e788a11206 0x23dc1ea839715fe) (w 0x1dc3b181c10b1e 0x34ba03bc23d11f6 0xd0c29c407f8c4e 0x125c1a18afc8383))))) (q (q (q (q (w 0x19e60c586dc847b 0x1a123b1c2c30d9d 0x1d8c40748a18972 0xe5c1cc838f11f7) (w 0x2c0e05f82d495ff 0xa3c57f8b870fd5 0x17dc35e88eb1112 0x23dc1e983d90bf6)) (q (w 0x29c44794aff80ee 0x27640f882b90b96 0x20c45c387eb01c2 0xc14427880f055a) (w 0xe3c57f886d0646 0xa3c1cb80810732 0x17dc35e88eb1112 0x23dc1e983d90bf6))) (q (q (w 0x23ec5ba408180ee 0xe641c78323060e 0x23fc444828f072e 0xf4c1ec85fb0102) (w 0x22a22e5c8f700ee 0xc1c5ba886d8586 0x23fc1cb8399071e 0xab444485cb0102)) (q (w 0x23dc1e983d90bf6 0x2224147832300ee 0x23dc1e983d90bf6 0x33ec427438f80ee) (w 0x17ec1478889071e 0xf641e9807711ee 0x2222040c08111fe 0x1dc29e438f970e)))) (q (q (q (w 0xf4c1ec85f6872f 0x238a1ccc07711ee 0x7d417988e71982 0x23bc04083d507ae) (w 0x361c466863f072e 0xf5e2f9808087ab 0x240c1eb83d511e5 0xe6435f86b311d6)) (q (w 0xf56418808111ee 0xf5447f86b90bed 0x1dc47b83d307b2 0x35f448143d58102) (w 0x1ae4359884f11fe 0xf542fd85f7055a 0x1dc47b83d307b2 0x22241cb88ef0102))) (q (q (w 0x1afc1c788ea872f 0x2041cc85fb051e 0x1dc47b83d307b2 0x1dc17387ea80ef) (w 0x19ca03bc081072e 0x5f463f408188de 0x6f60de81f0871f 0x28b21cbc9f110f5)) (q (w 0x195c34143998586 0xf5668a83ae87a7 0xc8a1ebc0bf15a1 0x2b445ba43d9860e) (w 0x17ce1ad84368b97 0x26004871903a5 0x1a3238cc01b0dbd 0x1aec31b47eb8c96)))))) (q (q (q (q (q (w 0x247c69f89109063 0x12a425d880e909f 0x12ac6324889897e 0x2336488881f097a) (w 0x238e27f83a70a01 0x243c40e84bf128d 0x23ae35f8c0091cf 0x251c4958455123d)) (q (w 0x23ce1ac837491df 0x129c47bc4051b91 0x194c32a8b6691f7 0x240e32f8dcc91ff) (w 0x2b6a50fca1f0851 0x36ba56dc65d0592 0x257a57fc4ad0b5a 0x1dc041495f80ee))) (q (q (w 0x288e03b8a228107 0x28fa3bac0770ee9 0x1dc5054a3f80ee 0x4e03b80129417) (w 0x315a008c0770021 0x1dc1544b6f80ee 0x6a603b81a88553 0x38b2600c0771ac1)) (q (w 0x1dc6d84c5780ee 0x341603b8e189983 0x28c2697c0771c3d 0x1dc0534a3180ee) (w 0x1de03b8e20814f 0x2ac433d8b491225 0x11bc26f467b92a6 0x5dc2214d378a06)))) (q (q (q (w 0x35863b984de82ef 0x14fa6d8c6511385 0x159c46b4dcd8842 0x159441d4e198ae6) (w 0x2ec270cce19105a 0x1ad44954e1f8976 0x2a7c4a54e218d5a 0x28244264a9f9c42)) (q (w 0x12b410f4e2191ba 0x38b634085ad1c4f 0x38be48384b91021 0x144a71ac97f1385) (w 0xd42244e3792be 0x1abc5dd4e3b8062 0x22542d28c5e9c83 0x390e009876898bf))) (q (q (w 0x250a610c1d71841 0x3532722c6b10d6e 0x12a45b34e478bc2 0x14fa724c6811c1a) (w 0xcda29fc3530b7e 0xd4c1d080110026 0x44009882a9c97 0x4400987a49c9b)) (q (w 0x3946202848a9c9f 0x3304008833912c5 0x1872660c4af089e 0x12a46d74e53880e) (w 0x26c0d34e558976 0x395e0a7815302d2 0x233272cce4b0a81 0xdc2466c40d1112))))) (q (q (q (q (w 0x12ec7264e5b8756 0x397e35786809cbb 0x1582730c6590c39 0x128c6604e638bca) (w 0x194435886a09983 0x208457f88609ccb 0x2bfe3408e0d0cfe 0x2072733ce4b0a75)) (q (w 0x39a6246842b01c6 0x36ba735c57903a9 0x196c7254e6d895a 0x39c61b18adc9cdf) (w 0x2ae2fb80ab0bf1 0x39ce00880130f0d 0x1f9273ac1990105 0x114c51c4e778022))) (q (q (w 0x196c27486a09cf3 0x16c42d18b669cf7 0x16e42d38b669cfb 0x17045bc4e7f90ba) (w 0x3a0e32e8ca49d03 0xdda225c6590895 0xf6c1b843778dea 0x196432d80129d0b)) (q (w 0x3a261b083749d0f 0x12ec73bc0131ced 0x3a3609780c89d17 0x28da747c0df0441) (w 0x35a43414a3781ce 0x3a4e03b814e9d23 0x1ea26e4c4011b91 0x23142e24e9581aa)))) (q (q (q (w 0x3a662f6853c9d2f 0x370274dc6570cfd 0x1b2437b4e9d86aa 0x13c606884f10d93) (w 0x105a37bc18309fd 0x1b144fb4345868a 0x2c8c5484e9f9b82 0x38c74a4ea18686)) (q (w 0x1a0c2db86c49d2b 0x3a961df83569d47 0x194c32a8a051c96 0x281625f80e302aa) (w 0x3a9e4298bdb1089 0x3aa648f8bdb10f9 0x1234751cea30d01 0x3ab614b82029d57))) (q (q (w 0x3a7c757c3bb1d39 0x30ae61586d89d3f 0x305a758c1c70da5 0x2f6c4014e9f9d3e) (w 0xe9463a4eb39026 0x13f4323864906be 0x13445198d99161a 0xb457c87b898eb)) (q (w 0x36644554eb58052 0xf345ea4eb78662 0x3ae62688cec97ab 0x3aee28e85790a65) (w 0x13fc471848f0eb9 0x241418382f29d7b 0x18fc57088a51626 0x4bc588808285e7)))))))))) (q (q (q (q (w 0xa745ef4b118016 0x2c4e19488e30a02 0x1d2275fc6111d45 0x238c589829506b6) (w 0x202a589c3cd0652 0x22c3874ec186b6 0x1a042d786c48117 0x174c67a4ec38d06)) (q (w 0x1a3c348818307ba 0x3b166cf84ff09fa 0xc8c192829d0e1d 0x636049818c9d8f) (w 0x39b2764c6531c9d 0x12b47264e6d8b4a 0x383449385a51d97 0x3932766c67f0d02))) (q (q (w 0x194c32a86850982 0x3b3e35c8dbf0b6e 0x1a3a768c4f70649 0x1a242a84ed38c96) (w 0x173c5e245518c06 0x39d276ac68d1b12 0xcec45141938326 0x39d61ad83749147)) (q (w 0x1c3a76bc0d51055 0xc9419180910526 0xfec058843a9db3 0x3b763bd85d89db7) (w 0x288a76fc5b704d9 0x133461d4ee19aca 0x3b8e1ed85029877 0x2042772c48d1d85)))) (q (q (w 0x2542804ee79112 0x3a9c5a48ea29dd3 0x1a0a753ca39097e 0x2372775c4bf1692) (w 0xbcc7544eed86b6 0x27dc74f86c485e7 0x275c773842a9d3f 0x2c32754c40d07fe)) (q (w 0x102a777c3f3163e 0x12a470f440b8912 0x387e3258b2e8913 0x47a567c0e3159d) (w 0x1c9c16a411f805e 0x3a362038e8c9de3 0x756c1e31d59 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544757697216952384430357291049),(4,163421384845592134983488684036),(8,128657491853459),(9,128657491853475),(10,16107454610),(36,9740205143287027277828),(37,9740205152083120300036),(38,62870636635070971071570060),(39,101166412513432),(40,11275468937),(41,193141617416327572405648146436),(55,14942214005766452543494),(59,1139539363417579677),(62,66498742336049359281422377),(63,77380661308242536896708760),(64,563017030006693948),(65,95668115996806),(69,237708063293524588112805699590),(81,1108016365720379555),(82,77380661420846271945711688),(83,102815948365981),(85,1153054011731837073),(89,16711630906),(93,1346637318593495086),(94,74356907868128918665101461),(97,14362566807),(108,990910679572750483),(118,126454710050918),(120,89070979162191),(125,10256777031044749778962),(126,64987511238522682488291475),(127,86871620378770),(128,8412724196295184293984),(132,563003285440045115),(133,4501298320950218342431),(143,7969822186296669536391),(157,486447590608248900),(172,53332488216599),(183,3959808041),(187,609131789255712101704511185042),(198,200569862779104514964201865222),(200,9445881518900375281886),(201,783714856385847430),(209,123156108116120),(212,140754468872421),(220,6979969092),(222,95668988608679),(224,3984965149813551734820),(234,33551602663466231138893873),(236,8117346603139205333137),(244,10847144907794660253730),(248,95668787273890),(249,126455515512999),(250,463926292795433001),(262,6826097041476037140617),(266,14295646365),(268,382851052866838547),(271,1053962173800874068),(272,9224480020230516654214),(274,77077323039670756375478297),(279,1062978716488294573),(286,4612140935321771122748),(287,72844643613306031269232780),(298,837725061732933690),(299,584339738766673457918419124240),(300,1139541013557887076),(303,17614096554156082120668584333721976838),(305,77380144857959663412682893),(308,995408229403304106),(318,126455716839591),(324,9445881521099733590183),(337,499956736397221924),(340,1085464828318040198),(352,481942341511651369),(377,5152356028815066179089316564443201),(381,104466155389082),(384,31435871780664538833403927),(392,136350717378708),(396,17047216314),(397,235228555994759613458237407236),(400,292766964148150304),(406,10872832067),(409,262469585527588075253608267780),(411,108312768168070),(412,13355991186),(413,116009349562502),(418,414377900465790981),(421,3615787041520936583203),(423,11953868503918762827780),(424,549493036313698323),(426,14228750533),(427,15302492357),(430,179226167279687),(431,179227241021511),(432,179227241136199),(433,1753287),(434,1884359),(435,1121528813467664583),(443,2109623164542644871220977918410760),(454,14942340130748496445506),(455,66498742336053757327933473),(456,112710814679174),(459,12349014074),(460,117110539223197),(461,120407396073606),(462,129203489095814),(464,128657491853447),(470,123156175159392),(471,2515256504055474295104290190131206),(473,98531291685284252786163750),(475,9445818464106203160752),(484,68723839180841),(489,139104060407995),(490,4382265227517923221590739509708530682389725190),(491,12550627475),(492,68723839295536),(497,1513254010118275088),(498,1513262256791060496),(503,123159329734800),(510,14647120165776485146642),(517,963886882651070610),(546,999917878962077846),(549,9445881518899972595902),(580,1139539363417989184),(615,16107593874),(621,12913153249393756520478),(622,12913288357932669026334),(623,12913288357382577635358),(630,1008928926708973726),(631,1144037465621479582),(632,1360487031358234737061271220115465368170971140),(656,255045572327589054522597621764),(657,16711491747),(658,549497983914623011),(659,2150187987981889525463080228667396),(671,125908377247917),(680,4686026994657910317094),(687,9076838524641814241402),(701,563003285440004155),(719,554629177676250378731163729936),(737,1135039063399366828),(741,1053962173263544378),(746,1648386740300103782),(747,1648378493627318318),(748,1648386740300103726),(755,1080995317913796782),(756,9372054006909684719814),(757,1144045712696983726),(760,140754603155625),(761,463922444504809545),(762,292756517445337105),(821,125352446599209),(828,1012664271464551554390421651462),(829,9482770507297128644734),(851,1153061708313116862),(852,8191210140627843104791),(868,10219793473103403728900),(869,14352044320389790793794),(870,14499438098204019703812),(871,11946664089),(872,1058443780578132131),(873,14647012050793696116740),(874,14794586003383372529668),(875,14794766178158820032578),(876,14610172612439680614406),(877,89070979162196),(878,15089787958356128956422),(879,193140408490553001469529890820),(881,3252489),(882,3350793),(883,76776124706047714859458758),(884,137455464046739),(885,14351918195407746891782),(886,14462598659850004201478),(887,1416263395516071695166875080784786096824303620),(888,14794640053176776130566),(889,15052948535398095282194),(890,3763523139640452431888),(891,436900847075991583),(892,3219733),(893,3252501),(896,3252503),(898,20605184107796781495969785073182982164),(899,3219739),(900,1966228),(902,166075907614470545595699793420136657174546),(903,237708063293524588112805756934),(905,549500184615862322),(907,3252517),(908,193140409339130255956431208457),(909,3350821),(910,3252519),(911,3350823),(912,3219755),(913,2150158261098418866108090116431890),(915,16644464760),(916,193133457167108237248782532614),(917,2498849),(918,3350833),(920,3219773),(923,11695532999000167858180),(924,3350845),(925,10872832007),(926,262472305979671137239970709570),(927,3252549),(929,3252551),(930,11342651540),(931,1148557009375518910),(932,33551602663466231138893870),(933,14610298737421724516418),(934,53328394526728),(935,3187039),(936,15053020595190753755202),(939,46734680629268),(941,3219805),(942,14499618272979467206722),(943,10872832079),(945,12550643865),(948,10872832072),(952,94568872820780),(954,1085464828586475654),(956,1286291),(959,92369849565224),(962,139648849559678),(963,125355198398564),(964,10872914066),(968,126454710026342),(974,193138595286318041860627546116),(978,117658617004118),(980,116559105376340),(983,27490341003283),(985,10872832064),(987,136350314676344),(1010,89070643593240),(1013,8523726907),(1028,138549337931900),(1031,128657491853468),(1045,123156175143008),(1048,9335174032859279851704),(1061,140754468700224),(1063,76171514105143635567362132),(1075,1053966022695403578),(1078,136351992578200),(1085,12483231802),(1089,8043699253277296517184),(1092,139103926198485),(1103,56523665410635824920395910),(1104,1153060608667295901),(1105,8117526748223207784582),(1106,69827377766487),(1108,136351388598424),(1110,995415926722871430),(1112,990909029164671124),(1114,563009333559468092),(1116,563017029738209340),(1118,135802438246554),(1120,549497985189953586),(1122,1067470223769706644),(1124,136904298930375),(1126,128657693253756),(1137,53332622811168),(1139,1117014211945234516),(1141,1121528813467664599),(1143,9298136362446528184406),(1145,896273505350877192),(1147,8191345281056015605917),(1149,8302034752697527656605),(1151,1139548711078690936),(1153,1085496718316232877),(1183,16712130686),(1190,2023608),(1191,6308945942),(1192,6510272543),(1193,139105066270805),(1194,47834259308569),(1195,11946762393),(1196,811046),(1197,60480119693353),(1198,8412670162993314152506),(1199,1013405584475791494),(1200,71333670855769177309012108),(1201,9076798002144061595846),(1202,5838880799),(1203,193133457167108237248983973894),(1204,15089733908562725355524),(1205,129757741818061),(1206,563017030878896187),(1207,68726725025851),(1208,68726724984891),(1209,125902605230140),(1210,2150158270771006118228631549427716),(1211,9150418323259165704328),(1212,16980517093),(1213,1458197),(1214,12819316881),(1215,140754468954238),(1216,193138594917351635189179219972),(1217,4612154448320548675625),(1218,486445391383207977),(1219,140754200477865),(1220,68724309073965),(1221,828759099802067089),(1222,117110337847449),(1223,77380144799411771899379857),(1224,9445818464105129156753),(1225,1153058410315030681),(1226,53330676514841),(1227,619037123143232545580895387822),(1228,140754603155640),(1229,16175112365),(1230,1126035161471426738),(1231,108307600261140),(1232,37783433161278111927910445),(1233,14295572633),(1234,1062946280693801105),(1235,11342651464),(1236,130306959974460),(1237,5838880793),(1238,1139548160517644445),(1239,10403119255),(1240,1139545959749345458),(1241,136903627808937),(1242,563003286044188704),(1243,14161477780),(1244,14295695507),(1245,137451705688218),(1246,9076770979996407218326),(1247,136905708183705),(1248,140754603188460),(1249,1153060609606721693),(1250,1013428677710069917),(1251,140754200355032),(1252,16577396884),(1253,1135036313747824796),(1254,140754200338601),(1255,139649990410366),(1256,2150158270771006118235229424582662),(1257,1507491),(1258,1004422574141300882),(1259,1139545961427255474),(1260,1335444),(1261,1153060608667132101),(1262,12349317184),(1263,101715094208552),(1264,9482581286284998475860),(1265,101715093749800),(1266,2056376),(1267,92369178493049),(1268,102265454215226),(1269,7859114700806403817619),(1270,954858789118541908),(1271,1139547610023395481),(1272,1532088),(1273,12550742169),(1274,139104060407956),(1275,1153060609606852781),(1276,97318120980524),(1277,12349284499),(1278,3320801259330159706135),(1279,9408839395470833500310),(1280,9408852906269715611798),(1281,47834460618772),(1282,76473819315518733689266329),(1283,990912329042010260),(1284,1153060609606951085),(1285,105015240040582),(1286,68726724976685),(1287,544992186539212836),(1288,8191327264458147020934),(1289,68725651243067),(1290,563017030409093165),(1291,572025878931275821),(1292,117109935120537),(1293,132506923606212),(1294,1153061709319864540),(1295,633901773896604304574244364498),(1296,16980418733),(1297,75564763609927145485369478),(1298,1062952328209211555),(1299,140204713124056),(1300,69827377856572),(1301,887266306096152584),(1302,117110337847453),(1303,16711565481),(1304,1035930730243580061),(1305,69827176439895),(1306,619037425337775934047004246173),(1307,1139529467410686109),(1308,9335025397028340605081),(1309,12550865044),(1310,9445881521098324631742),(1311,1148522920890466438),(1312,9298167914030587977789),(1313,9297996750854388424749),(1314,1148557009979646172),(1315,67074236309530),(1316,8191345281055680061594),(1317,3948058149216841981988),(1318,1139548160853287085),(1319,1157564206682996820),(1320,8523595827),(1321,571990141984718890),(1322,468414498119122961),(1323,51682885672982),(1324,139653010940059),(1325,499958389490360388),(1326,4362215433),(1327,544994935452770340),(1328,1139547611433148585),(1329,10805059644),(1330,1139531116543770772),(1331,144294678971646624732516993322805295824902),(1332,463910896545333256),(1333,463926291318808617),(1334,4612172464368527048740),(1335,409607),(1336,6912622633),(1337,554002134774620196),(1338,37782916828106975730958372),(1339,1143983577336324105),(1340,3984965149814021595204),(1341,128655344099495),(1342,56630687899689),(1343,1062962223813861533),(1344,3837377677628094578708),(1345,35738087694377),(1346,141304223744096),(1347,4612122919273994133529),(1348,16980418765),(1349,1153058410315128985),(1350,328785314934104084),(1351,8449171795641484419092),(1352,454914145604149268),(1353,454911396825079828),(1354,3837377677627759034388),(1355,436884899660742676),(1356,752158315597078564),(1357,3579096243393221804052),(1358,633901773785365329449044320329),(1359,1157562001888608352),(1360,3726571092053158297625),(1361,1157564759191527550),(1362,6912696361),(1363,139649923358846),(1364,50583374045204),(1365,6308945945),(1366,1139523417479159965),(1367,139652272136318),(1368,139105066459262),(1369,125908645748885),(1370,463926292795432998),(1371,3837386691973973614627),(1372,1153058408905760952),(1373,9076766473646993752159),(1374,193138595101796555179694358532),(1375,67626139820052),(1376,563003285440184340),(1377,972894630655230105),(1378,1728660),(1379,118761551593620),(1380,68725651284027),(1381,8892393622246639665323),(1382,3837359656632314044433),(1383,9335025395928627650713),(1384,1532052),(1385,9335038908376978964628),(1386,136904701575352),(1387,16711491732),(1388,9445872512250876231885),(1389,1148544912666878115),(1390,140203907670214),(1391,3355844655),(1392,8523849822),(1393,53332421566534),(1394,1040434329870999715),(1395,136903493476536),(1396,131403183644834),(1397,9076770979996205047831),(1398,837765198806908986),(1399,9076798002144061571095),(1400,69827377725500),(1401,1148553161084821670),(1402,140203907670182),(1403,1080989263283986477),(1404,47834460635158),(1405,67626139820100),(1406,563000536661000252),(1407,9445877019149641695276),(1408,126455112474729),(1409,11946647699),(1410,9224430485583491784858),(1411,1108012515214745722),(1412,76775977033002188277334168),(1413,17047117950),(1414,50583374045252),(1415,47152018080079915230937104),(1416,463042169349179571497212215443),(1417,151102985151467319398692978347661892853792),(1418,995415926924337330),(1419,130300517498972),(1420,132506520682669),(1421,756671264898981928),(1422,8191322758108935512214),(1423,29319919527919614859747397),(1424,122602056810576),(1425,31435797966661147397750805),(1426,2576128491667288936085706539925510),(1427,69827377856604),(1428,1058450378587521197),(1429,1067482317055287474),(1430,1126004372998037667),(1431,14966317178),(1432,563017030879158357),(1433,1085496714625130659),(1434,3726625148994528288776),(1435,51682885672985),(1436,77380661308244735987212448),(1437,563000536660934676),(1438,483350),(1439,1139548161390157981),(1440,77077323026176458423263392),(1441,12949965645805820968966),(1442,2576175533690976350958313019916294),(1443,554626153516774707917492453380),(1444,1130524467246309524),(1445,3726571092053426774024),(1446,1139547611433148632),(1447,1139547611097522392),(1448,35738154803241),(1449,9076798002144061472947),(1450,1876180),(1451,9445872497403776942124),(1452,3542202751397847588882),(1453,837755296960454701),(1454,837764099160416317),(1455,2576128492272047016320048250077190),(1456,414377899861377029),(1457,65289927304971268092018711),(1458,193138594917351632440735694852),(1459,1117021365079736440),(1460,1783474932475453458),(1461,9445872500150610411605),(1462,6510207008),(1463,71335257415371104779002013),(1464,382828510462550021),(1465,141304224751772),(1466,1053962173263855674),(1467,140754200305879),(1468,1139548708125474840),(1469,136905171460262),(1470,1507475),(1471,9187316311155169304637),(1472,23576488718437918248665092),(1473,137455463973027),(1474,1270067323734286354),(1475,53330676416537),(1476,436884901003075609),(1477,6862963498123107049496),(1478,1107994371125469286),(1479,135255433273383),(1480,9076798002144061079700),(1481,140754468700286),(1482,1139547611433148600),(1483,1139541013557887020),(1484,1139541011611189272),(1485,534855084482324610611591454728),(1486,274854729019061305799199555590),(1487,1237051),(1488,12349317267),(1489,1008907482473668704),(1490,16912646268),(1491,138550814417020),(1492,314467600464844567239456849926),(1493,1116981778567045240),(1494,1507349),(1495,50583239335955),(1496,128657491853376),(1497,1139541012483776576),(1498,1153060607592235052),(1499,2056340),(1500,999917878962077719),(1501,9445872513900143747292),(1502,131957100593356),(1503,46730989215763),(1504,140202431144114),(1505,436871705521192977),(1506,2576128492272046993798200480104454),(1507,11145132046658270135612322542753264408291493150726),(1508,1153060609002799277),(1509,140754468700379),(1510,9445872512800632045688),(1511,3726625148992582090772),(1512,56631627399209),(1513,468430992873930793),(1514,30830265051100522454581254),(1515,123314344747336099095494722),(1516,463926292661215268),(1517,69825498636347),(1518,1008892082800304153),(1519,262470492148165809933201719312),(1520,2048768509300306193827614299308036),(1521,9445818463006959968432),(1522,139104127590618),(1523,139104127500461),(1524,139103993372892),(1525,53332421550100),(1526,436884902009765913),(1527,101553347939359301575114768),(1528,38385608647793190537371685),(1529,1053962173263708200),(1530,436896996973027348),(1531,1212563),(1532,11275501608),(1533,970583378695953346030236467206),(1534,35738087694368),(1535,69825498406943),(1536,77077655090088882574966870),(1537,140754200232062),(1538,8523825231),(1539,69827175915551),(1540,69822948040727),(1541,52232909922324),(1542,427877700808679444),(1543,35736879570961),(1544,1121523314097193122),(1545,7449493551),(1546,14462679751585358856222),(1547,1139548160047939757),(1548,141304223744064),(1549,35738154819625),(1550,141304223498319),(1551,35738154688537),(1552,797228950245154852),(1553,46734747738132),(1554,5704802324),(1555,105784551419031454325391380),(1556,8449279890830245142589),(1557,980472087565765057750176497670),(1558,5192928283521803164900276073914438),(1559,141304359002208),(1560,35735805788177),(1561,4612172464368527114300),(1562,436899747496984607),(1563,17046863998),(1564,2147688455),(1565,572010485097603104),(1566,8187830331),(1567,3837251552646923583513),(1568,69827176046639),(1569,139103590449325),(1570,4501505512371600637978),(1571,14295720089),(1572,31434469602905265302347797),(1573,89070979162136),(1574,139104126992484),(1575,468400752277372933),(1576,67074169061402),(1577,837758601670074426),(1578,37480611550194927575646228),(1579,842268249014116476),(1580,486445941138989091),(1581,77380144799411771899748512),(1582,13466600604851732316226),(1583,139104127500352),(1584,139105066909760),(1585,1769950940862922756),(1586,1135035763589218428),(1587,269902968788186869195566759980),(1588,3959676953),(1589,1085498367919128657),(1590,38387305919409498479984711),(1591,50583642480708),(1592,8523726899),(1593,123314971882583162079371284),(1594,2576118588751622079841602439282754),(1595,2150175607069896720337866078683142),(1596,980472087565787576298069237766),(1597,23576488677905521602330628),(1598,8052374124126931631161220175904774),(1599,66498742336053757865033852),(1600,9335183033460055146536),(1601,77380587638373576600780840),(1602,564532698138107373520033136656),(1603,17614096571487847502423012084151386128),(1604,136350717378624),(1605,1212467),(1606,6174711875),(1607,6510313551),(1608,123156175167584),(1609,69827176521775),(1610,1135009369202589819),(1611,292766964349345809),(1612,292766963879583761),(1613,1121531563320549592),(1614,72539460291987127899766800),(1615,628911625031406149845175746576),(1616,128654404575399),(1617,132502761799744),(1618,1126004372997906579),(1619,1466426),(1620,4686022492704597229594),(1621,16711639209),(1622,468430989316923400),(1623,12349276184),(1624,10201759768),(1625,81919790981188),(1626,3837377677625946963973),(1627,144294678971646624732517042862399854608390),(1628,3578961117263801163801),(1629,67076786634771),(1630,67076786659347),(1631,572025878663045180),(1632,74357571995958167096451285),(1633,837770694149808189),(1634,53330676514847),(1635,9445872493555486244908),(1636,9445872508951536042110),(1637,7969961829220125237271),(1638,972894629849628806),(1639,1026939476592181396),(1640,9408979025203304267960),(1641,129204629946502),(1642,1139548161390158037),(1643,1153060608667295949),(1644,1153058408905506969),(1645,139104932864215),(1646,3578997148809330630676),(1647,9445854497301537136824),(1648,140754468831467),(1649,980486294547367123758996799548),(1650,140754468692181),(1651,486445391383535689),(1652,1876053),(1653,4058752127208774099017),(1654,51682885673030),(1655,463922444504834121),(1656,1769982827371642924),(1657,2515211927937194430517762773352454),(1658,2576170576490284032236265043787782),(1659,990910679707459780),(1660,8523595814),(1661,68723839205421),(1662,3579060203603771072537),(1663,4612172464368527310916),(1664,121504424476732),(1665,972894629849669766),(1666,1067479020399337635),(1667,2150185509078721673959301611405318),(1668,1121528813467664568),(1669,436884902009708561),(1670,68725987041340),(1671,140204444623032),(1672,140204444623017),(1673,123709555384477),(1674,118780098020886115820675078),(1675,1148554810687758552),(1676,140204444491991),(1677,463918596079820825),(1678,1393944954803470532306562123364968728857985028),(1679,136905372737751),(1680,8523849838),(1681,4381532852079203354294823766138888),(1682,47833453846550),(1683,6912548886),(1684,56630687637529),(1685,140204444491989),(1686,105014636109986),(1687,1139541012483776675),(1688,463918595274227737),(1689,4990007617582793113798049062600742),(1690,14462814860124271362078),(1691,866596112242180292797012377630),(1692,136903627808952),(1693,32644834507279763174400009),(1694,68726657876013),(1695,1121517267924459668),(1696,140754200354985),(1697,9445818464107209531561),(1698,4612172457770383605820),(1699,8255103001),(1700,53332622319625),(1701,9445881521099398504607),(1702,9408965510005838848215),(1703,9335106465118356217914),(1704,102261628313658),(1705,1085480221749354653),(1706,1108018015256764582),(1707,1139548160853123229),(1708,486445941139071012),(1709,3984965149813551693844),(1710,68726658211900),(1711,563009333223923732),(1712,15053110669932885622814),(1713,105015307264163),(1714,138002401026172),(1715,9224362949179656364115),(1716,9335169526511678734456),(1717,12013813824),(1718,77380661420849022000152751),(1719,1148557009912512696),(1720,8117540287063797284998),(1721,11252991316006586122306),(1722,141303956119616),(1723,141303955308608),(1724,141303955292224),(1725,1157562009539035260),(1726,572025878931316781),(1727,1157562008465277024),(1728,140754468946013),(1729,139100973129882),(1730,125355198423140),(1731,101163458895933),(1732,69827176489007),(1733,12013682752),(1734,1466432),(1735,75566165760667020611002522),(1736,633902378359595186577796161735),(1737,75566940505900969258008722),(1738,9445818464106404249761),(1739,69827377872990),(1740,69825498636358),(1741,140204578537530),(1742,8117409651884117090444),(1743,436899746289295377),(1744,1067421839351619669),(1745,1153060609606901989),(1746,139104060407931),(1747,1153060608600146093),(1748,486445391383437348),(1749,1117008714118381652),(1750,139650325954686),(1751,1144042962843959422),(1752,1153061709319676061),(1753,463918595274252313),(1754,1153060609606901933),(1755,68726725173308),(1756,16175161573),(1757,136905774932116),(1758,9224430485583491866778),(1759,1139548161390289069),(1760,139104396026052),(1761,141303955062848),(1762,68725584339004),(1763,3837359656632313913361),(1764,8191345281055881388189),(1765,1121528813467279513),(1766,1062975420973654229),(1767,9298244510966569345148),(1768,2109625644956121478571089748893721),(1769,74357350594493037107789976),(1770,69825901346857),(1771,1531925),(1772,9298244510967307911292),(1773,391853302507372569),(1774,172884213632034432662837222096924932440070),(1775,563005485268705340),(1776,14295720093),(1777,1153060609606951147),(1778,9224358429639325401245),(1779,986392784549593245),(1780,13540261456164526620678),(1781,1212474),(1782,436871705521209361),(1783,120960574849172),(1784,1153060609002922204),(1785,563003285440069652),(1786,8117553783565672751244),(1787,3984965149813551734804),(1788,4464598510128509558804),(1789,129205166956698),(1790,8707655931443618734229),(1791,1153054011731583152),(1792,792729753295806604),(1793,21103725760616665366375855197088481352),(1794,116004651442196),(1795,3837377677625947004933),(1796,1157562008733728868),(1797,1157561452132761696),(1798,140754468946125),(1799,140204713124045),(1800,136903761911961),(1801,131956697014313),(1802,105784551419033649657618455),(1803,1080990369708310633),(1804,126455112343653),(1805,9298122875837371654184),(1806,9298167937125164507176),(1807,14966317115),(1808,9445858998145606287404),(1809,1153060607123480733),(1810,1582191369562944595472505284722692),(1811,76473192162263870943240276),(1812,16845365358),(1813,483366),(1814,5192923331761314468430139832377428),(1815,1139532215987470420),(1816,9150611997834485768276),(1817,11878801468),(1818,1153060607123234942),(1819,633893310382813303043425280134),(1820,963862682589790233),(1821,1108004270019068039),(1822,12349317273),(1823,2550341651),(1824,9408979025752724644060),(1825,1053962173263528008),(1826,141304358772860),(1827,9408965510005369086167),(1828,77380587633873826204000376),(1829,1053968221517553861),(1830,1053965472738410592),(1831,1053962173935091798),(1832,9224371956933029716122),(1833,1126035161202704531),(1834,9372085528807870210174),(1835,67707963172961480080547988),(1836,128658230165717),(1837,3837341646082565283910),(1838,76473192175779618567659616),(1839,1148557009979580636),(1840,1148553160681996466),(1841,9408947492308324499622),(1842,9408979023553500029150),(1843,1062978170289602773),(1844,74961370768929030977552477),(1845,33551713343930673396203569),(1846,628950013407461923093472321662),(1847,9408970009756571443397),(1848,140203907670230),(1849,1053967671761666148),(1850,3837386685926861209608),(1851,1053962173263577112),(1852,1139528917520195737),(1853,9445881518900173824215),(1854,9150670558377631498360),(1855,9150670558376892497964),(1856,9335183035107242082328),(1857,1148522371134759059),(1858,941309501624598596),(1859,140204578537635),(1860,98531291680774055216578568),(1861,76473192162267170082062360),(1862,64986662688296940915032211),(1863,75566940483363176556175494),(1864,76473782579687363580739704),(1865,76473191901026502099288212),(1866,729669461565677652),(1867,594282856345897863053374226580),(1868,141303419363557),(1869,140754468831419),(1870,1139543212245549260),(1871,628950013739552860415534465197),(1872,3837377681477190885412),(1873,76776124724066510945616045),(1874,15302434957),(1875,23204159874493028701291727454181362546000450560044),(1876,626472016786270549665547255956),(1877,76776124724066510945230941),(1878,3837386673830354034724),(1879,9335137994716143583429),(1880,982954919004692093313122091012),(1881,963872585308692577),(1882,14361993223),(1883,117656267792451),(1884,572010484829167686),(1885,499958389490360356),(1886,973052910991620419142946406432),(1887,76776124715058761935061165),(1888,85768819892295),(1889,76776124724066511281193180),(1890,21103583761463496377078551234965151750),(1891,1947304460243947265236514482880518),(1892,9335183024664633507926),(1893,76473192175779617627676768),(1894,9445872513899002306656),(1895,76473745654664669766590560),(1896,436901396898914364),(1897,8523595835),(1898,2576168108166766727939127672700934),(1899,8264871014483444801632),(1900,237708063994622468350447648774),(1901,47833453600787),(1902,1765480330611736622),(1903,1139543208688459916),(1904,505136059878268190525427335292),(1905,114905475416096),(1906,76776124724066511281193053),(1907,1139539363417522260),(1908,436900844190040081),(1909,9335115469570643828884),(1910,1134975282731212871),(1911,3579091739247999885385),(1912,16644210808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bce378829d189d 0x3ec37f870318c6 0xf442e9833109aa 0x154c15e8a510052) (w 0x29c4693895b12b2 0xd0c5074ef583c6 0x3be630a82d49def 0x3bd277dcad110c5)) (q (w 0x13446ea4efd8ad6 0x3ae42a686909dff 0x3c06347860705b6 0x1d22781c4d11066) (w 0x10cc2314f0583be 0xa8c14e86ec9e0f 0x13dc346875d0652 0x3a84301851d092a))) (q (q (w 0x135426683430a6a 0x3c2e08b82d49e13 0x1b1221fc43f0ab9 0x62c7124f0d9b82) (w 0x13fc16d82dd0306 0x2132712cc8f14a2 0x1062787c8570686 0x318c1fb82dd0162)) (q (w 0x3a82788cc8d0d9a 0x13e427a832903fe 0x3c4e1a1837106ea 0x14d265ac0171969) (w 0xf445ce4f15869a 0x2944348864714de 0x318c16d4b9d8d1e 0x21a4541884c9e2f)))) (q (q (q (w 0x3c240ef8b9c9e33 0x21ac43282db039a 0x19ac537886910ea 0xa5c194818b0306) (w 0x2cbc2264f099506 0x185465383390c96 0x45416282c70c36 0x1d7208acf0b08c6)) (q (w 0x192463a8741092a 0x28cc1e6835f0c8e 0xd7e2198eb71d72 0x31d62e681d70ab5) (w 0x7a2712ce250831 0x1d2c34682790e3a 0x180c28e851f12b2 0x3a8429a83b1091e))) (q (q (w 0x342785c3430a72 0x1d2c00f83f70df6 0x2d7c1b84f1b882e 0x2564782868c9e3b) (w 0x14d424a848f0c06 0xd0c0e682c11d42 0x36366c682d49e3f 0x2fca774c0911dd1)) (q (w 0x19fc2568f218b4a 0x452791c6811c1a 0x3bcc366411585ce 0x174c07d86ff0e06) (w 0x256c15d82bd02c6 0x78c5388dd51a4e 0x3c9616189b09de7 0x3c9e16a86191d3d))))) (q (q (q (q (w 0xc02645cc8b05b5 0x15ac6ea8d2712b2 0xd24592430183c6 0xa7414a868d0af2) (w 0x80c3038d590a6a 0xb6c52882db12b2 0x2c341d885389e53 0x407d4f2b8692)) (q (w 0x1bb436c8f110e02 0x236a000cd9f02b2 0x2c06580893b0ada 0x105a77acef51215) (w 0x1bf40684f11874a 0x71c0e783f70daa 0xd0c7508a91082e 0x33d427c868e9e5b))) (q (q (w 0xdc40fe83dd0652 0x367c0ac86f506ea 0x7f427d83289e5f 0x2e72798c37506e2) (w 0x3bfc1af4f338316 0x3cd6075894e9dff 0x13f208ac1151c79 0x3c2a0c6c4ff031a)) (q (w 0x28ec6614f0b941e 0x3ce63108b949e6f 0x4400983a10675 0x16941ab8a65085e) (w 0x270c76183c50d8a 0x464502868302aa 0x281625f80e308be 0x3cee08a80e305ae)))) (q (q (q (w 0x77c5ce818b1625 0x3cf64cd891a9627 0xc1c0b78d0b1bb9 0x3cfe31f868f09aa) (w 0x245c79f8ad110e1 0x247c1e488531e7a 0x114c47287b91156 0x2c4c16d4f3d81c6)) (q (w 0x294434886470c92 0x2c4e4a88a331b32 0x3cfe2688eb70602 0x3cf479f88a5128d) (w 0x3cec70d845f08a6 0xfba79ec11508a6 0x226279fc53b076a 0x3cf44468f3b114a))) (q (q (w 0x3b1a79ec11508a6 0x311c439830702de 0x24ac5708f4189b2 0x20dc44789151e76) (w 0x114c79e88e90f7a 0x383208ac103022a 0x105c262833d1e1a 0x123479283f1080a)) (q (w 0x200c40b86571d86 0x20444038a831e3e 0x3a8a786c8190c52 0x205c796848d176e) (w 0x2044403878f1e4e 0x1e2279dc80b0aea 0x45c06b8f3d93a6 0x40c78688011e76)))))) (q (q (q (q (q (w 0x15d4779880b0aea 0x1e3c40688071016 0xac17041178206 0x2bec3464f3b8052) (w 0x45408b84629e87 0x45e08a881d1e0e 0x3cb440b899b1035 0xf24400880b0aea)) (q (w 0x2044231c81f092e 0x3c1e081878f100e 0x20727a2c99b1269 0x45e08a81171e0e) (w 0x206a33cc1830cf1 0x29f440c82e71e72 0x3c1e22c88131016 0x207c79cc8a51025))) (q (q (w 0x45408b84591e0e 0x3c1208bc1150ffe 0x191c32482db07ba 0x3754528869109fa) (w 0x2d544484f058d1e 0xb0c17382ce9e0f 0x45408b88049e8f 0x105c1f88f24822f)) (q (w 0x3d2632b8ea3091a 0x19944938d7f0351 0x45408b88149e97 0x134453e8b12822f) (w 0x1ffc40388131016 0x201408b8453022a 0x12a472e4117822a 0x45408b88149627)))) (q (q (q (w 0xb5430a8b52822b 0x2d4e62e85a0822f 0x317652f8a0f0692 0x1d2272ec6ff01f5) (w 0x18f47724f4d892a 0x3232772c68f1e0a 0xb6c198832f1e62 0x3b962ba8a511dca)) (q (w 0xb74631860d0689 0x3cec6cf80010dda 0xa740fe83768003 0xd1627b84f50652) (w 0x76c1a28c8d0001 0xf3c26a8c8b03be 0x3c6477e85751dca 0x3840818f270ec6))) (q (q (w 0x2cbc22143778866 0x3a8c75f86170c7a 0x3c7c7968859091a 0x22dc497836511ae) (w 0x19ac79d84331dfa 0xcc478988b2965f 0x257475588449dcb 0x18f4302864b1e12)) (q (w 0x24aec68f14a2 0xf3c0ef81db068a 0x3b9426a8c8b0003 0x3bf4070876312ba) (w 0x3aae33581030866 0x2cf426480eb1721 0x3aac3b1886912ba 0x3bf40708b2f0c52))))) (q (q (q (q (w 0x4541bb81030866 0x2b8464a868e86ef 0x21dc1838cbe92bb 0x32340004b2f927a) (w 0x322c000c1df068a 0x2e4626a8efd0aea 0xb7264ac0a71011 0x2bbe15b861b15de)) (q (w 0x13243148eab85aa 0xddc3b1895d165e 0x38408a81031dfa 0x2a0c42843778866) (w 0x3843b18f2710de 0x242c2b58ef492bb 0x2f1467a88c0965f 0x77c1a28f2f0682))) (q (q (w 0xfc456684d505b6 0x111422388cf06b2 0x2cf434780eb0992 0x2b4443782b90c96) (w 0x4544ae8e311212 0x238445387b501c2 0x10cc59786290a8a 0x132475543458206)) (q (w 0x2306488862915c2 0x23024aec0a70f51 0x40c1bb8b2f068a 0xd1621980e1022a) (w 0x1eda1bbc0e11de1 0x73c78a48c18ef2 0x11141ac8552959b 0x78c6938b2f81d6)))) (q (q (q (w 0xdda718c51b0ace 0x2b4443d4345868a 0xe9433c87509d57 0x123427e84ff082e) (w 0x192416d8ec304f2 0x1a4431e86050c8e 0x2bba772c68f14a2 0x3bd616a8ef18c2a)) (q (w 0x19e427f4f058992 0x166c3418751091a 0x199452f8c5d0b1e 0x192c56888249e13) (w 0x1a247014f138d1e 0xa6c1944e038c8e 0x317478cc18b1e2b 0x380c3468ed50b9e))) (q (q (w 0x133450783430692 0x3c4a62ec51b0ac6 0xd1407081151e0a 0x1a441e88ee4868b) (w 0x2e444684e039e76 0x3840818e0309a2 0x3d347774b919d6e 0x1a3c32486471dfe)) (q (w 0x3d347124ee58d22 0x3b9448b8571159a 0x191c32482db03be 0x294434886030c0a) (w 0x3b9675b868f1baa 0xb5416382c50f49 0x3845c88ee509a2 0x21ba5c8c34506ee))))))) (q (q (q (q (q (q (w 0x2e444828bdb15a2 0xbca5c8c34501c2 0xd140708b9115a2 0xb6c1b18c7485e7) (w 0x1a3c41d86070d22 0xbcc41a84d11e06 0x201c70142f3868a 0x3a7c7868800868b)) (q (w 0x471588030cae 0x202c2ba834509aa 0x207440884331dfa 0xd1617981030ffe) (w 0x202c7518f1f1001 0x18145668e25091a 0x201c347863d0c06 0x200a5c8c81d0ae2))) (q (q (w 0x44008e2b1e92 0x135440583431e3e 0xd1440b85711722 0x10cc77e88190c52) (w 0x204440e88070206 0x3b92000c2f30ffe 0x440984d11c06 0x20443ff881d100e)) (q (w 0x201c408846305e6 0xbcc40e87ff0f1e 0x25439440018206 0x9d463882da85e7) (w 0x5640c6434584e6 0xb740ef8ec3091a 0x294444c863d05b6 0x1e7c4438ae10d1e)))) (q (q (q (w 0x2e4677886ce88c7 0x118c26484d1111a 0x211a231c8050206 0x221478f83431e92) (w 0x15c4440888d0c52 0x192c4318dd51126 0x222c57088990d1e 0x2f5c0c64e03912e)) (q (w 0x380c07b80f912d2 0xb7456681df03b6 0x2944301864705b6 0x1e7c44088870d1e) (w 0x63644b85711116 0x114431816f0de9 0x22641b883791e92 0xd0c24b84f5108e))) (q (q (w 0x18a44428f2d1e3e 0x13444468e311126 0x15c40c684c909aa 0x220408184631122) (w 0x209c44b888b0f3e 0x2cba000c001022a 0x78c2b58d2712b2 0x118e5488890831b)) (q (w 0x384597c2e705ad 0x6a635c81a89c07 0x389631182e70c71 0xb2c0978dbd0021) (w 0x3b9670180009c63 0x3bbe42c8dbf1271 0x12b4778c5a5043d 0x3bfe3408e0d0cfe))))) (q (q (q (q (w 0x2dcc781c2e70c6d 0x29f44054f0d8c46 0x29f456a881894fb 0x29f61738f0d1026) (w 0x45453e8ae1103d 0x204a53ecee50002 0x3b9453e84d11c4a 0x4e253ec001022a)) (q (w 0xfdc07d413982e2 0x5f41934e2587e6 0x29f470187fe9dcb 0xd0c1b840018002) (w 0x380e452888c94fb 0x1a3a373c6210dcd 0x18fc768caf11da2 0x3bf61808efc9e1b))) (q (q (w 0x200a5a9c3a916a5 0x3aa41618aef1c3e 0x28e440c80e50c52 0x3aa60728dea9c3f) (w 0x4540818efd1c3d 0x28e440e4e1f8002 0xb1c16287869473 0x45470f8a389e27)) (q (w 0x132408b4a398002 0x20bc41683651d8a 0x10ac24687931052 0x45e2a283ff01ca) (w 0x275c16382c50efd 0x2fcc08b883b0c52 0x39421584a90976 0x408a8a3907fe)))) (q (q (q (w 0xc1c3b18876822f 0x40c77e893d1e1a 0x217c183884493af 0xf24541887c9473) (w 0xb543bc8cd29c3f 0x392c4eb86291c76 0xffc21584ab085a 0xffc66749d781ca)) (q (w 0x275c762c0e519a7 0xc1c623880293af 0x275e4eb881f1e1a 0x21ec78fc30715e1) (w 0x251c40e8e691bc2 0x2b824ebc3ff13ae 0x275a665c2dd1996 0x275e08b8001022a))) (q (q (w 0x12346f08f1f1049 0x210407287ff0856 0x4541ff811713ae 0x16945ba41178002) (w 0x1a0c54186c50b6a 0x3a9c30b84010d02 0x3acc0728acf097e 0x45c0008115188e)) (q (w 0x1e0c1ef86dc93af 0x3c821efc5d70e92 0x1a0434186c50b6a 0x2b3c25f86170802) (w 0x9e42a683de9cd3 0x254421b86910a02 0x1814323864905b6 0x3a9e268868f0c0e)))))) (q (q (q (q (q (w 0x4544eb8e690ffd 0xc1c78649d78002 0x39a648f8de110e2 0x25440ef8f331d4d) (w 0x3adc16d8a6f11fa 0x134434786070c7e 0x247c7348f389d67 0x39a60818efd1d66)) (q (w 0x39a44a388a51239 0x408b89d71c36 0x26c616489b0822f 0x275e6ea8aeb1a4d) (w 0x4575c0e5165d 0x4e41814117822e 0x317c341413985fa 0x2b3c30b8401097e))) (q (q (w 0x38c7828ae09c37 0x386c44c8e031132 0x608b8001022a 0x2d8e3258b631679) (w 0x608b80011009 0x45e2b583011de5 0x2a0c40a876310e5 0x2152180c837111e)) (q (w 0x2052701c3011d3e 0x45628e1b81c2 0x393436289da9cd3 0x194c4cd85bd0a86) (w 0xc0470188550caa 0x2d8c79288728603 0x3cd24edc7bf0c52 0x2974070811d164a)))) (q (q (q (w 0x20540be81df006e 0xca47948f2b0412 0x22bc14b81cd0582 0x18f42af4b258f7a) (w 0x2c342468ebf1d46 0x245446983630686 0x45c4928c8b03ae 0x40c47488af0f7a)) (q (w 0x24a448a8b2510aa 0x408a8837111e 0x248c08089db1c36 0x249408a8e690602) (w 0x223c4948907022e 0x23a445787bd106e 0x2052080c0010206 0xc0657084c91722))) (q (q (w 0x3b1c1838ad110e5 0x1ef40818c8b03be 0x20540708ae109b2 0xc0448a88e91256) (w 0x20dc08a81011256 0xb5a080c001111e 0x2b5449243019922 0x2a944f888728abf)) (q (w 0x404173855f05ce 0x4060008837022a 0x1a0c6ab85a51c99 0x2b3c25f86170802) (w 0x40408a8927102a 0x3d0448a455f8002 0x1ef4493899b1d8a 0x2b8442a810311d2))))) (q (q (q (q (w 0x24ac41b83c9106e 0x444781010abe 0x15bc7854001822a 0x157401b88f28203) (w 0xd0c08041158426 0xf441e786908203 0x9e40108f428abf 0x1c0c37c86f101a2)) (q (w 0x157c05880fb0dfe 0x1c0c13c86f08df3 0x10643028e250d1a 0x1d1237cc55f0df2) (w 0x3c041af48f381c2 0x27ec3d9435f89a2 0x27ec3d449db93a6 0x140a567c2e313a6))) (q (q (w 0x2c960c58329012a 0x2e4624a87490d21 0x62c1ad82791739 0xd7c4a88eb90d22) (w 0x157c79d84d11d4e 0x140c13a82f286bf 0x135437b42f38652 0xb6c37c82dc8def)) (q (w 0x13441af8cf88df3 0xd7c1978b0c86bf 0x1bdc59286f8973b 0x1e2237ccf3b173a) (w 0xb8c4fd89d311e6 0x3a82645c001173b 0xb8c4ed4cf98ade 0x35c0708f3c93b7)))) (q (q (q (w 0xc2c65f4e0385ae 0x3a7e4fd87889cd3 0x33d2753ce3d103d 0x15bc52d4eb384f2) (w 0x2b4e2008ad29d6f 0xb8c4e989fb1055 0x249c6bf8de29d73 0x38347654ec58cca)) (q (w 0x20aa762c6811d8a 0x3b2e16982c7058a 0x2602779c29b0655 0x12b44104efd808a) (w 0x355c74e4f019b5e 0x208448989531d3b 0x163c0e681c09e0b 0x1234751868310c2))) (q (q (w 0x231c3ea81031e5a 0x322c4a4857112a6 0x3c1449b8c8b11be 0x3c166458913128a) (w 0x1a0c6ab85a51b5d 0x1b145028ad31692 0x39425f8e3505ae 0x2b4e568887e940b)) (q (w 0x210c7828a051041 0x27ec3c24a059916 0x3c2e1718f0593a6 0x3c12502cc8b140a) (w 0x322c5028f0d85ce 0x21fc1618aa6940b 0x28144a589130212 0x2816645889b125a)))))))) (q (q (q (q (q (q (q (w 0x331469e8a670645 0xb543bc89ce954f 0x322c502882101ca 0x28164f8887e939f) (w 0x1a3a12fccc504bd 0x3c7e3248c8b899a 0x31524b4c9690ee5 0x1a32790c6050c8e)) (q (w 0x1b840254f2785e6 0x173c0f44f298d9a 0x13042e086829e5b 0x12b42d28e769e5f) (w 0x1ae46ab86810cfe 0x13042568e769e63 0x3cd61a4841c9e67 0x2dce2468b730d01))) (q (q (w 0x3b126fac4ad1be9 0x35fe3328d7f0cae 0x3b161fa83f70249 0x37065dd8eaf1b81) (w 0x44a757c6571dfd 0x17443a54eff8076 0x75c01b82109e73 0x299e69e8a669e83)) (q (w 0x2ec27a1c6570d01 0x1d627a4c4c1095a 0xdb41f1804b0dca 0x140c089808f0eae) (w 0x16ec341404b883a 0x7dc4e783108dcb 0x3d3e2bc87489e9b 0x25e43f98bcf0fcd)))) (q (q (q (w 0x3d3406589cf0fee 0x163c6d2868e979f 0x31763328a5f18ba 0x25e43f981010fcd) (w 0x273c3f887e30fd2 0x273c3fb87f9179e 0x2f3e2da86848203 0x1ae47988b790982)) (q (w 0x3a862b98ea09b4b 0x404798cda50fb1 0x312a080c9cf0fee 0x12b447b4f4d93a6) (w 0x2b2e2d28aca91ef 0x3d4634685cd0bf5 0x3d427a9c99b10a5 0x624194828f0b5e))) (q (q (w 0x3d5e2ba81c09eab 0x2d927acc85d10ae 0x44c0888205019e 0x3d642db85fa9eb7) (w 0xa5c1478b5f0af2 0x62461c829507b6 0x3d66325868d0b9a 0x22cc2eb85a114bd)) (q (w 0x1a347ac8389117e 0x1bac3bb82970cca 0xa7414a806f0f02 0xf7432581891872) (w 0x62419483db1eaa 0x32cc188406f8c96 0x34543048ab68713 0x16862b5841d082e))))) (q (q (q (q (w 0x1bc1f183a50711 0x1bac39a8753061e 0x1bdc27f85030de2 0x26545b68c390cca) (w 0xca414e8295052e 0x2a479f406f8312 0x18f432b8f5500fa 0x273c33285af1d86)) (q (w 0x3a8c4248bd680fb 0xe26246863d0c8e 0xc3a3bbc7390d1e 0x19943bb868f0c96) (w 0x337420a83788eef 0x296a55bc0470aea 0x2f142b98cb38686 0x1a3455b88bf1266))) (q (q (w 0x135427a86dd0712 0x2db461c807d0eee 0xa7414a8297132a 0x125424681890652) (w 0x1f64e7810100de 0x1cc43758bff061d 0x14041f187550ea6 0x21323bbcb6d0cca)) (q (w 0x3aec5e24ab79336 0x236c44e866b11aa 0xd440928ba89a2b 0x30ec5e28ed50afe) (w 0x2db426a86f10e16 0x1a325d4c68d0312 0x2adc0c48c391a2a 0x1ddc26a86dd0712)))) (q (q (q (w 0xa74037849500fa 0x26541948297052a 0x6245b68c39139e 0xa5c5a5406f8202) (w 0x1bac3238c9280fb 0xf8c3aa87530eba 0x191c75e87548713 0x2db4280868f07c6)) (q (w 0xc3c39c87508eef 0x324e32586470c92 0x345637b82f30d1a 0x23dc2bb8d5717e5) (w 0x20945af8ebb8cae 0x20d468a83050526 0x140c26484d107ba 0x1e4c417866509fe))) (q (q (w 0x20e279fc3291052 0x191c3a48ec31e12 0x1a4434782750c7a 0x20fc4148793105e) (w 0x4427aac495091a 0x111c39480eb14ba 0x3afc346861704ea 0x19944118c931d46)) (q (w 0xca44148793105e 0x209475d89d0888f 0x111c78c83050526 0x132426a84d1106a) (w 0x3cfc24684951eaa 0x1e4c41789cf08d6 0x30ec19483251052 0x111e080818900de)))))) (q (q (q (q (q (w 0x324c75dcc410e51 0x1bc223882c9d7f 0x111e2d785fa80df 0x195c47b8d571ce5) (w 0x111c79fc91710ea 0x33d42bb868d0b9a 0x3afc182829316be 0x33e41948c8d051e)) (q (w 0x157c0fb8665064a 0x13442648d9f0dee 0x140c1ee83db09fe 0x15dc6ab8b66888f) (w 0x21ec5af865711ee 0xca468a83050526 0x13242af8665132a 0x247445f850307ba))) (q (q (w 0x111c0c484ff09a2 0x62461c806f03ee 0x7940dd44478202 0x1b641ef82450da6) (w 0x1824346827505e6 0x105c067860d0c0a 0xe241c083a50eae 0x30ec2af8baf191a)) (q (w 0xca44ca85030dee 0x7dc0ddcb250312 0x1bc22381891872 0x3a8c42442458202) (w 0x111e332863d1926 0x15bc1ac8445122d 0x1054075837906e6 0x1ca452e81130222)))) (q (q (q (w 0x132426a84f504ea 0x111c3478a330d1a 0xc9424a848d1872 0x34560c483290abe) (w 0x360c18182830639 0x3c240ab8e730266 0x123c24a874913a2 0x191c31e86910abe)) (q (w 0x22ca0abc2c30d1e 0x21d26cfc32f0a6e 0x367c3a481571e12 0x191c6ab86830b4a) (w 0x1a44347863d0c06 0x12344bc848f092a 0x367c67a41578abe 0x15bc2984f098c06))) (q (q (w 0x15dc2bf8f3f0686 0x1354264855f13a2 0x367a7aac68d09a2 0x3c247aa8f59866a) (w 0x944149815709aa 0x11ac68a8f19060a 0x125461c81f7139e 0x1bc1228979091e)) (q (w 0x624194855f064a 0xaec29241578202 0x1ccc39a86d30dae 0x163c5f085368a4b) (w 0x2124751868310ae 0x33420a8bb71d46 0x297408980cb019e 0x1a3426a82750e52))))) (q (q (q (q (w 0x30e40fb84470d1e 0x12344bc848f092a 0x34560c483290abe 0x1a3c3bb86031b3d) (w 0xd3436f81128eef 0x3cfc20ac537082a 0x2f126cfc5770afe 0x3c243468d9f1eb2)) (q (w 0x1ddc26484d509a2 0x3c6418282510526 0x157c19481571a2a 0x62461c81f7064a) (w 0x9144bc84950202 0x354c47f415780de 0x163c29b47779d46 0x24cc31e86030d06))) (q (q (w 0x23dc74848ff92f2 0x2654182887b0cae 0x1a3c51984c9123a 0x25e4499834311fe) (w 0x40446d885d091a 0x91424681570eee 0x3c44649406f80de 0x16820abcc8d0c0a)) (q (w 0xe041d283df06ba 0x157c3768c8d0712 0x11c2ba8f5a848b 0x9d46158743048a) (w 0xc940ab868d05e6 0x2c9461d83290abe 0x134428186f7191a 0x19fa122c18909fe)))) (q (q (q (w 0x195c47b857704b2 0x6ec43c8b5f19f2 0xa5c18282931236 0x140c26484d1048a) (w 0xc943328c8d09fe 0x21e2179c1890652 0x19543298b97060a 0x12343408f430d0a)) (q (w 0x6241928c3905e6 0x40403789410d8a 0x195c68a8c7e80df 0x91424688011d46) (w 0x273c03781a30cca 0x4040c48c39064a 0x33e44bc881685e7 0x2f145c841bb8376))) (q (q (w 0x15bc20a45a1892a 0x1474347853309aa 0x205c62e85a10c8e 0x201c0dd848d12f2) (w 0x944149829b052e 0x30e4192806f05e6 0x62461d83290abe 0x6ee037881b0202)) (q (w 0x2072179c36d0711 0x2d5a037c06f0376 0xd820ddc6810cae 0xdb61b983790ad2) (w 0x31ea1b9c5b713e9 0x36fc41e438998c6 0x16861c484159046 0x10743ab832f05e5))))))) (q (q (q (q (q (q (w 0x25ec61c855f0226 0x1d5e14a8cf285e7 0x2db44ca84150cca 0x195c1768a2f0312) (w 0x1f223bbcb870586 0x23fe32b87971b7e 0x23fc3bb808d0225 0x6245c38dd70dee)) (q (w 0x23fe16387708eef 0x22ea2d0c3cf0b41 0x1bb25abc8491b7e 0x13541e782950b42) (w 0x10545ab81890652 0x16861e78b80882b 0x192c3478bb70829 0x2b5c06580cf0166))) (q (q (w 0x3bfc20a4b578196 0x2a441f144158312 0x1a3c2d0837d1166 0x2e5c29e8eff0c96) (w 0x1d6420a86550ca6 0x13541e782950dba 0x624194864b0d1e 0x1a3c26a83cf1d76)) (q (w 0x2d5c05983290c96 0x10560c485030eee 0xf3c20a81f71d75 0xca4325868f09aa) (w 0x30e43bb80b30312 0x13045f944158312 0x16dc34286550ca6 0x208c41e86b91b7e)))) (q (q (q (w 0x2c9420a45a18ffe 0x29c06d877e882b 0x523bbc7ff1046 0x2e460538b578ef2) (w 0x1ae45b98c2b90b6 0x123405981bb0cae 0x201c06d832c8377 0x4943258ca898bb)) (q (w 0x125464e86f10e16 0x1ae40b788f5091e 0x3cc0778bb70d02 0x168415c8b3d1872) (w 0x12340dd818915ae 0x32a6080806f082a 0x173442d86b91b29 0x394448d4cf38d1a))) (q (q (w 0x34563418dbf17ce 0x1a145b786b90029 0x345432a865317ce 0x2f6c34784c919e6) (w 0x192c0c48329051e 0x4f406d89cf0346 0x19944e78c7f0346 0x157c75f41a385da)) (q (w 0x30e44ca832919e7 0x317459e80f30312 0x32a40d181f70a46 0x125424686650376) (w 0x68e080806f082a 0x1a0468a86b910b5 0x69c5db816d02ce 0x199456b8c7f17b6))))) (q (q (q (q (w 0x36c00a416d85da 0x1a045b986b91953 0xb944f28b73891a 0x32c5e185a10a46) (w 0x68c04281bb02da 0x4044e78415091a 0x1ae4791416d80de 0x2fea0d1c83d0ffe)) (q (w 0x157c63d83890c0e 0xe2614b83288377 0xb0c5178b890345 0x6245fe44158cae) (w 0x5b420a80b30b43 0x4a037c06f0202 0xb520b6c077179e 0x205420ac0a71922))) (q (q (w 0x274c18049e58586 0x18542358aee945f 0x2f3e52e83ae95df 0x2bbc16a80cb0226) (w 0xeba5fec4c90f7a 0x24545fe8185020a 0x1a3434789ab04f2 0xae46348b3d1c56)) (q (w 0x21544f288730c96 0x4044e787bd0cca 0x1c1455f4d1580de 0x1a3c302841a8e0b) (w 0x3cc55e83af0036 0x3244089810d0356 0xc144398ad10196 0xca419282930536)))) (q (q (q (w 0x1ef445788e90cca 0x1a3413c8b469b2b 0xb7417086070576 0x2d1e06780cd020a) (w 0xb6c6118eb30d21 0x308e30386051e42 0x174416d860d18a9 0x1a3434783af04f2)) (q (w 0x5fc5a38c239846 0x199468a8d95030a 0x4043de88af11d2 0x3b3c493410180de) (w 0x1b925a3c81510aa 0x35fc40a46e58982 0x3154541887298ab 0x1bc0808b47106e))) (q (q (w 0x148c1728ba298ab 0x404037881518aa 0x2e8e37b8f2680df 0x1f740538c4b05a9) (w 0x1f7c18582c318ab 0x42465f8d158fb2 0x12546494d7f8ff6 0x18fc4618947048a)) (q (w 0x163c77185fc9b3f 0x2302748c4971662 0xea428148c1814e 0x30e45988579178a) (w 0x2e1c14a829d0312 0x3ace24b868f0d1a 0xc3c7598e911175 0x173426a86f10e6a)))))) (q (q (q (q (q (w 0x157c6cf868d0d1e 0xa3c4ca81891872 0xbb45c38295053a 0xc3c24a8ba89d67) (w 0x1cd44618947048a 0x367c34784d50de2 0x2ea60c48c390abe 0x2ea41838e9110f1)) (q (w 0x157c6cf868d0b9a 0xa5475981891872 0x26545c3828f053a 0x18fc24b8ba29753) (w 0x30e45d48841105e 0xc2c4ca4ba98312 0x3a445c488409d23 0x1bc3608d7f1752))) (q (q (w 0x31543ec4b89939e 0x31562cb866e9753 0x27446bfc5910cdd 0x125c31f8c3b18aa) (w 0x3afe3bb82d49d67 0x3b3e02385750411 0x1a342e68d430fed 0x1f7431f8b310b1e)) (q (w 0x2f842934ee38ff6 0x183c0da85210afe 0x149418782b91c56 0x44c06780cd0822) (w 0xca426a8cf3011a 0x123c6cf868d0d1e 0x251c1228325092a 0x30e40fb88c311fa)))) (q (q (q (w 0xf3c5d141b58312 0x230440e42458d1e 0x912290c85d10f6 0x30e40da863f092e) (w 0x6d60fb8ee30312 0x140a293ce690ff5 0x62461d86f705e6 0x3b540f6893c85e7)) (q (w 0xdc67a82110d1e 0x2a5c089880901e6 0x62416a80cb01b6 0xbcc24a88fd1186) (w 0xca4161828f0526 0xc94182887d1e32 0x6247488c39103e 0x312a01bc1b50a4e))) (q (q (w 0x20220dac2d7014e 0xdc5c442f381b6 0xde4e7806f0d82 0x2b42460c0a71755) (w 0x2cc5c4c0a71896 0x32fc18583070fba 0xdc4e787fb0fb2 0xa743ab4ba380de)) (q (w 0x1d5e37b8b87052e 0x2eae05382f315a1 0xe945e3851f0a6d 0x3a841f183810752) (w 0x3d143758753175e 0xa5c14e829510be 0x1f4428186f7170e 0x192c0c48c3b11fa))))) (q (q (q (q (w 0x292c17b43818572 0xd443078125081e 0x1bc44e8870b0a3a 0x230c5c382951e8a) (w 0xae432588fd0fa2 0x103e634885f092a 0x23f41c087571329 0xe0642089430fa2)) (q (w 0x217c5d5840f0165 0x30ec5c38297053a 0x250c40f81891082 0xdc0378ba30702) (w 0x103e5aa88568703 0x205c0538d8505a9 0xb0c206840f1336 0x2e1c14e82951d66))) (q (q (w 0x1a3c26a83cf1d22 0x18fc4ca830710f6 0x103401b8c390c56 0x125c64681890d0e) (w 0x3a44615881a881f 0x18ac4ca830710f6 0x1a1c2068037081e 0xb0c74882e51d7e)) (q (w 0x18ac4ca830710f6 0xb3c343840d006e 0x2654183887b0586 0x1a1c20680370c56) (w 0x103e343840d1746 0x103c3abcba7103d 0x292e343840d00de 0x103c52582e50701)))) (q (q (q (w 0xde343840d006e 0x1f7a1c0cbad0839 0x361c57841b5836a 0x7fc5c3440f892e) (w 0x2174460881c9497 0x2e8e78d841c9183 0x4243ec8b890fbd 0x1a1c4e785270fba)) (q (w 0x292c08945278cca 0xb5406587771497 0x3a4418380b30586 0x2e260c482e5132a) (w 0x62418880cb1495 0x2e265c48bab83ee 0x2f1e16188c105a9 0x30e47488b890489))) (q (q (w 0x273c20785270312 0x125c31f80370d0e 0x1a1c4e78cae881f 0x13245b984fe8a4f) (w 0x202419c87a5089a 0x32c59e8bf501d6 0x186430d82c7058a 0x103c16782d70c2a)) (q (w 0x27c429380b30312 0x34bc119826a8a4f 0x2dce0a584ad00ee 0x1f643fd8da50fed) (w 0x1a1c4e7840f1713 0x32c0c48a4a97eb 0x2fd401b82c305aa 0x2e1c0fc8e2a9497))))))))) (q (q (q (q (q (q (q (q (w 0x2fd452580b3006e 0x195435c816c9497 0x1ffc0d1883d0ca6 0x103c42080db0efe) (w 0x292c29382e50ffe 0x292c29382e517f2 0x514582807682db 0x1f740e687f31d86)) (q (w 0x68e3fd865718ae 0x1fcc37683491e71 0xfdc62186cd0da6 0x107420c833d0046) (w 0x1fa43f1878b164a 0x2dba293c1ab17d6 0x194c32a828f1a5e 0x123427b8ea30652))) (q (q (w 0x1a3c34687dd0a4e 0x32c3258bff1506 0x5b418887d91896 0xdc20787fb03ee) (w 0x1f7a293c687139e 0x312c29382c50346 0xdc0fb83110fb2 0x1a1c4e7816d081e)) (q (w 0x106430686f88347 0xbfc14183028a4f 0x39dc47b8133146a 0x1a0c36285b50b4a) (w 0x3a8a37cc6571e86 0x1fdc3ee8d5316f2 0x1a3c27b8325060a 0x123437c87df0c96)))) (q (q (q (w 0xb341af87ef0a4e 0x1f643f180cb1e9a 0x103c3fd81a30fb6 0x32c434389cf02da) (w 0x2eaa0d1c687139e 0x5b40d18687139e 0x2afc122435f806e 0x1a3c26a8cf28a4f)) (q (w 0x297429384951926 0x149e0c483290226 0x55e12281570a05 0x183c2a5857f0e91) (w 0x149418782b91c56 0x1044649868d04ea 0x3340678157092a 0xca461d824d0a4e))) (q (q (w 0x30e446188fd064a 0x93419442458312 0x149a292c189132a 0xc942af8525184a) (w 0x30e406585278312 0x103c0d1835f0312 0x2f8442b454b806e 0x111c761860f1092)) (q (w 0x123424a84111d46 0x157c2928c3b02ae 0xc9429380cd019e 0x30e416a82b70c32) (w 0x68c1af82450312 0x1a1c01b840f02da 0x3a3448a40378a96 0x38c20abc0eb01ea))))) (q (q (q (q (w 0x32402d86170812 0x3260978e571b3a 0xb0c40a841510a9 0x24ac1e4816d806e) (w 0x1a1c01b840d00de 0x16444cd89228347 0x306c64c892713a2 0x22bc3de88e9183e)) (q (w 0x19c424d8493060e 0x1fc431f824595e2 0x68c0598307139e 0x1a1c206806f1256) (w 0x68c70f803710aa 0x68e343840d00de 0x29c05983070489 0x1fc440a863f10aa))) (q (q (w 0x20ac34389cf006e 0x91601b88150ef2 0xdc1228b471255 0xd7e163882a848b) (w 0x1a321d6c9d90759 0x24aa207ce2b171e 0x73449183c91e96 0x68e01b81a3048a)) (q (w 0x68c0fb82eb145d 0x68e34389cf006e 0x1bb2122c1451bf5 0x148c1804411830a) (w 0x68c41b830185ca 0x9d43944415806e 0x307c19183250122 0x1a340b68873060e)))) (q (q (q (w 0x1fc43de88e90c7e 0xdc34381a3139e 0x7c0c283ae82db 0x9e448a800917fa) (w 0x1a3c4d580ef035a 0x2cf47158c690d1a 0x2794439864b0572 0x10540b6892b0202)) (q (w 0x1fc445787bd10aa 0x68c343840d139e 0x5fc5334101806e 0x124c67d83250526) (w 0xc2c0b6caf10936 0x1fc445787bd11d2 0x40401b8687139e 0x5fc0c28c228347))) (q (q (w 0xb0c16a80cb1b2a 0x24ac45787bd11d2 0x273c3f881010346 0xc8a20ac0370d0e) (w 0x21cc18282b917e2 0x68c495806f082a 0xdc343840d0202 0x1be2b988da806f)) (q (w 0x63a080c56311a9 0x35a4670406580ca 0x2f3425a84a516ce 0x24c428d89828347) (w 0x57476344159c2e 0x2ca223cc1b064a 0x24e40f189f11c56 0x3b45684525907a)))))) (q (q (q (q (q (w 0x197c00840ed9462 0x129c25b85279c62 0x288c33085268a97 0x349a2bfc05b00aa) (w 0x1dcc45c8dd51c2a 0xc9464c817f0dba 0x18fc01b84f31836 0x28c46548ad08df3)) (q (w 0xc2c183885b0166 0xb9c3fb881b0df2 0x149449c88f50f92 0x1dce3bb8ad08a4b) (w 0x3192292c5251079 0x250a3bbcd651bca 0x152c0a745258a4a 0x257c0a848b9825e))) (q (q (w 0x2b424f2c22d1307 0x14c2517c0a71b0a 0x215a518c32f066a 0x7a2517c817145e) (w 0x1d2251ac2ef0366 0x1a345708a4b88f6 0xae431f816f05e2 0x216c5c880b3157f)) (q (w 0x28a457b85970b22 0x25cc40d88bb1262 0x2e4440d4af78a8a 0xc1c42d80b3160b) (w 0x149441e8af70616 0x2bde0ad870e8a4b 0x250a179c2f3103d 0x5fc63c45258a4a)))) (q (q (q (w 0x11841738d08968f 0x2eae0ae870e971f 0x1fcc3f381f50fdd 0x1afc55c8cd90fea) (w 0x2b825f8c525006e 0xb9c3c587e9088e 0x2fc601b84f317e2 0x2cc7a382c31751)) (q (w 0x2ea65f8830b060e 0x1f7a5f8c0a71821 0x35742cb8bf1157e 0x1f643f185451452) (w 0x2ca5facd7d0fba 0x1f745fa830717e2 0x1fcc1b18d7d0fb2 0xdc35f8a8b1a3e))) (q (q (w 0x2d542928ba90c42 0xd0c73a4ba9881a 0x23943dc86f897e3 0x11c73a4bf59232) (w 0x71c1024bf98686 0x33c3a586d303b6 0x106c2cb8591019a 0x1f1447888b71452)) (q (w 0x11c1a18dc517f2 0x1be23e2cbf507e6 0x235c45bc8cb0f56 0x22ac6e847c58f8a) (w 0x2162478c91911ca 0x23c2076c81901da 0x2342478c04717e2 0x3b447889199a52))))) (q (q (q (q (w 0x1f1418583070166 0x36cc48b47c59c32 0x347c3e2892f11aa 0x1f165d48525006e) (w 0x216245bcdb3116d 0x2fd445b899b0792 0x2ada45bc0371a3e 0x3b47a988f19b66)) (q (w 0x22dc18583070166 0x14943e280371a3e 0x18fc58347c59752 0x2cf405948b78c42) (w 0x347c1b188b6960f 0x1f1629287c5006e 0x20e46be8773160d 0x347c41a80f516aa))) (q (q (w 0xdc5c787db081a 0x1ca23e2c5250f8a 0x2e3c29248b7830a 0x23ac48f4b07806e) (w 0x23ae31584f311de 0x2d1a477c9810409 0x81c14a88ef1d62 0x4440bf81851302)) (q (w 0xd0c20d80cd019e 0x3d45aa89350ae6 0x210420688dd008e 0x1fec47e88c30fa2) (w 0x1f1447583f3160e 0x27ba292c0370a4a 0x12e47a147c585ce 0x14943e287f691df)))) (q (q (q (w 0x129440747c5806e 0x2de2583c5ad13df 0x16dc5268685096a 0x16942528e769753) (w 0x195c33f86811c1a 0x2fd62c7853897e3 0x2fe62928f310f89 0xb9c55c8ab510a5)) (q (w 0x12947394ab98d76 0x19fc3408e0d0b4a 0x1aec545861117fb 0x29343088a8a9847) (w 0x1aec6118a6b1572 0x388255cc1e3006e 0x2354545861114d6 0xdc35d86651572))) (q (q (w 0x7345fa867e9573 0x184477783430ae6 0x2ae446b892f1516 0xdc2308b4f0d76) (w 0x14945fc89790a4a 0x1f45cb47c58f8a 0x1a1432988d78caa 0x1aec40d84b9167e)) (q (w 0x1a12497c047006e 0x203a545c4b50b82 0x19fa55cc6530caa 0x2a2c55c8681160e) (w 0x24bc2924b0796ba 0x24be46c87c51262 0x169400880e905a9 0x1a0433f8e0d094a))))))) (q (q (q (q (q (q (w 0x2fd632b82c311de 0x2ae25fcc04700f9 0x20045268c239516 0x235a61dc6bb17f2) (w 0x12e459f86851be2 0x235e02386bb1876 0x195412c8cd71ce5 0x1aec46b8bfd0ca6)) (q (w 0x390a46bc0370a4a 0x19545458c3b8022 0x1994710884d0ca6 0x19542da8c3a9887) (w 0x12e459f86851be2 0x24bc46b86bb1016 0x1f163e280370a4a 0x2cfc342865517c9))) (q (q (w 0x25e435d881b0972 0x1f1601b85250f8a 0xb0c1818b030271 0x2fca46bc5c50b12) (w 0x2a2c2d68681094a 0x20f2497c6571d36 0x2a747814b038f8a 0x20b470c86bb08c2)) (q (w 0x20e45818b4f1076 0xdc29287db08c2 0x129446b4a9d8f8a 0x24bc33f86811c1a) (w 0xe3a497c65711de 0x1ffc1928c578972 0x1034081866518f3 0x1aec3e2892f153a)))) (q (q (q (w 0x320254ec0370a4a 0x12e459f8a8b1b4e 0x2a7418287ff1046 0x149435d892f0166) (w 0x2cfa497c7c5006e 0x1ffc35d84b91906 0x1f1401b8525125e 0x1f144bc8b028f8b)) (q (w 0x38f440d45258a4a 0x24be15c89aa8f8b 0x206c2918ca915ad 0x5fc2084a8b8a4a) (w 0xb944a689868823 0x2a2c29280370d7e 0xc9462088b68a4b 0x3a6a45bc63f0646))) (q (q (w 0xb940274a8b8b6e 0x2b5e35d89cc953b 0x25024e6c6bf1399 0x1f2447a88bb022e) (w 0x32da581c525107a 0x32646ae85970926 0x310631f867115e2 0x21e262ac49b18a9)) (q (w 0x31041838c819722 0x105442d881b1b12 0x1f2447a88bb1262 0x250c2a2863f107a) (w 0x1dcc41244159606 0x124c1e48c669607 0x18fc3388af10762 0xc1c640885a9883))))) (q (q (q (q (w 0x15e43464c818616 0x206c64086711882 0x18fc41e88f51176 0x105620a89430a52) (w 0x310618583070a41 0x21da013c0270115 0x111c347408b81da 0x320e640881a888f)) (q (w 0x126c2498f4f0d19 0x32045788c1b1452 0x18fc41e88bb1036 0x1c1220ac943082a) (w 0x191c32487058c0a 0xc1c47988029933 0x30346058c86995f 0x9d453389669963))) (q (q (w 0x1a34191832509b2 0x124c24d863f15c2 0x9d45a2496795e2 0xdc27989670646) (w 0x32044b3c63f0d1a 0x1f2420a81f71036 0x3a9a20ac8bb11ea 0x32063fd8b4585c6)) (q (w 0x41465bcc6305b9 0x336620a894299af 0x28ea679c9fb1e79 0xa040de4cf59e9a) (w 0xa064648366837b 0x37621b3c2c50429 0x16dc6e748c98b5e 0x35be30f8d6e9a53)))) (q (q (q (w 0x112a6c2c6251cc5 0x187c668444b8c4a 0x19ee33d897e99a3 0x2c4a6cac6271cf5) (w 0x7dc5804b138962 0x367e3288e5e9603 0x2bca5eac02d17a9 0x388c7574af38c4e)) (q (w 0x2e9e1728ba69b4b 0x120d1c6bd0345 0xcd45f0400583ee 0x2d4e1e58b5297c3) (w 0x2fc25d4c6bd1751 0x1af45fe4bf18d7a 0x310e35e8c4297fb 0x324a0abc2cb02ad))) (q (q (w 0x2db475e4c938c7e 0xf7e1e883de9b4f 0x374264cc63f1931 0xc2c5534dcf8ae6) (w 0x299e1858a66954f 0x70233dc6510cf5 0xa4c5334dd18ade 0xc8c0488baa94cf)) (q (w 0x8c409c4bab864a 0x11f61fa847c9bb3 0xb726f2c1f710d9 0x5860b0815f14a2) (w 0xae43258a351c55 0x301c30382dc946b 0x163c4fa4e1582b6 0xdde1bb881c93eb)))))) (q (q (q (q (q (w 0x33ca70bc5250ff2 0x38543874cf385c6 0x387e00982209c33 0x31e30e80c70815) (w 0x2aa20ecc95f03b1 0x40c6f2440b92f6 0x31c663889aa9bcb 0x37dc710c1850e31)) (q (w 0x38c6086810f1ab6 0x30f6432864b1879 0x2502721c5970a61 0x395e01b81a38346) (w 0xae016802b0aa5 0x337a016c5690201 0xec438641018d7e 0x337e06f87e48e1b))) (q (q (w 0x397e343845d0001 0x1fb43ec80e705ad 0x2e3c4864e639c2e 0x20ca5c7c687139e) (w 0x2e3c7314e69959e 0x1f2c6814b8f9c2e 0x39d67318b8f08be 0x40607289c90201)) (q (w 0xb4c4e4c61b199d 0x2e3c0808e749cf7 0x398c34380011cc6 0x1e54681400183ee) (w 0x4046dd86388203 0x2862080c0e508be 0x4080445f9392 0x3332000ce63171e)))) (q (q (q (w 0x1a1c4e7845d0f9e 0x385c000890f01ca 0x39c3ec40019cc6 0x2a943ef410185ce) (w 0x1afc4e387f515a2 0xb943ed81010fee 0x1f7a080c45b05ce 0x34fa4e4c30715a2)) (q (w 0x18fc45287ef1a02 0x12f42558526914b 0x272445240c98192 0x4043f887d901ce) (w 0x34bc341410185ce 0x27262da8b78914b 0x2e3e215861b0429 0x1fb417381011711))) (q (q (w 0x2b14215410185ce 0xd9c06c87b69713 0xb8c72f881d0966 0x4043fc89cf121e) (w 0x63438e170002 0x10c42008db91c95 0x3743f240d98856 0x1ede35f89c68203)) (q (w 0x340e3098611143d 0x20c26ddc03f1df9 0x20c635d84b11a06 0x1984681ce4b0851) (w 0x228270bc6170cbe 0x149448648a18b6e 0x2b4405386da9cbf 0x21bc73ac8111cc7))))) (q (q (q (q (w 0x31d41704e8d92de 0x242c63ac0f518e2 0xa0422a89051b66 0x373c4854e9b9066) (w 0x24244198e9b138e 0x149447088a7119e 0x3a6e0008e5f0d7e 0x3a8669881d71539)) (q (w 0x350468f890b120a 0x149435f8103119e 0x3a6e0008e9b1cbe 0x1b6a50ac30b1429) (w 0x3a9e16b82cf058a 0x26541838e6310dd 0x18fc50a88511022 0x149448489071222))) (q (q (w 0x10da50ac0011d36 0x239274dc46f07f2 0x2f4a757c3d119d6 0x373c5e9c5670662) (w 0x42b3851b1d5e 0x11443118dd28acf 0x374c2b389189ba7 0x2854081854506ca)) (q (w 0x116c3db45678002 0x24664ca89148f6f 0xc94752817d02a9 0x3abe07384b30862) (w 0x3a940aa4eb39032 0x206a75fc4311d7b 0x116c75987b71d5e 0x3b0e4ca89249d67)))) (q (q (q (w 0x3acc7618c751231 0x271440d491986c6 0x11441ff82811d67 0x3b560738cce9d87) (w 0x374c7618995102a 0x40c48c845107fe 0x159e2b38001142a 0x342248cc0df0029)) (q (w 0xcf47424ee385ca 0x39c25984310a32 0x20f43ff835b0d7e 0x28b2742c45b106a) (w 0x3424759881b0c36 0x5f422d8e8505ca 0x2362742c565064a 0x116c742882d1dc6))) (q (q (w 0x3b8e4ca88369d0b 0x3b8c00089950601 0x3a1674280010603 0x20ee41d87b71079) (w 0xb946848ad51271 0x3a14180883b08b6 0xc062b38a150002 0x20f441dc2e515a9)) (q (w 0x374c1b284510502 0xb947714e858206 0x374c1b28e8515aa 0x40c2b3830108a2) (w 0xcda180ca150002 0x1e222b3c42901ba 0x8544094ad59372 0x8544054e858586)))))))) (q (q (q (q (q (q (w 0x344c40d4eef8586 0x3bbc6d980ed0f6e 0x344e185845b1d0a 0x378477eca331029) (w 0x18fc6898e851dff 0x40c7618dd29a27 0x11c31f8d229d87 0xffc71d880b17ba)) (q (w 0x3b0c10a84510c46 0x28540008d130586 0x344e180830710f6 0xb0c16782e50ee5) (w 0xc1c43d8d130616 0x3abc40b43018602 0x28cc4914d1388b6 0x344e48b863f1a26))) (q (q (w 0xc1c1858a2f10f5 0x34944d54d139a26 0x344e6898a149a47 0xffc2288ed5102d) (w 0xc061808a151a26 0x10c2689c9b91011 0x12cc75f4d259d4a 0x4440be881f01ce)) (q (w 0x247c07a804708b6 0x351c5194eaf91ba 0x2854757892b1a8f 0x3abe1808001123e) (w 0x210417285231a25 0x344e1808a151d5e 0x11441ff89c5103d 0x11c5cd84fe9d5f)))) (q (q (q (w 0x16e41364b9b8312 0x123467b8ea506ae 0xa3c14b885f1736 0x3abc4958943170e) (w 0x11441ff88dd0fa6 0x450a8d130602 0x2e6c41d88409737 0x344c2288dd306ca)) (q (w 0x285400081030602 0x159e2b3842a8603 0x214241dcb550601 0x275a50ac30b1336) (w 0x34c448d83ff0c46 0x116c46c893903c6 0x385c30e49d7907a 0x2b442a0841f084e))) (q (q (w 0x109e22d86210586 0x36cc42949d793ae 0x21665a88859109a 0x184c4cd89c50ffe) (w 0x275c3db8d1f1936 0x347c75949d788b6 0x116c6d98e8507fe 0x3bbc21380ed0ee6)) (q (w 0xc0400089d70616 0x266c42c44279076 0x2a9449c48599a3e 0x103a42cc30710b2) (w 0x216631f88590c42 0x20f415c8d1f1c71 0x4213887b10b2 0x3d469144278602))))) (q (q (q (q (w 0xb944a6863890b3 0x188c4de49d788b6 0x20ec4eb84269737 0x275e3308e4a884f) (w 0x234c48a8db31249 0x3bfc2288e849937 0x265464d4d138c7e 0x109416a4d23860e)) (q (w 0x15746088541037e 0xc1c7718d230c42 0x11441b18d1310f6 0x109c41d83010002) (w 0x18fc5198e84837f 0x1b0a212ce1d1936 0x18844e385571d32 0x1a1c1b184251823))) (q (q (w 0x197c3308e58884b 0xffc31182c30c3a 0x30446914425884a 0xc1c34383631dc6) (w 0x20dc54188549823 0x1b0c4cd89951937 0x30445848365138e 0x6fc212887b060e)) (q (w 0xc0400081030d0e 0x14ea0dfc4271076 0x24bc48a44258b62 0x21ec5bf89b3132a) (w 0x20ec21381bf1956 0x1edc2f441bf8002 0x36cc49e84278c42 0x210446e8363123e)))) (q (q (q (w 0x17a468f89428bd3 0x244418080010d0e 0x3a822f4c1bf0a4a 0x109c49e88dd0206) (w 0x43438363123e 0xc042f485251222 0x24442f489b3037e 0x2372213c1bf0a4a)) (q (w 0x1b0e48f85e99b66 0x24ac48f8cfd11b9 0x109e00081bf084e 0x197c33088c91ccd) (w 0xffc4a182c30c3a 0x20ee31185251222 0x244422883ff16c5 0x109c41d887b0a4a))) (q (q (w 0x6fc3e983011082 0x2a740eb82e08603 0x109e081891f01ea 0x109c29289b31221) (w 0x6fe00081bf0602 0xc06375875307c9 0x10ba213c2151039 0x35f45e3483b9d4a)) (q (w 0x23260df89471266 0x2afa4d9c3070649 0x1be451485970b22 0x1c9c21346f9860e) (w 0x24cc37c8427921e 0x445f87cd11f2 0x251c464887b107e 0x307c45b46f9837e)))))) (q (q (q (q (q (w 0x23e43e680011afa 0x7dc0df8947060e 0x24cc464887b0df2 0x16543a846f9837e) (w 0xc2c29047278b3a 0x22de1d8873c8a43 0x23265148af11a7a 0x216463a835b1275)) (q (w 0x446d891d06c6 0x105254ec1bf1277 0x271220ac9471336 0x2f1e40e8abf889e) (w 0x2bc41d8846f1cd5 0x22fc0b64c119452 0x462088f90f9a 0x2f1c494416d928e))) (q (q (w 0x122a3e6c001132a 0x1f3245fc44d135e 0x5b44878bc79b56 0x251c6208a9d0866) (w 0x10cc5e3416d837e 0x5b442e8415121e 0x251c37c8c41153a 0xd94584416d837e)) (q (w 0x195c59f8810837f 0x11945a7890c882b 0x233c6d9890b082a 0x40c2928833120a) (w 0x1be66eb8cdc882b 0x2a7637c8d471069 0x28b40aa86311a49 0x5f45ee84bf01ce)))) (q (q (q (w 0x245402380f50222 0x33541618a9d106e 0x2c4a584c657082a 0x12a446b85ad153a) (w 0x388c706867f0d02 0x236432b84151612 0x393c6ed876891af 0x12a40088bf30026)) (q (w 0x19fc3408bdd0b4a 0x235c35c8da51c1a 0x1054206865719aa 0x1a142da821e882b) (w 0x12e446bc6530caa 0x397c2928811167e 0x14944674a9d8d76 0x24145ed89069613))) (q (q (w 0x271254eca9d0a4a 0x2cfe22d8b3f0c2e 0x2f1e4098db31031 0x2cfc3ff881b0f6e) (w 0x1f442947b7953a 0x18c42154cd5922e 0xb5430c861b0d02 0x39c25f840d1d4e)) (q (w 0x20da67eca9d1036 0x3b22689c83517b6 0x2f246df84bb0952 0x192c77e86b919aa) (w 0x28cc7274cd5808e 0x1a1432a85b51c9a 0x1ae425f89c31be2 0x33f4689864b19aa))))) (q (q (w 0x202a3dbca9d0f6e 0x2f6c46949c3967e 0x2a743db88d11386 0x5b4000841510f6) (w 0x246c6d98938882b 0x6a41b186870dce 0x20f2373c1a911b2 0x249a373c6e70352)) (q (w 0x340a3dbc91b17b6 0x24e630b86530caa 0x5b400086e70829 0x105466d816c882b) (w 0xb544d88e8e8dcf 0xffc71d82c30cae 0x4e1c4510c46 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69827041959960),(2,66498742336049359281397801),(4,163421384845592134983488684036),(8,128657491853459),(9,128657491853475),(10,16107454610),(19,29017097570010325697363977),(21,57181517660167),(22,125352446599271),(27,123153825833025),(36,9740205143287027277828),(37,240188176051341563911030865924),(38,62870636635070971071570060),(39,101166412513432),(40,11275468937),(41,193141617416327572405648146436),(50,10625756957861667389464),(55,1116958685332807721),(59,1139539363417579677),(62,3726571101399275610120),(63,77380661308242536896708760),(64,563017030006693948),(65,95668115996806),(69,126450682773548),(81,1108016365720379555),(82,77380661420846271945711688),(83,102815948365981),(85,1153054011731837073),(89,16711630906),(93,1346637318593495086),(94,74356907868128918665101461),(97,14362566807),(99,9224480040025081659547),(100,4543787170198559634044503232512147),(108,8892362088803448037524),(118,126456387387436),(120,89070979162191),(125,10256777031044749778962),(126,64987511238522682488291475),(127,86871620378770),(128,7859042644861767557144),(132,563003285440045115),(133,4501298320950218342431),(138,609136321583652858813794033732),(139,2576165632285987050293338726137862),(143,7969822186296669536391),(156,75565907348601459046580370),(157,486447590608248900),(171,554653660674861599778922504215),(172,53332488216599),(176,8523079707),(182,138546988908609),(183,3959808041),(187,609131789255712101704511185042),(198,8191327264452173946921),(200,9445881518900375281886),(201,783714856385847430),(209,139104865755256),(212,139104932995301),(218,6789181028182513893400),(220,6979969092),(221,2576106199980356816372123696152580),(222,11476992167),(223,76775977060028733978222744),(224,3984965149813551734820),(234,33551602663466231138893873),(236,557139515018746075017269878918),(244,10847144907794660253730),(248,95668787273890),(249,126455515512999),(250,463926292795433001),(262,6826097041476037140617),(266,14295646365),(268,382851052866838547),(271,1053962173800874068),(272,9224480020230516654214),(274,77077323039670756375478297),(279,1062978716488294573),(286,4612140935321771122748),(287,72844643613306031269232780),(290,8670965112976415367317),(298,837725061732933690),(299,584339738766673457918419124240),(300,1139541013557887076),(303,17614238560734473457059873700251541510),(305,77380144857959663412682893),(308,995408229403304106),(318,126455716839591),(320,136905372737735),(324,9445881521099733590183),(337,499956736397221924),(340,1085464828318040198),(352,481942341511651369),(377,138549337956476),(381,104466155389082),(384,237708971168674583382570696710),(392,136350717378708),(396,17047216314),(397,235228555994759613458237407236),(400,292766964148150304),(406,10872832067),(409,262469585527588075253608267780),(411,108312768168070),(412,13355991186),(413,116009349562502),(418,8523227183),(421,3615787041520936583203),(423,11953868503918762827780),(424,549493036313698323),(426,14228750533),(427,15302492357),(430,179226167279687),(431,123157316124768),(432,179227241136199),(433,1753287),(434,1884359),(435,14295523485),(438,98531918798011668768522248),(441,1139543211641249940),(443,16644251768),(448,101161244467268),(452,35737148137504),(454,14942340130748496445506),(455,66498742336053757327933473),(456,112710814679174),(459,12349014074),(460,117110539223197),(461,120407396073606),(462,129203489095814),(464,128657491853447),(470,15033598048),(471,2515256504055474295104290190131206),(473,98531291685284252786163750),(475,9445818464106203160752),(484,68723839180841),(489,139104060407995),(490,4382265227517923221590739509708530682389725190),(491,12550627475),(492,68723839295536),(495,18445188629502782599727253331441336326),(497,1513254010118275088),(498,1513262256791060496),(503,123159329734800),(510,14647120165776485146642),(517,97862709600341),(519,1108012510449975355),(520,118477608307068424572575750),(522,9187442411395114532929),(530,132506520756420),(531,16643981396),(543,9076838535090463727782),(546,999917878962077846),(547,2576168106050445432221939062210566),(549,1153061708111863998),(559,8412688192240398573716),(561,8412129675511417274388),(574,4501428942933745901594),(580,1139539363417989184),(615,16107593874),(621,12913153249393756520478),(622,12913288357932669026334),(623,12913288357382577635358),(630,1008928926708973726),(631,1144037465621479582),(632,1360487031358234737061271220115465368170971140),(656,9150148076488419156026),(657,16711491747),(658,136897721180225),(659,8043699253277296402579),(671,125908377247917),(677,8302030231502895423635),(680,4686026994657910317094),(687,1040463),(691,66498890031626627358892166),(701,563003285440004155),(703,3793251354828830221730260119036038),(719,554629177676250378731163729936),(720,436884901942632473),(737,1135039063399366828),(741,1053962173263544378),(746,1648386740300103782),(747,1648378493627318318),(748,1648386740300103726),(755,1080995317913796782),(756,9297717516134095593497),(757,1144045712696983726),(760,140754603155625),(761,463922444504809545),(762,292756517445337105),(821,125352446599209),(828,123616244075262640916799494),(829,139105067008126),(851,1153061708313116862),(852,8191210140627843104791),(865,9298122851646504771609),(868,10219793473103403728900),(869,14352044320389790793794),(870,14499438098204019703812),(871,11946664089),(872,1058443780578132131),(873,14647012050793696116740),(874,14794586003383372529668),(875,14794766178158820032578),(876,14610172612439680614406),(877,89070979162196),(878,15089787958356128956422),(879,193140408490553001469529890820),(881,3252489),(882,1139548160047816861),(883,9187491950991015608385),(884,137455464046739),(885,14351918195407746891782),(886,14462598659850004201478),(887,1416263395516071695166875080784786096824303620),(888,14794640053176776130566),(889,15052948535398095282194),(890,3763523139640452431888),(891,572010485164548127),(892,6899519172867764068377),(893,3252501),(896,3252503),(898,2515323356142547736137610650206228),(899,3219739),(900,1966228),(902,166075907675347485572060563625890577367058),(903,237708063293524588112805756934),(905,549500184615862322),(907,3252517),(908,193140409339130255956431208457),(909,3350821),(910,3252519),(911,3350823),(912,3219755),(913,2150158261098418866108090116431890),(915,123315045777652445849600045),(916,193133457167108237248782532614),(917,2498849),(918,3350833),(920,3219773),(923,11695532999000167858180),(924,3350845),(925,10872832007),(926,262472305979671137239970709570),(927,3252549),(929,3252551),(930,11342651540),(931,1148557009375518910),(932,33551602663466231138893870),(933,14610298737421724516418),(934,53328394526728),(935,3187039),(936,15053020595190753755202),(939,16912941180),(941,3219805),(942,14499618272979467206722),(943,10872832079),(945,12550643865),(948,10872832072),(952,94568872820780),(953,102815611846696),(954,1085464828586475654),(955,623992509487406483174860234876),(956,1286291),(959,92369849565224),(962,139648849559678),(963,125355198398564),(964,10872914066),(968,126454710026342),(974,193138595286318041860627546116),(978,117658617004118),(980,116559105376340),(983,27490341003283),(985,10872832064),(987,1080987070233567291),(994,16107634841),(998,614083247107611703817164824636),(1010,89070643593240),(1013,8523726907),(1028,138549337931900),(1031,128657491853468),(1045,123156175143008),(1048,76473745596118427252727992),(1053,8412706206641659478157),(1061,140754468700224),(1063,76171514105143635567362132),(1068,5839044633),(1075,1053966022695403578),(1078,136351992578200),(1085,12483231802),(1089,8043699253277296517184),(1092,139103926198485),(1103,56523665410635824920395910),(1104,9445872508951267221661),(1105,8117526748223207784582),(1106,9335178522164785946787),(1108,136351388598424),(1110,995415926722871430),(1112,990909029164671124),(1114,563009333559468092),(1115,269902968640626434002379194434),(1116,68008977214817165452148883),(1118,135802438246554),(1119,5071211534515746555492944578134168),(1120,1116995521925283884),(1122,1067470223769706644),(1124,2576175533691123951939647688900653),(1126,128657693253756),(1131,77380587638373576601141332),(1137,53332622811168),(1139,1117014211945234516),(1141,9298280541963080925270),(1143,1153060607928787101),(1144,72846229704485760078782489),(1145,11342684313),(1147,9335052420825262547101),(1149,8302034752697527656605),(1151,98417834737708),(1153,1085496718316232877),(1164,131955690848405),(1175,5838954521),(1180,9335183030712350212309),(1181,1117010363855863873),(1183,16712130686),(1190,2023608),(1191,6308945942),(1192,6510272543),(1193,139105066270805),(1194,47834259308569),(1195,11946762393),(1196,811046),(1197,60480119693353),(1198,7822261755501461258324),(1199,1013405584475791494),(1200,71333670855769177309012108),(1201,9076798002144061595846),(1202,5838880799),(1203,2576175530366135145069707908153350),(1204,12949911596012417368068),(1205,129757741818061),(1206,563017030878896187),(1207,68726725025851),(1208,68726724984891),(1209,125902605230140),(1210,2150158270771006118228631549427716),(1211,9150418323259165704328),(1212,16980517093),(1213,1458197),(1214,12819316881),(1215,140754468954238),(1216,193138594917351635189179219972),(1217,68010194704427980441092230),(1218,486445391383207977),(1219,140754200477865),(1220,68724309073965),(1221,828759099802067089),(1222,117110337847449),(1223,77380144799411771899379857),(1224,9445818464105129156753),(1225,1153058410315030681),(1226,53330676514841),(1227,619037123143232545580895387822),(1228,140754603155640),(1229,16175112365),(1230,1126035161471426738),(1231,108307600261140),(1232,37783433161278111927910445),(1233,14295572633),(1234,1062946280693801105),(1235,11342651464),(1236,130306959974460),(1237,5838880793),(1238,1139548160517644445),(1239,10403119255),(1240,1139545959749345443),(1241,68723839295520),(1242,563003286044188704),(1243,14161477780),(1244,14295695507),(1245,137451705688218),(1246,9076770979996407218326),(1247,136905708183705),(1248,140754603188460),(1249,1139547609352544443),(1250,1013428677710069917),(1251,140754200355032),(1252,9335183037310560305176),(1253,1135036313747824796),(1254,1121528813736173737),(1255,17047486617),(1256,2150158270771006118235229424582662),(1257,1507491),(1258,1004422574141300882),(1259,9261319493223376789691),(1260,1335444),(1261,11342651456),(1262,12349317184),(1263,101715094208552),(1264,9482581286284998475860),(1265,101715093749800),(1266,4564086910962576823344362855432326),(1267,92369178493049),(1268,102265454215226),(1269,7859114700806403817619),(1270,954858789118541908),(1271,9335106467319728668828),(1272,1532088),(1273,12550742169),(1274,139102986076269),(1275,1153060609606852781),(1276,97318120980524),(1277,12349284499),(1278,3320801259330159706135),(1279,9408839395470833500310),(1280,9408852906269715611798),(1281,47834460618772),(1282,139650325790778),(1283,990912329042010260),(1284,1153060609606951085),(1285,105015240040582),(1286,68726724976685),(1287,544992186539212836),(1288,8191327264458147020934),(1289,68725651243067),(1290,72846230195399012867645501),(1291,572025878931275821),(1292,117109935120537),(1293,132506923606212),(1294,1153061709319864540),(1295,633901773896604304574244364498),(1296,16980418733),(1297,75564763609927145485369478),(1298,1062952328209211555),(1299,140204713124056),(1300,69827377856572),(1301,887266306096152584),(1302,117110337847453),(1303,125356875743276),(1304,59380608049219),(1305,69827176439895),(1306,88860733674070117867438120),(1307,1139529467410686109),(1308,9297996777242667491372),(1309,12550865044),(1310,9445881521098324631742),(1311,1148522920890466438),(1312,9298167914030587977789),(1313,9297996750854388424749),(1314,1148557009979646172),(1315,67074236309530),(1316,8191345281055680061594),(1317,274854729019137883487955435547),(1318,1139548160853287085),(1319,1157564206682996820),(1320,8523595827),(1321,571990141984718890),(1322,468414498119122961),(1323,51682885672982),(1324,139653010940059),(1325,499958389490360388),(1326,4362215433),(1327,544994935452770340),(1328,1139547611433148585),(1329,10805059644),(1330,1139531116543770772),(1331,20771013044145257318815120054573842438),(1332,463910896545333256),(1333,463926291318808617),(1334,4612172464368527048740),(1335,409607),(1336,6912622633),(1337,554002134774620196),(1338,37782916828106975730958372),(1339,1143983577336324105),(1340,3984965149814021595204),(1341,128655344099495),(1342,3837377677628564643910),(1343,1062962223813861533),(1344,3837377677628094578708),(1345,35738087694377),(1346,141304223744096),(1347,4612122919273994133529),(1348,16980418765),(1349,1153060609002528941),(1350,328785314934104084),(1351,8449171795641484419092),(1352,454914145604149268),(1353,454911396825079828),(1354,3837377677627759034388),(1355,436884899660742676),(1356,752158315597078564),(1357,3579096243393221804052),(1359,1157562001888608352),(1360,3726571092053158297625),(1361,1157564759191527550),(1362,6912696361),(1363,20771155050723648655206415467477835782),(1364,50583374045204),(1365,6308945945),(1366,1139523417479159965),(1367,139652272136318),(1368,139105066459262),(1369,125908645748885),(1370,463926292795432998),(1371,132506519666732),(1372,139105066909852),(1373,9076766473646993752159),(1374,193138595101796555179694358532),(1375,1013428127954256029),(1376,563003285440184340),(1377,972894630655230105),(1378,1728660),(1379,118761551593620),(1380,68725651284027),(1381,9335137998013805756587),(1382,3837377684775725506565),(1383,116559575195732),(1384,1532052),(1385,139647909871674),(1386,117110337716380),(1387,1139547610292166825),(1388,9445872512250876231885),(1389,1148544912666878115),(1390,140203907670214),(1391,3355844655),(1392,8523849822),(1393,53332421566534),(1394,1040434329870999715),(1395,136903493476536),(1396,131403183644834),(1397,16711852185),(1398,837765198806908986),(1399,74961665957369359715688600),(1400,69827377725500),(1401,1148550411634532518),(1402,140203907670182),(1403,237708063293524584814203764742),(1404,47834460635158),(1405,67626139820100),(1406,563000536661000252),(1407,9445877019149641695276),(1408,136354877743145),(1409,92362869407784),(1410,16107659437),(1411,77380587521249745423573053),(1412,1121512863971213377),(1413,17047117950),(1414,50583374045252),(1415,47152018080079915230937104),(1416,463042169349179571497212215443),(1417,1139539363417989216),(1418,995415926924337330),(1419,130300517498972),(1420,132506520682669),(1421,756671264898981928),(1422,8191322758108935512214),(1423,29319919527919614859747397),(1424,122602056810576),(1425,31435797966661147397750805),(1426,53332488495121),(1427,69827377856604),(1428,1058450378587521197),(1429,1067482317055287474),(1430,1126004372998037667),(1431,16711360660),(1432,563017030879158357),(1433,1085496714625130659),(1434,3726625148994528288776),(1435,51682885672985),(1436,77380661308244735987212448),(1437,563000536660934676),(1438,483350),(1440,77077323026176458423263392),(1441,12949965645805820968966),(1442,138549807751292),(1443,119686534126683053747281926),(1444,1130524467246309524),(1445,3726571092053426774024),(1446,1139547611433148632),(1447,1139547611097522392),(1448,35738154803241),(1449,37480722275692617059024940),(1450,1876180),(1451,16107454621),(1452,3542202751397847588882),(1453,837755296960454701),(1454,837764099160416317),(1455,2576128492272047016320048250077190),(1456,414377899861377029),(1457,7969961829220125499451),(1458,193138594917351632440735694852),(1459,1117021365079736440),(1460,1783474932475453458),(1461,9445872500150610411605),(1462,6510207008),(1463,71335257415371104779002013),(1464,382828510462550021),(1465,9335047891933377831061),(1466,1053962173263855674),(1467,140754200305879),(1468,1139548708125474840),(1469,136905171460262),(1470,1507475),(1471,9187316311155169304637),(1472,23576488718437918248665092),(1473,137455463973027),(1474,1270067323734286354),(1475,53330676416537),(1476,120960776315028),(1477,6862963498123107049496),(1478,1107994371125469286),(1479,990910679572783252),(1480,131953946108061),(1481,140754468700286),(1482,1139547611433148600),(1483,1139541013557887020),(1484,1139541011611189272),(1485,9187451444438664528022),(1486,1384601),(1487,1237051),(1488,12349317267),(1489,17614137148688570892724093505832787992),(1490,16912646268),(1491,1135044006637707388),(1492,9335137992513898610712),(1493,237713202408993702686436294662),(1494,1507349),(1495,50583239335955),(1496,128657491853376),(1497,1139541012483776576),(1498,1153060607592235052),(1499,2056340),(1500,999917878962077719),(1501,9445872513900143747292),(1502,131957100593356),(1503,46730989215763),(1504,140202431144114),(1505,436871705521192977),(1506,2576128492272046993798200480104454),(1507,8486466129993457279001),(1508,1153060609002799277),(1509,140754468700379),(1510,9445872512800632045688),(1511,20604981281222446126542683130382327814),(1512,56631627399209),(1513,56631627374633),(1514,3763460089245669244944),(1515,123314344747336099095494722),(1516,463926292661215268),(1517,69825498636347),(1518,1008892082800304153),(1519,262470492148165809933201719312),(1520,250093812170447533423001124868),(1521,9445818463006959968432),(1522,139104127590618),(1523,139104127500461),(1524,139103993372892),(1525,53332421550100),(1526,436884902009765913),(1527,101553347939359301575114768),(1528,9335137992514838134808),(1529,1053962173263708200),(1530,77380587593328783697338520),(1531,1212563),(1532,3726571101399275610137),(1533,970583378695953346030236467206),(1534,9335178533710329552996),(1535,69825498406943),(1536,77077655090088882574966870),(1537,140754200232062),(1538,8523825231),(1539,69827175915551),(1540,69822948040727),(1541,52232909922324),(1542,427877700808679444),(1543,35736879570961),(1544,314474553005986150742831366193),(1545,7449493551),(1546,14462679751585358856222),(1547,1139548160047939757),(1548,141304223744064),(1549,35738154819625),(1550,141304223498319),(1551,35738154688537),(1552,797228950245154852),(1553,9445872514448825360540),(1554,5704802324),(1555,105784551419031454325391380),(1556,8449279890830245142589),(1557,131953945976876),(1558,5192928283521803164900276073914438),(1559,141304359002208),(1560,35735805788177),(1561,4612172464368527114300),(1562,436899747496984607),(1563,17046863998),(1564,2147688455),(1565,128657491853384),(1566,12483289155),(1567,3837251552646923583513),(1568,1116961435118215229),(1569,1139543211975966764),(1570,4501505512371600637978),(1571,14295720089),(1572,31434469602905265302347797),(1573,89070979162136),(1574,139104126992484),(1575,468400752277372933),(1576,67074169061402),(1577,837758601670074426),(1578,563017030409297997),(1579,5132006766821482423444184656478241),(1580,486445941138989091),(1581,77380144799411771899748512),(1582,10872856643),(1583,139104127500352),(1584,139105066909760),(1585,1769950940862922756),(1586,1135035763589218428),(1587,269902968788186869195566759980),(1588,3959676953),(1589,1085498367919128657),(1590,38387305919409498479984711),(1591,50583642480708),(1592,69826371051545),(1593,123314971882583162079371284),(1594,1040440374097272857),(1595,2150175607069896720337866078683142),(1596,42041399433801584012832227310610907176),(1597,23576488677905521602330628),(1598,8052374124126931631161220175904774),(1599,66498742336053757865033852),(1600,138549807513624),(1601,131949784473661),(1602,564532698138107373520033136656),(1603,17614096571487847502423012084151386128),(1604,136350717378624),(1605,69827176439899),(1606,6174711875),(1607,6510313551),(1608,123156175167584),(1609,38387933023129165653057580),(1610,9298001281398225387644),(1611,292766964349345809),(1612,38387933104198907553398804),(1613,8264916056523206565947),(1614,72539460291987127899766800),(1615,628911625031406149845175746576),(1616,128654404575399),(1617,132502761799744),(1618,1126004372997906579),(1619,1466426),(1620,131952268255381),(1621,16711639209),(1622,468430989316923400),(1623,6862949987878007480381),(1624,17614197983535865760860709009420877840),(1625,4095659126705032437833),(1626,3837377677625946873861),(1627,1769950938916765700),(1628,3578961117263801163801),(1629,67076786634771),(1630,67076786659347),(1631,572025878663045180),(1632,74357571995958167096451285),(1633,837770694149808189),(1634,53330676514847),(1635,9445872493555486244908),(1636,9445872508951536042110),(1637,65289927304971268092043314),(1638,972894629849628806),(1639,1026939476592181396),(1640,1148557009912266936),(1641,1026939476726423700),(1643,118779396895987579083603972),(1644,1135039056016220225),(1646,3578997148809330630676),(1647,959355791273533464),(1648,140754468831467),(1649,980486294547367123758996799548),(1650,140754468692181),(1651,486445391383535689),(1652,1876053),(1653,4058752127208774099017),(1654,51682885673030),(1655,463922444504834121),(1656,1769982827371642924),(1657,11342676121),(1658,102816686514200),(1659,990910679707459780),(1660,4464566979983315640356),(1661,68723839205421),(1663,4612172464368527310916),(1664,121504424476732),(1666,1067479020399337635),(1667,2150185509078721673959301611405318),(1668,1121528813467664568),(1669,436884902009708561),(1670,68725987041340),(1671,140204444623032),(1672,140204444623017),(1674,5608373184099347021848),(1675,1148554810687758552),(1676,140204444491991),(1677,463918596079820825),(1678,1393944954803470532306562123364968728857985028),(1679,136905372737751),(1680,8523849838),(1683,6912548886),(1684,1085497816955330684),(1685,140204444491989),(1686,105014636109986),(1687,1139541012483776675),(1688,463918595274227737),(1689,4990007617582793113798049062600742),(1690,14462814860124271362078),(1691,866596112242180292797012377630),(1692,136903627808952),(1693,32644834507279763174400009),(1694,68726657876013),(1695,1121517267924459668),(1696,140754200354985),(1697,9445818464107209531561),(1698,4612172457770383605820),(1700,53332622319625),(1701,9445881521099398504607),(1702,9408965510005838848215),(1703,9335106465118356217914),(1704,102261628313658),(1705,1085480221749354653),(1706,1108018015256764582),(1707,1139548160853123229),(1708,486445941139071012),(1709,3984965149813551693844),(1710,68726658211900),(1711,563009333223923732),(1712,15053110669932885622814),(1713,105015307264163),(1714,138002401026172),(1715,9224362949179656364115),(1716,9335169526511678734456),(1717,12013813824),(1718,77380661420849022000152751),(1719,140204713124024),(1720,8117540287063797284998),(1721,11252991316006586122306),(1722,141303956119616),(1723,141303955308608),(1724,141303955292224),(1725,1157562009539035260),(1726,572025878931316781),(1727,563017030812082268),(1728,140754468946013),(1729,139100973129882),(1730,1148547113099509926),(1731,101163458895933),(1732,69827176489007),(1733,12013682752),(1734,1212480),(1735,75566165760667020611002522),(1736,633902378359595186577796161735),(1737,75566940505900969258008722),(1738,1153061708313092311),(1739,69827377872990),(1740,69825498636358),(1741,140204578537530),(1742,8117409651884117090444),(1743,140204713058524),(1744,1067421839351619669),(1745,1153060609606901989),(1746,9445872508948716953684),(1747,118780872923781789446062112),(1748,486445391383437348),(1749,1117008714118381652),(1750,139650325954686),(1751,1144042962843959422),(1752,1153061709319676061),(1753,463918595274252313),(1754,1153060609606901933),(1755,68726725173308),(1756,16175161573),(1757,193140711459882176623574925321),(1758,9224430485583491866778),(1759,1139548161390289069),(1760,9445872513900143747284),(1761,141303955062848),(1762,68725584339004),(1763,3837359656632313913361),(1764,8191345281055881388189),(1765,1121528813467279513),(1766,1062975420973654229),(1767,255046176347754480575615148057),(1768,4464598510128509558820),(1769,9187505487634192973976),(1770,69825901346857),(1771,1531925),(1772,619035912999743154159323676818),(1773,391853302507372569),(1774,172884213632034432662837222096924932440070),(1775,563005485268705340),(1776,14295720093),(1777,1153060609606951147),(1778,136351991537689),(1779,986392784549593245),(1780,13540261456164526620678),(1781,1212474),(1782,436871705521209361),(1783,120960574849172),(1784,1153060609002922204),(1785,563003285440069652),(1786,9335038892430503157900),(1787,3984965149813551734804),(1788,4464598510128509558804),(1789,129205166956698),(1790,8707655931443618734229),(1791,1153054011731583152),(1792,792729753295806604),(1793,1507481),(1794,116004651442196),(1795,3837377677625947004933),(1796,1157562008733728868),(1797,1157561452132761696),(1798,140754468946125),(1799,140204713124045),(1800,136903761911961),(1801,131956697014313),(1802,8523096095),(1804,314465787076056600149672198150),(1805,123155571187808),(1807,619044377214654560520776073350),(1808,12961433463249764844314475610322968585),(1810,10256772556582583205911),(1811,76473192162263870943240276),(1812,16845365358),(1813,483366),(1814,5192923331761314468430139832377428),(1815,1139532215987470420),(1816,1204381814968520404782895708324978658375811092),(1817,11878801468),(1818,1153060607123234942),(1819,633893310382813303043425280134),(1821,1108004270019068039),(1822,12349317273),(1823,2550341651),(1824,9408979025752724644060),(1825,4612154448320548937796),(1826,141304358772860),(1827,9408965510005369086167),(1828,77380587633873826204000376),(1829,1053968221517553861),(1830,1053965472738410592),(1831,1053962173935091798),(1832,9224371956933029716122),(1833,1126035161202704531),(1834,9372085528807870210174),(1835,9335169463831663124545),(1837,3837341646082565283910),(1838,14462634679850527547410),(1839,1121528262838706241),(1840,1148553160681996466),(1841,102815948316756),(1842,9408979023553500029150),(1844,116558500888616),(1846,628950013407461923093472321662),(1847,9408970009756571443397),(1848,140203907670230),(1849,1053967671761666148),(1850,116560783319124),(1851,1053962173263577112),(1852,1139528917520195737),(1853,1026939476591968404),(1854,9150670558377631498360),(1855,9150670558376892497964),(1856,9335183035107242082328),(1857,1148522371134759059),(1859,140204578537635),(1860,98531291680774055216578568),(1861,76473192162267170082062360),(1862,7822198678715110162497),(1863,75566940483363176556175494),(1864,563003284097703961),(1865,76473191901026502099288212),(1866,729669461565677652),(1867,594282856345897863053374226580),(1868,141303419363557),(1869,51133398310982),(1870,9335178533710396555421),(1871,101165942669465),(1873,76776124724066510945616045),(1874,15302434957),(1875,12349317204),(1876,14295441466),(1877,9933094970),(1878,3837386673830354034724),(1880,982954919004692093313122091012),(1881,1080987620124303570),(1882,14361993223),(1883,4464612024227000295492),(1884,123156644962400),(1885,2576168100609209238213244592717830),(1886,8412706197842211086484),(1888,85768819892295),(1890,1270061829732941851),(1891,1947304460243947265236514482880518),(1893,123157651554400),(1894,9445872513899002306656),(1895,4464440855001540362265),(1896,4686036011752366809148),(1897,8523595835),(1899,8264871014483444801632),(1900,237708063994622468350447648774),(1901,47833453600787),(1902,1765480330611736622),(1903,1139543208688459916),(1904,505136059878268190525427335292),(1905,8264897985497432129561),(1906,88515048603696),(1907,1139539363417522260),(1908,53332622581777),(1909,9335115469570643828884),(1910,1134975282731212871),(1912,76473450488741795987030100),(1913,292766964148076561),(1914,122060287959188),(1915,4464575992130372706340),(1916,2023572),(1917,9932636218),(1920,9372085528807870136446),(1921,1153058410315055257),(1922,139650326012030),(1923,14227898432),(1925,139649319379070),(1926,139654688088190),(1927,1026915278745280556),(1929,15302287460),(1930,35737148063761),(1931,1769950939990507524),(1932,53330676391953),(1934,172881056776391677436787119654297764478982),(1935,8523620443),(1938,139104731414715),(1940,1460496911638618596537382763282436),(1941,3837377678728411848740),(1942,727947130590235460932083179554),(1943,1139548158436941981),(1944,1139547611096875032),(1945,9335106465116410019864),(1946,454914145604182036),(1947,828743703685767229),(1949,7),(1952,96768364961801),(1956,1139539363417530432),(1960,8892393607401084805242),(1961,1085493418639671340),(1963,36573990994972750305894436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x397c2288a371035 0x204254ec41502da 0x120c329821f0982 0x21445e48dbf167f) (w 0x1ae4292890900fa 0x5b40008b09008e 0x2d3c0df4b09953a 0x40c3438b0908a2)) (q (w 0x5b454e84150002 0x28dc3ff41bf8dce 0x1054292883308a2 0x397a0dfc1bf02da) (w 0x1b9e0df816d12f2 0x1aec25889390d01 0x2d744ca493988a2 0x270c43d8a211936))) (q (q (w 0x11440008a371272 0x10540df816d0dce 0x6fe2c483028003 0xb945d085230f51) (w 0x105600085251022 0xb9456b845b1061 0x148c48c8a3a8a4b 0x1edc43d458985ca)) (q (w 0x420a85250b12 0x2534530452582da 0x5b400082e50a4a 0x105400082e51a72) (w 0x5b472b890e8003 0x378440e44158002 0x1626000893a8a4b 0x5b2373c1030621)))) (q (q (q (w 0x14920d1c0010346 0x1f32292c4150002 0x10542c483ff060a 0x1496292887b0002) (w 0x239c10a86191d45 0x1a1c292885d103a 0x10340d1816d0cca 0xa8a000c001082a)) (q (w 0x1534170416d8a5e 0x79c0f28abc8347 0x1a3a20ac2db05ba 0x1496602875d182a) (w 0x1a1c4e780370fd9 0x1ede00587e48b13 0x63e150872b031d 0x27ba395c2751755))) (q (q (w 0x383434087cd8b4a 0xc1c0da48318cfe 0xf2422387dd0fb2 0x162427987fb0c7e) (w 0x2e2a0dac7e90f16 0xbac0da8bf11752 0x42c4862b03ee 0x1a43a441b58fee)) (q (w 0xc1c68a44478a4a 0x1e2c3f187e912ce 0x272434249398ff6 0x1f6425c893b8d02) (w 0x1fdc0da89390d7a 0x385476341b58b12 0x3cec2af8c1b064a 0x45e981169273))))) (q (q (q (q (w 0x1c440328328822f 0x136436b81d50e92 0x31ba032c55f09ae 0x19422344d78926) (w 0x19b451844478d1a 0x296c26b8447191a 0x1a3462a8ae10686 0x22e43b444478c7e)) (q (w 0x21340cd80e1014e 0x111c388c80b10d2 0x24e41e48307088f 0x157c79d811709e6) (w 0x38624a6c0010ae2 0xa8c1048329008a 0x157c2b881cd052e 0x3bd24b3cf3b0002))) (q (q (w 0x7ec4ac49c388ae 0xec41d3853106f2 0x45c0328b0d1e56 0x296c347855f1e76) (w 0x42b883430d1a 0x207c07089c280cb 0x270c032891e9387 0x253446184c90d12)) (q (w 0xec420b468989e6 0x180c3028c930a62 0x157c4b386890d1e 0x230c27985711272) (w 0x1a261a18001129a 0x105c0e683b11925 0x180c30285310a6a 0x157c1a186890d1a)))) (q (q (q (w 0x230c27985711272 0x253446e8001129a 0x253662188d88d13 0x8240ef8e15004d) (w 0x73414b82030652 0x9e000855f0ae2 0x295459e8c090db9 0x1d0c3988361061e)) (q (w 0x175c3be877b0f06 0x71c15e87368efb 0xa8c16d8c4f061e 0x3cec0ef816f052a) (w 0x19452d877c8e6f 0x157c79d81170686 0x15c449c80270e6e 0x9c332894d0002))) (q (q (w 0x162427981b50d12 0x1cde35e88a080cb 0x1df645d88071092 0x77c2eb8cf10ef5) (w 0x181c323864b05b6 0x45c49c866500ca 0x9c3be855f1e76 0x16240da868909e6)) (q (w 0x1d3c07b84da80cb 0x58c399872f0da6 0xb6c56681db061e 0x180c324864b05ba) (w 0x19434686910c0e 0x3cec49c80270efa 0x13cc2b886890cca 0x9e0da80010b12)))))) (q (q (q (q (q (w 0x2b84346872b0645 0x19631f8f3b0abe 0x1a346038275031d 0x13cc03241178122) (w 0x63e2b788dc80cb 0x194324cb451081 0x19b46468ba28d13 0xd0c6738ef709ae)) (q (w 0x1cac4d3882c8e57 0x431f8c550b9e 0x13cc2af868d088e 0x1a24183830b0c7e) (w 0x111c2b78710888f 0x1a24000830b060e 0x9c0da85890c92 0x192617187c4888f))) (q (q (w 0x157c1928e151db1 0x162427986899e76 0x208c45087fe8e23 0x2b7c387472b8d7a) (w 0x24408b8e150c0e 0x3cec2af8323064a 0x9c2c484f30e22 0x1ffc3b18824822f)) (q (w 0x1cbe4f888028e23 0x1c443a7c2e31c7a 0x1cac41e4711860a 0x192638886490e57) (w 0x1af447989f3160d 0x45c388872b0c92 0x16240da8027088e 0x45e32b8bfc804f)))) (q (q (q (w 0x111e279830b0d11 0x21d405388b90f0d 0x111c42b8065060e 0x205c0cd893501c2) (w 0x19601385890fe6 0x1a24182811710e9 0x1af425c8bc910ae 0x24c42c484f300ca)) (q (w 0x36a2013c027102e 0x1ea2032c243048e 0x38408bc9d90ef2 0x9e01388110fda) (w 0x266c411444796aa 0x255c3b187fe8b13 0x32bc3ab46498586 0xc1c412468985c6))) (q (q (w 0x192632486891082 0x1a2651c830b1485 0x2aa461347119336 0x1bc4658876f0936) (w 0xdc27985f5181a 0x260a2fac63f180a 0x76444f472b8506 0xbac79b41d9845a)) (q (w 0x1d2c75885348eaf 0x1df626b8a5b17c2 0x1df63be83430ed1 0x1f166ce805b0a4d) (w 0x2286000862b1bc9 0x53c02d80551dc1 0x4bc404493982a6 0xb0c3e982f31272))))) (q (q (q (q (w 0x19b420e494d814e 0x1da42b783431bee 0x15fc45c49578f0e 0xb0c00580db1b3a) (w 0x15fc4bd89568aff 0x29c1618001006e 0x8d41d0889e92af 0x354c1568267134a)) (q (w 0x4cc095812f0efe 0x33a44a688a112ae 0x1a3244fc0a719b2 0x15c47038c550efa) (w 0x29c674873b0f0e 0x2ebc64680370a96 0x431f8c05091a 0x9b40a58ad08efb))) (q (q (w 0x152c053877f055a 0x152c64a877d006e 0x1df666c8037113e 0xbec1d0826113c9) (w 0x40c436489f9bce 0x50c568486d8c56 0x129c0998938929b 0xb0c3e982f318ca)) (q (w 0x3d40d14939814e 0x1584727879110b2 0x20c07f8287089a 0xe842e683390206) (w 0xb8413c84108347 0x3d41a68c63021a 0x11347278a031356 0xb5406581a302ea)))) (q (q (q (w 0xc0c30b86110cc2 0x1cec602826100aa 0xcb467487870672 0x18fc346857f014e) (w 0x123444f8ae10992 0xdc161858f164e 0x9d404687288347 0x32c1948113181a)) (q (w 0x68c0a8815302fa 0x15fc39d8ae10d1a 0x30140538241006e 0x163c593848d0c7e) (w 0x32c6fc87688347 0x1dd44a6826503b2 0x4ac0978e730742 0x228424681a30266))) (q (q (w 0x169c2dc8939164e 0xdc053877d0b1e 0x68e0008cd919d2 0x36f20ecc0e915a1) (w 0xd0c40542618cbe 0x14d468e85308efb 0x1df43c3c4d717c2 0x103408181d9015e)) (q (w 0x31543c78807101a 0x205c2b88e070c7e 0x68c40f800119d2 0x198418e89ba815f) (w 0x1a1c02e880f00e6 0xab431f8f5080bb 0xdc02e83e70ffe 0x99c11a822d04da))))))) (q (q (q (q (q (q (w 0x203a02ec7ff055a 0x4d409b808300b2 0x8d402e81d90016 0xab41368267045a) (w 0x103408180af0ffe 0x1660d1881f19b2 0x1324524840903b1 0x1234206810315c2)) (q (w 0x16e4407858f164e 0x4dc0ec405d8b4e 0x169c2dc880f00ba 0x40c0d1881f00b2) (w 0x260a02cccd9081a 0xbec0098237096e 0x1766fd800d1bce 0x17c03a80730639))) (q (q (w 0x15bc3368df680e7 0x215c787884d083a 0x33a4057cad10196 0x4d618580590002) (w 0x22a20d1c65f037d 0x1dda0dfc62b0206 0x37ec161868700e6 0xb8407a852480e7)) (q (w 0x76634682790ba2 0x76411acc31075d 0xe8c3478c0d1816 0x32c1798c9900e6) (w 0x23f401b84f315a2 0x16409a87d11186 0x12dc0ce8ee080e7 0x1caa17dc153029a)))) (q (q (q (w 0x35946328303094e 0x9bc5e744098fa6 0x5440be895f0226 0x1a3c6068409096e) (w 0xbcc64c8dfb00ba 0x1f4c03982fb0196 0x4d447e88c30fa2 0x176161803709e6)) (q (w 0x33a4000830b015d 0x23742cd8df880e7 0x1f4404283af03b2 0x13cc46188fd1932) (w 0x61478a40af9816 0x20c09ac26f075e 0x32643478c0d015e 0x1f4c42f8ad10196))) (q (q (w 0x23f446187d1126a 0x13cc02e812b00e6 0x1640008ce9006e 0x207c185880080bb) (w 0x260a02cc05900ba 0x171411d83c5001a 0x360c18181a30506 0x12e41e986570586)) (q (w 0x76202ec8ef0d7a 0x2142e283af0746 0x1a1c18e80831656 0x4d460587c91176) (w 0x3264006868f181a 0x4ac16a80cb1952 0x1f245c8885b00ba 0xf4c35e8c1d1176))))) (q (q (q (q (w 0xdc27984b911de 0x16433282c319d2 0x1ce2d2880e80bb 0x17440d86bd1061) (w 0x16601b80590cae 0xc1c02c8c531bd5 0x14bc61081c280bb 0x19bc1198b330f0e)) (q (w 0x1e6c2468867175e 0x2be7038c5510ca 0x380209ac62b0dcd 0x524137c95f0eea) (w 0x4d40578005032a 0x342068103104a 0x19b420c40af858a 0x301416e8e310c1a))) (q (q (w 0x4d65708c0d0c7e 0x20c11581eb0519 0x76409a80eb02f6 0x1a342648c0d0b9a) (w 0x54402a831915c2 0x354401b84f30d0e 0xc1c43a8c5510ca 0x7dc006863f19d2)) (q (w 0x4c16a80cb08da 0x33646a982ad1666 0x257a09ac689058a 0x4d40a481d99c02) (w 0xab4599886705aa 0x17400682c5015e 0x30143448cd9006e 0x354467488750c7e)))) (q (q (q (w 0x1760008059060e 0x1a3462482a30be9 0x9b4297828f15c2 0x19bc2bb85a70f0e) (w 0x12344338147175e 0x30143448cd9006e 0x18fc62a88650f36 0x33a443a8e0700ba)) (q (w 0x2be02c83071aa2 0x16e45ba81310735 0x1ec153826d0b4e 0x6740ca813f15da) (w 0x103408180af000a 0x43448cd9006e 0x164183882500ba 0x65409f826e826b))) (q (q (w 0x4d400680af000a 0xdc2068103104a 0x164344800119b2 0x8ba057c05d060e) (w 0x4a40418b750b4e 0x1544f4800b0262 0x2dd409889e8826b 0xc1c09a826d0b4e)) (q (w 0x2bc6a982ad00ba 0x4d602c868919b2 0x8ac0f5c1eb0385 0x340aa80550106) (w 0x37dc434422f858a 0x32c0a1826d0b1e 0x2ccc009812d045e 0x762137cd53055a)))))) (q (q (q (q (q (w 0x2ccc433826f027e 0x2bc1568135001a 0xc1c43a8d5100ba 0x1a2466c8ce9006e) (w 0xbcc188405d80b2 0x402e862b0206 0x9ac0a58310815f 0x12dc69480130466)) (q (w 0xa745c04135894e 0x4d4002817d0652 0x21042b88e07015e 0xdc315840d0206) (w 0x230c47e868919b2 0x17443e8ce9126a 0x2022057c00100b2 0x9e411a41358ef2))) (q (q (w 0x32c09fcc0d1c56 0x2ccc63284a7029e 0x1f4401b84f3026a 0x21f4325868f0d1a) (w 0x2bc6a982ad00ba 0x4d602c868919b2 0xa3410b8b5905ed 0xc644d581d701de)) (q (w 0xae47158b3d18d2 0x76643e864b0d0e 0xab409a823592be 0x336401b84f3015e) (w 0x173434787d30d12 0x17443e864b0d1a 0x4a4041413580b2 0x76411f880900aa)))) (q (q (q (w 0x3142094c2ad0fa6 0x8bc0a18265042e 0x319409684a70242 0x1a342e681291666) (w 0x13cc43e864b0d1e 0x354c02e82ad006e 0x1643448cd9015e 0x2bc1568235026a)) (q (w 0x1a2466c803709e6 0x1a342e6868f0fa6 0x16402e887d0c96 0x2e5c1828b7480bb) (w 0x1a146f886550b6a 0x2be25c86bd0d02 0x1f2433284f3027d 0x21e4325868f0d1a))) (q (q (w 0xdc02c805d015e 0x32c4ec8b568253 0xdc02e80af0252 0x1af4583405d80b2) (w 0x206c4018307103e 0x16601b805900ba 0x2c1202ec6bd17e9 0x195c01b80af949a)) (q (w 0x216c5a8883c8253 0x1034081812900ba 0x1f3202ec059006e 0x19fc3408e0d11de) (w 0x2932094c6bd0cae 0x12e425a881b1572 0x40c192817d18fe 0xe3c190412d8cca))))) (q (q (q (q (w 0x199440188450972 0xc9462b8800826b 0x31e433281351506 0x17409686650206) (w 0x17602c8037081a 0x1a3a057c657015d 0x375c096cc99075e 0xc94149809102fe)) (q (w 0x1f2447a885b0646 0x13cc05781291176 0x2be3328059006e 0x9d409681051679) (w 0x1f2443c864b0d1a 0x2442af86651176 0x293439b8c22826b 0x192c75d413f8d7a))) (q (q (w 0x157c09f88450f2e 0x157c612812c827f 0x50e0678cb6825b 0xdf41c3849f1919) (w 0x1d6c09681050286 0xa4c2af86650822 0x5fc2798135027e 0xdc0fb83250122)) (q (w 0x164057805d0646 0x2f8429a405d9e76 0x301431f88fc815f 0x15e46eb8c86826b) (w 0x1a34249849b04ea 0x4d431f8af11452 0x5fc191809100ba 0x325209fc059064a)))) (q (q (q (w 0x207c05382f31172 0x10440678cd68287 0x50c42f8293025a 0x24409a803709e6) (w 0x1f440bf817d0646 0x164192813f1186 0x1e8c6b9413f80ba 0x95a0a1c7290542)) (q (w 0x15e400281431afa 0x124c24d858f04ea 0x2bc4514868d091a 0x4d420681030c7e) (w 0xc8c048813f00ba 0x4192817f02fa 0x2e14178414380b2 0x33c3698707057e))) (q (q (w 0x4b45a38411019a 0x192c346868f04ea 0x13cc3e8887d1186 0x4fc02e8135006e) (w 0xc940bf83230122 0x204a01bc14300b2 0x205440d88191c8e 0x1adc51e40599042)) (q (w 0x216c429865d00bb 0x11f2096c86110aa 0x19da09fc6430926 0x35744e8849b0b2e) (w 0x17445d41439b8a 0x76645788c71156 0x44a117c59d0ced 0x162c650423592f6)))))))) (q (q (q (q (q (q (q (w 0x379c6528d9284af 0x1da2137c65d04cb 0x126c11742759b66 0x22ac3dc89d0845f) (w 0xa861858770851b 0xa9e0658aa90f49 0xafe05387790f09 0x202a17dc48713a9)) (q (w 0x1adc47a437d978e 0x33b4472865d147a 0xdc48083cd079e 0xe3e0c48b6c870f) (w 0x325c4e843af91d2 0x21dc68d88688813 0x132435b86a50c4a 0x299c204447d966e))) (q (q (w 0xda443444099a7a 0x21c41f98b0d12aa 0x257c25b898e893f 0x1fe22a807e8a4b) (w 0x39ca2e2c4671c6d 0x239414645f58a86 0x1b9e2198eb4851b 0x1cae328865d10f9)) (q (w 0x367c2d284a51c9d 0x247c48d8e0d0cfe 0x1cde3958e45147a 0x30e23bbc4951e69) (w 0x23da3bec7bd0312 0x4470f47a389d2 0x1f261fa84188f73 0x24f23e6c6b116d5)))) (q (q (q (w 0xe843dc45e98bd2 0x20c66eb88028f73 0x383433f85870f71 0x16d42608a1c90ef) (w 0x22861f8861c913f 0x2f3433f84ad1ad1 0x1abc5e448a98d5e 0x24e62da880e91df)) (q (w 0x1b7e04682970dbd 0xb524a6c30515fd 0xb944214955828a 0x8bc6e28a6692af) (w 0x167c1c3840892cf 0xe1e1178dc51a7a 0x7641c387371255 0x3cec09680370526))) (q (q (w 0xc8c0bf81850312 0x2e42096c037064a 0xc940c4882b00ba 0x32940968b2d0f4a) (w 0x28f435b881a80bb 0x174409832517ba 0x14942ee8c0080bb 0x4b64af898f094e)) (q (w 0x1ee40ecc4b718b5 0x32721c3c6a10bba 0x37141178d3d0526 0x23ec1c3822f9856) (w 0x5f4161862709ca 0xc8c192818502fe 0x25842a581508813 0x214c05380550f4a))))) (q (q (q (q (w 0x22ac3dd8a3f12ce 0x5f479d840911ca 0xc8c147832502fe 0x14964d288548813) (w 0x22bc3df8967147e 0x5fc79d8409075e 0xc8c14783250312 0x1a8409689428813)) (q (w 0x24ac51f862709ca 0xc5420487d3123e 0x102619281890626 0x17745f18bc11801) (w 0x189c27286a10586 0x204c5ee881b0b3f 0xc94191828f0812 0x6141174409862a))) (q (q (w 0x1adc192832302fe 0x1492117c6b71036 0xc8c0bf828f12ce 0x22bc3df8a3f064a) (w 0x14963be83af132a 0x149439bcbdd0649 0x3914495422f845e 0x8bc292c3250312)) (q (w 0x2dd2117c05d0812 0x17740ec88671ca2 0x189c27286a11006 0x5c44be8aec8813) (w 0x35342048a3d0516 0xc940be88790d6e 0x1026438899510e6 0x28fc2c383e90f71)))) (q (q (q (w 0x1ec4350851511f6 0xa34643862709ca 0xb6c0828273161e 0x126c303864105ba) (w 0x5f40bf8185091a 0xc8c6e286770ce2 0x22ae2c782c3064a 0x181c3208adf13a1)) (q (w 0x19c4042817f0936 0xc941918dc50cee 0x265445787bf147e 0x22ac3dfc77d075e) (w 0xf0428a48ab8b1e 0x23ec2c387b90772 0x189c4af84e50d42 0xee44ca892a8773))) (q (q (w 0x22ac3e9881f123e 0x3272455c3130586 0x181c32082db04e6 0x19c40bf81850936) (w 0xc941918dc50cee 0x22ac29287bf0d6e 0x102402e822f0b1e 0x21e435b81d880bb)) (q (w 0x21cc272832502fa 0x366c4ca88711006 0x1c8a02ec05d0cba 0x9cc0d9857d048e) (w 0xc8c6e2867101de 0xb7416d82f105de 0x8be15c864518d2 0x172204c4051b1d)))))) (q (q (q (q (q (w 0x11d420c4525845e 0x31cc17881251d8a 0x61420886dd0e0e 0xc8c077810504e6) (w 0xb7416d8c69064a 0x23f446181058572 0x17602e85250fa2 0xf3426e82731685)) (q (w 0x3d442c8b3705c2 0x144a292c4331d6a 0x624292472388ce 0xc8c6e2817f030a) (w 0x149602e8037064a 0x6140c483d50821 0xc8c15d827302fe 0x295c4d582e1064a))) (q (q (w 0x23f446183d581ea 0x17602e85250fa2 0x12208cd010009 0x129c4c7452594c6) (w 0x10241c347bf870e 0x178c18b895f02e2 0x102627286271a9a 0x261a455c92f10f5)) (q (w 0xc4c4af4983927e 0x1e9406d88b91d06 0x215245cc7bb014e 0x364456e49879336) (w 0x263e35989c70bc2 0xdf61408add06f9 0x23ac1408add0bd1 0x152c2bf45e99082)))) (q (q (q (w 0x2e9c420412f825e 0xae4538893c8a97 0x98c694826a8aff 0x31941438dff0566) (w 0x19644be855914f6 0x3654220898f0d4e 0x271c2f08add08ca 0x24fc20681030afe)) (q (w 0x21f435981f7006e 0xa1e1408adc84c7 0x3992159c76f09b9 0x189c27282c310ee) (w 0x1a044098803094a 0x254c33283d5020a 0x2dac406878f100e 0x41601b805d0d62))) (q (q (w 0xdf21eacd81082d 0x1ffc140810300fe 0x1ac45b5837d9a22 0x1ac45b5881b006e) (w 0xce456e457f806e 0x2e5c53586b18f22 0x2fcc12c80110026 0x19fc68884ad0b4a)) (q (w 0x1abc454889f1b3e 0x5ae0b5831690ef 0x2f9412c85a51261 0x39342d28926913f) (w 0x383433f89951153 0x1a04256803712a6 0x30ba475c03712a6 0x41402e88eb132a))))) (q (q (q (q (w 0x22fa02ec1050e6e 0x1c12082c40509d2 0x18ca327c64d0c9e 0x28fc6b6470588ca) (w 0xafc43048bf8106 0x5fc191896711d7 0x1f54117832510fe 0xdc41088c71202)) (q (w 0x2a145b5422f80ba 0x265449688211263 0xdc02e822f1296 0x231c4808b8080bb) (w 0x3444620894692cf 0x162447880ec934b 0x148468f82871ea6 0xc2c183887b145e))) (q (q (w 0x17a62f489468a43 0x3372290c9a50a42 0x1be455b48f192f6 0x162402e830b130e) (w 0xc1c43d805d0616 0xc1c43d8a2f00ba 0x17429089a50616 0x24f42b68cac8b13)) (q (w 0x197442f898f052e 0x24fc02e87111336 0x11944208047006e 0x2694206810311ba) (w 0x1acc01b8c0300ba 0x14842c48935128e 0x23043ab452180ba 0x1626183887b0616)))) (q (q (q (w 0x214c4268db31045 0x4bc13a87728df3 0x3b437c80a71172 0x1adc1be828700fe) (w 0x21ec2c481030502 0x174081830b060e 0x9d602e89a50bd2 0xc2c52088f11099)) (q (w 0x55c170428780ba 0x2494648882b03c6 0x394c3b44157814e 0xb0c053815711e2) (w 0x2054478880a82af 0x1dcc14382c302ae 0x19741858275131e 0x24fc183887b0586))) (q (q (w 0x1744d28c41006e 0x24fc206870482af 0x17462086b3006e 0x55e13a81570206) (w 0x263c46e8dcf1279 0x24fc42088c311fa 0x24f2143c65d006e 0x23742328db3138e)) (q (w 0x1034143891f0206 0x207a143c6b31082 0x2104290828704c6 0x55c4a3805d134a) (w 0x320c02e415784ea 0x55c4a1426382ae 0x21dc4a0415784c6 0x98e0ab803712a6))))))) (q (q (q (q (q (q (w 0x207213ac6af1411 0x2f04262426384c6 0x1ee44aa81a2850f 0x19fc707893f0586) (w 0xdc4a98681095a 0xdf60ab82630d5a 0x2f9c5cb85a510b5 0xdf443d83050a43)) (q (w 0x1ab434084ad0cfe 0x98c01b895300ba 0x3464143437d82ae 0xb0c35686811c1e) (w 0x55c2bf8262850f 0x15fc2328a268aff 0xdf42068103050e 0xdc0ab895304c6))) (q (q (w 0x2d746df881a850f 0x55c4a9805d04c6 0x55e143837d006e 0x2c00682a10fa5) (w 0x31e06381a284c7 0xc2c46e83431269 0xfc42a1841b1e1e 0x554065861d06aa)) (q (w 0xee428a83e9013e 0x1034131895f147e 0x28f418984e50586 0xcf42a08a2e8347) (w 0xfc43b4841b0686 0x32c19c80ff089a 0x9040538ad1025e 0x139451e83150346)))) (q (q (q (w 0x31c17c858c81ff 0xfa404f87b902a2 0x144c5a084e30d3e 0x28fc189895f0586) (w 0x247c1858852818f 0x98c23380c68347 0x174206810304de 0x31e16181570c56)) (q (w 0xaec00d896909b9 0x280c6058287857a 0x2cdc4d5810f181a 0x3174065873b01ea) (w 0x29c45c8ad1025e 0xdc08180ff018e 0xc0a063c4f300ba 0x1394350858b12aa))) (q (q (w 0x129c16184b70f72 0x123420581a281ff 0x17406380ff0586 0x2b440a2826081ff) (w 0x12dc25387b901fe 0x1442063c2c3018e 0x179c1f48adb087e 0x2ba44af80830f72)) (q (w 0xa1412b812b0b16 0x23ec17e82ff0d56 0x82c05640ff89ca 0x8844e9820d0386) (w 0x5540a880db05f2 0x15e16183e900ae 0x8e42c685410b85 0xb0c06d83550442))))) (q (q (q (q (w 0x15c3dc82d5015b 0xc4c34b8a3f12be 0x23ec35b82c301fe 0xb0c13240ff89ca) (w 0x2b40998e1e841b 0x27c0aa815101b6 0xb0c23380570a22 0x27e15e800880af)) (q (w 0x18ac34c869700ad 0x28fc189895f0206 0x103407f86b7041a 0x1741318157018e) (w 0x16fc2d583a080af 0xcf41a18a2f0a86 0x11341f8841b0f5a 0xce412084e511f6))) (q (q (w 0x2b44065812f014e 0x303414340ad8062 0x26ac5018493021e 0x22e415380f5166e) (w 0x202411080cb015a 0x2b44097873b065a 0x13cc1618037014e 0x5146fd8220815b)) (q (w 0x1ee416a82c301b6 0x98c02b84b7094e 0x15e161805d015a 0x1c8a056c2a105e5) (w 0x31e31388bd027a 0x189c06383130b89 0x6c1b58f28818f 0xcc40878a03010a)))) (q (q (q (w 0x8dc42c8bbf0106 0x22f417e81210256 0x13240d580c70d2a 0x36c3738b37015a) (w 0x18ac20681030196 0x3d413182c302ae 0xb5402e86270346 0x3882063c1f70586)) (q (w 0x43c6068a0303ce 0x2cdc1708d1b021a 0x3b407880cb01ea 0x9040538ad11172) (w 0x37ec00940ed83ee 0xb5406d8145015a 0x3b406384b7094e 0x17402b86270c4a))) (q (q (w 0x6fc0ab40578586 0x2af202bc0570586 0x106c00d885f0526 0x2a5c0898ac1184a) (w 0x29040c483af0652 0x44c04688a100ba 0x36c05681ab0652 0x29040c482c30196)) (q (w 0x26c0a7408d80ba 0x23416a40ad82a6 0x9cc3ce408d8586 0xb7419480cf14ba) (w 0x444198895105c2 0x3d442c83af152e 0x2343138c390346 0x23602e8a410312)))))) (q (q (q (q (q (w 0xa9c4da83f11575 0xc40c484970832 0x20ac19c88090196 0x29c3bc82d50442) (w 0xa9a063c08d0586 0xb544158809092e 0x29c06386270ef2 0x15e1618057011a)) (q (w 0x1074089801b0095 0xcc109404b892e 0x303c63d408d805e 0x1a9435b8878818f) (w 0x3b602e8307044a 0x189c438847d10f1 0x3b602e830701da 0x21e4078c6b70811))) (q (q (w 0x3408680f510e2 0x1de416a89e90196 0x3fe02e8307194e 0x2dd443385e3132d) (w 0x1adc6a981910d42 0x4f607f80ec825f 0x4bc1c384810e45 0x150a097c6b701e2)) (q (w 0x4bc43c41459a0a 0x40c3bc89e9001a 0x329c112862b081a 0x3b40ab813d02fa) (w 0x1c62097c05d060e 0x614170810f03ce 0x3d45018d1b02fe 0x21c404580ff0196)))) (q (q (q (w 0x1854313862505aa 0x21ac12080ed025e 0x22e0fb805d060e 0x32c16a810315dd) (w 0x140c264804b093e 0x21cc0c48497150e 0x18ac20681f70116 0x22e0ab805d060e)) (q (w 0x40c04582eb1985 0x22e0ab862b00ba 0x13943138e450d49 0x21f415c89ab123e) (w 0x15c02e86890116 0xb14078894281db 0x247c3e987791012 0x3b443e82b91356))) (q (q (w 0x17402b86890116 0x49432682f681db 0x1b4c383875d0366 0x137c067876d0ed6) (w 0x3ba424a848f0226 0xca401b8b2514ba 0x7dc39440f18312 0x1f4447e8c690482)) (q (w 0x21f415c82db04e6 0x21045b880c681ff 0xca407780f101fe 0x31a44d582db05ba) (w 0xae4076892b0312 0x23f446187d110fa 0x17402b86890116 0x22e4bd8d5e80af))))) (q (q (q (q (w 0x163c2d98df7102d 0x202c18a859f0ad2 0x3d44098059147a 0x16640d86b709e6) (w 0x1641708f41021d 0xdc400881b055a 0x375c02e81570616 0x20546eb804a80b3)) (q (w 0x21b40fb805917ba 0x12e02b881f02ae 0x207c02cc3071005 0x12e02e80570096) (w 0x40c1758d5310f1 0xc1c02c8cc30c56 0x55c1838d9b00ba 0x174025865d0d12))) (q (q (w 0xbac6a9894280af 0x207c167862b0206 0x1964344805718ca 0x12c30c865d0cb6) (w 0x1b7a025c15700ba 0x148400d83430526 0x12b433f841d113e 0x15e6cf86af091a)) (q (w 0xf4c1b78df704b1 0x369c24683e30aee 0x137c27f850111c6 0x1bc4375876f0ea6) (w 0xa4c3d18beb0dda 0x216c48d892704a2 0x297407980f500ae 0xebc089810d184a)))) (q (q (q (w 0x1743e689530efa 0xb0c4bd80370096 0x9d45c840578652 0xdc025895300ae) (w 0x31e6178ecc80af 0x15c0c489530f9a 0x206a02bc0370096 0x33e440540ed8252)) (q (w 0x367c33f848d189a 0xca4126881b0d5e 0x254c0ab805d1002 0x206a07fc0370096) (w 0x254c07f812984ea 0x3fe0258057006e 0x15c07f80ed17b9 0xc146a740578096))) (q (q (w 0x19fc25685a50a42 0x2d92076c6af1b3e 0x9cc078872916e2 0x26ac16e82db01de) (w 0x22ec18282b918d2 0xebc19480ed10f2 0x15c4a980c71872 0xdc025805d0f9a)) (q (w 0x3b40c480c681db 0xdc02589530f9a 0x9b402a8082818f 0x12c4a9812881db) (w 0x15c0638b5d006e 0xc2c475404b80ba 0x1a04736867e80af 0x3c635c80c79aae))))))))) (q (q (q (q (q (q (q (q (w 0x17207fc0db0f09 0x15e01b804b00ae 0x15c4a584f31261 0x2fba02bc04b006e) (w 0x1d4c20e84df092a 0x1bac00d803d0ede 0x3d40798abd0de2 0x4340898beb0356)) (q (w 0x24043ea80cb01fe 0xca414982d5118e 0x15c49681891e32 0x12c01b82c310c2) (w 0x208401b804b057e 0x35ea02bc04b006e 0x2534410894901e2 0x21fc183894b12a6))) (q (q (w 0xdc025805d00ae 0x25342798a8481e3 0x21fc183894b12a6 0xdc025805d00ae) (w 0x1ca45b8896681ff 0xb6c1948b2504e6 0x24043ea82b918d2 0x3a8c246892d0312)) (q (w 0x254c07f830510c2 0x15c43f83071296 0x18ac01b804b00ba 0x3784487403781e2) (w 0x113c500404b806e 0x3ac07a891d1b56 0xb947534057921e 0xb72078c03700bb)))) (q (q (q (w 0x21ec15c803700ae 0x345a025c9290096 0x3c4419883708b6 0x1a1c01b804b127e) (w 0x217474889468097 0x17441940578096 0x3fe748854a81e3 0xdc07f805d1045)) (q (w 0x2502025c0570096 0x239c32886810d5e 0x390202bc0370cca 0x15c02540ff8ca2) (w 0x1a0425f80f080af 0x12c32880570d5a 0x190c671404b806e 0x166448440578e96))) (q (q (w 0xd6c42c40f19222 0x10e432184dc8253 0x4f6025881c825f 0x19740abc2c30c39) (w 0x148c48c82d68347 0xdc688890d05ca 0x1ab42f8413d827a 0x16bc6e680fe8367)) (q (w 0x8362288c02837f 0x12e025813d0ffd 0x109209ec0a90341 0xdc21342139c96) (w 0x89601e83748443 0x2ce212bcdb51c91 0x26544f04259889e 0x361c01b893f0c6a))))) (q (q (q (q (w 0x20cc110868705ca 0x882132c0371222 0x24fc31a42859956 0x34ac02e8736850f) (w 0x99401b828516fe 0x17440f42858442 0x1761108285006e 0x322142c64510f5)) (q (w 0x26746ec40c98596 0x2b446f080df1d1e 0x24fc02582a18586 0x1e5411082650d0e) (w 0x300a153c05d0cba 0xd9215fc6870d66 0x1ad403f82cb938e 0x210418381031dc6))) (q (q (w 0x174132822108a2 0x83203fc2a710f6 0x22aa132c6870d66 0x17403f8835054e) (w 0x3cbc716867e80bb 0x8840d9805c80ff 0x16b42548bf28367 0x1944707867f0d02)) (q (w 0x1740d988330d5a 0x12e01b804b0442 0x27b4038812d1021 0x28f46a68313062a) (w 0x10cc32e803709ca 0x27b426487be80bb 0x9bc1898315129e 0x1cf2096c9050cba)))) (q (q (q (w 0x19c429886430756 0x3c42b1851b0cee 0x18944858b551212 0x241c45388e1025a) (w 0x21444888d3d0586 0x3d4192817d1022 0x2144185805d120a 0xdc48689071222)) (q (w 0x196c253810480bb 0x5f40ec821f06ca 0x2bcc0c883251022 0x24140eb862709ca) (w 0x21bc15c89ab05b6 0xc2c081890d00ba 0xdc483891110a2 0xdc48888511d22))) (q (q (w 0x1adc486405d8096 0xdc4288e91120e 0x17601b891100ba 0x4f2078c6270345) (w 0x27fc12c850f02d2 0x4b622784e507fe 0x25f40ba828b0105 0x330432c8a3d0d42)) (q (w 0x38ec4e280f1025a 0x13941ff89ff0c4e 0x4b608180f1889e 0x3d437882b30871) (w 0x10e209ec813101a 0x3d432183f90102 0x4f2040c813161e 0x2041bf859d1b6e)))))) (q (q (q (q (q (w 0x33ea040c78f1a7a 0x6ce040813d8526 0x10e2097c605025d 0x19c439383f908de) (w 0x1b743b7812f0ce6 0x21ac07a812f8de2 0x378443888650f36 0x13cc34381b3027a)) (q (w 0x6ce192817f030a 0x76632282b91341 0x24bc42241b38366 0x6cc42988011bc2) (w 0xb0c10a88008367 0x966344830b0443 0x21e409e8de10101 0x5fc279868703b2))) (q (q (w 0x6ca040c325030a 0x4b602e812d04b2 0x4bc1e683cf0879 0x1c7477681e8825f) (w 0xb8414982bb168e 0xc9419188591356 0x247c07a87d111fa 0x1a246f0881e8367)) (q (w 0x40c07881b304df 0x3c6096885f00ba 0x21ca096c30b0649 0x6245ee81d91bc2) (w 0x6ce185812d825a 0x26540d1c1a30d11 0xffc31381b310aa 0x3bca0d9c0f100ba)))) (q (q (q (w 0x3d409741d9830a 0x3a4445787bd122a 0x4be60f813d03b2 0x4bc0ecc99510a9) (w 0x1a1c0d98259054f 0x26520d9c0f100ba 0x3c40d9892b04de 0xffc75940f180ba)) (q (w 0x17620d9c6b7089e 0x4b2137c3d11bd2 0x4b602e80f10366 0xffc22789c51001) (w 0x68c02e812d03b2 0x4b602e862707fe 0xc2c09786b70101 0x4b4078805d0d0e))) (q (q (w 0xa9c35b885a8103 0x4b404082590d0e 0x1872040c0f100ba 0xffc55f412d8c4e) (w 0xd6c2b48552825f 0x9c412387288347 0x19c4177810b0646 0x11d445b41b38c8a)) (q (w 0xbbc17886730afa 0x76618386450ce2 0x91e6ae8d3d10ad 0x2264423830910c5) (w 0x166453642598d12 0xa9e2b88271839a 0x10bc7308e6f0c39 0xbce32886828567))))) (q (q (q (q (w 0x224442381cd104d 0x47e018811e85f3 0x25c2196c6250ab9 0x226442388630b32) (w 0x442343319122 0xdbe06f8ad086ab 0x2f52064c0dd0191 0x37621c843701f2)) (q (w 0xd8a07cc65f0271 0x1954697437d88a2 0x1ff21bfc6850d02 0xe1e0008913006e) (w 0x1a121d7c2e71add 0x166433743b9897e 0x10266f087d887d3 0x12a4745440b8fbe))) (q (q (w 0x6d60da87ec883b 0x35c2205c3070815 0x18a41ff861d058a 0x1a346088322884b) (w 0x1f72213c63f15c2 0xc1c2134433814e 0x11963208d7e887f 0x221223ec2e71319)) (q (w 0x224c6e5882703ea 0x2254311888d0c42 0xb9c23086391122 0x22341f983d48903) (w 0x19443568cd108b2 0x273c442834305ce 0x125c1a18b0c87ab 0x11646bb8636893f)))) (q (q (q (w 0x2264173849f111a 0x273c343861f07aa 0x22442408885111e 0x2bac44543d599d2) (w 0x34b422543d587aa 0x36cc449444b9b0a 0x1f8435f89c7110a 0x197c4eb4481904e)) (q (w 0x11441ff8cca893f 0x2f6c44682b90f42 0x32fc44584dd90c6 0x225435c82591af2) (w 0x2012288cdc31aee 0x368429e454b81ce 0xfa4448457d9116 0x18fc44584970afa))) (q (q (w 0x14444028de1108e 0x14466bb8d791b86 0x3261b380c90f65 0x27ac11681750639) (w 0x2ec409b88ad162a 0x35c421689cb0776 0x37c20189b90c62 0x32416187a10f66)) (q (w 0x19840ab413787aa 0xf0c21441578802 0x2ec42dc826b077e 0x55c09c80f90c2e) (w 0x8c4167862d0c62 0xf5406482c3001e 0x137435986b9026e 0x14446bb8dc31af2))))))) (q (q (q (q (q (q (w 0x118a064cd75112a 0x125c28888851336 0x370c44a80c91116 0x3266c680cb1af2) (w 0x116c1ea89cd0901 0x347c4468ce91116 0xb942404137912a 0x34241408dd3111a)) (q (w 0x55e09b889508b6 0x4dc44880cb1525 0x223209bc1571116 0xf54064813716ee) (w 0x125c4258898826f 0x223c0658a91091a 0xb2a09bc0c9026e 0x222a0abcdd308a2))) (q (q (w 0x14a40648157026e 0x152c445413787aa 0x32c09b888d1526 0x209a0abcf07026f) (w 0x2acc448417585ca 0x22346d981748503 0x5d631988930c46 0x1f8414089c70c76)) (q (w 0x32409b815707aa 0x271c0ba4137910a 0x32431d87e1110a 0x1a940b982fe8193) (w 0x3220abca3f117e 0x16947a440c987aa 0x4dc5db4175900a 0xb44317861c8503)))) (q (q (q (w 0x27640648ac51ad6 0x35aa064c281026e 0x33c5b0413793b2 0xb2e22083628503) (w 0x6fe34381bf1805 0x1eca1ddc6450c1d 0x114431944418ef2 0x1206141858c88c7)) (q (w 0x10bc26ec8c506ad 0x152e30987b88a23 0x4419b833b0851 0x211a2bec3a10026) (w 0x1944522457f9766 0x7405886d28b13 0xccc6838e42803b 0x25d21fcc3fb07f2))) (q (q (w 0x225a0e2c1c50396 0x162e2b781cb8192 0x68a2cfc6251cc1 0x1e1a2e1c1e312b2) (w 0x8222e2cc550686 0x61c0208503012a 0x17a60fb82ea8bcf 0x3842f8c9d90f65)) (q (w 0x17a64ee87790bd2 0x94c767462d8c56 0x27c20a462f84a2 0x146c52f85310046) (w 0x51419d409f8ac6 0x8bc22341458806 0x2ec111422f881a 0xb1c3c840bb83b6))))) (q (q (q (q (w 0xdc485821506ce 0xb143c844159126 0x1fd407082d5058e 0x11d43864415882a) (w 0x42c3388673016a 0xc1c15c82dd05e2 0xcf429c40b58c8a 0x100420f81448217)) (q (w 0xbc601b8446828b 0x107e18585991865 0x3cc086815d129d 0x140c0c386dc82bb) (w 0x13541ef87490932 0x61e2eb8783099a 0xf7e32184910cdd 0x287220ac4151031))) (q (q (w 0xc1c4ca44758d5e 0xffc229842a8baf 0x1a2617887a88c9b 0x1e5234ac00d0016) (w 0xb8c08f46978422 0x98c19046df81ca 0x329c13042638f32 0x361420a8aa515da)) (q (w 0x12ac0a082630742 0x6945c784bf097a 0x1e540be87b3139e 0x2c07286df023a) (w 0xcc017800d0062 0x1ec03c8071006a 0x98e13a87ca8283 0x186465381090fa6)))) (q (q (q (w 0x38400587b305aa 0xe243cc4321801a 0x47c17187950642 0x1c40be81a501c2) (w 0x273c0a087a900f2 0x34005882b0f66 0x4740708788823f 0x2c0178031023e)) (q (w 0x604086411f801a 0x3d454d414181e6 0x1b6c21541a5966e 0x27b427b843907e2) (w 0x3d40d2810d0f12 0x1e4038800d0016 0x359a190c48d00f6 0x14c43e143a18c22))) (q (q (w 0xf4c2a3858f0b5e 0x1f4c3e582db0c06 0x2b84528868f0d22 0x10543eb8ed315da) (w 0x33dc3148627067a 0x1ec03c8071137a 0xd401884450992 0x1b7e01b87a08a8f)) (q (w 0x2c2a386e78f52 0x34a2a3c48d001a 0x5c36a86fd0dbe 0xaec15e84f70222) (w 0x1e9c01289ab1556 0x2c41587bb01ea 0x151c3dd8321001a 0x47c3db800b1056)))))) (q (q (q (q (q (w 0x9cc3764321801a 0x23c1708cb70652 0x4340888503002e 0x3d43d0818912a2) (w 0x20ac3d387b1004a 0x3408f87b70016 0x11fc0a740258642 0x1122047ca5909de)) (q (w 0x1e40478627158a 0x132427f878902fa 0xc8401a8031088a 0x1eec005800d1056) (w 0x1b6c3c44025804a 0x340058aa9011f 0x38143d445478196 0xc400589bd017a))) (q (q (w 0x1b7e0658035001a 0x13bc20c847f0741 0x189c36d87d714b2 0x1eec22286df0f12) (w 0xd401880cb0a8e 0x3408f800b00f2 0x14c2012c0250642 0x1e8208fca5f0046)) (q (w 0x1edc005882b0312 0x2c7416a4321801a 0xa3c10883108743 0xbc08980cb0652) (w 0x1ecc3db862b0066 0x1a5a108c00d0016 0x844019802f008e 0xc84194828f0f5a)))) (q (q (q (w 0x3400587b30f6e 0x1f4c3a387ca8423 0x1ec417680b5062e 0x1ecc03d80790f4e) (w 0x37ac3e3800d0016 0x1eec3d687950b86 0x273c072802508a6 0x84407287450422)) (q (w 0xc4171811a804b 0x2e32190c211005e 0xb5415b861514e2 0xd401983210f2a) (w 0x273c32882628643 0x1d3c3ca42638422 0xc941948305052e 0xc840be82630f32))) (q (q (w 0x3400587b30422 0x343c4821101c2 0x1b3c10842638016 0x20ac3d98109194e) (w 0x98c3e980250f52 0x96005800d0f12 0x1f0c0fa832d0f8d 0x1eb401a803319d2)) (q (w 0x66c08d82e30f2a 0x312c0178031004a 0x1ecc01b878d0f12 0xce006800b0f0a) (w 0xcc01b840d088d 0xce006800b0f66 0x111427286950fad 0x1e8401b878d08ae))))) (q (q (q (q (w 0xc420680330f76 0x2bb2019c025006a 0x18fc32587d31b06 0xbec264868f063a) (w 0x4bc01a8031088a 0x38ec31387d70016 0xcc4f6844f07fe 0x94038807b00f2)) (q (w 0x1e410a89ec8237 0x2c3c4807100f6 0x1eec4978ca7001a 0x1e2208dc0330236) (w 0x1174072811d0336 0xcc4f6811b0f1a 0xbc00680310016 0x9403d807900e2))) (q (q (w 0xbe24987c8804b 0x94000804b0f09 0x232019c00d0016 0x1e3401287cf05d2) (w 0x10c2019c7b30066 0x2c373407181ca 0x15141b24079801a 0x2362a285ea80f7)) (q (w 0x105208dc5e10829 0x157420a412f8aae 0x98e2ac84148423 0x1052174c55b0829) (w 0x15140f942fb8ac2 0xc86310841483e7 0x1052196c6290829 0x176c20a43658c4a)))) (q (q (q (w 0x13be2f28414888f 0x10520f6c1ed0829 0x271c20a41ef83de 0x155e56e84148a8f) (w 0x10522accb7b0829 0x1d1c20a455b9a96 0x15866aa84148abb 0x10522edcd410829)) (q (w 0x240c20a45e195ca 0x9f62a2827c8bcb 0x2c022f5ce710829 0x45420a46218a8a) (w 0x28e0518414822b 0x1052312cc750829 0x15145e3440f881e 0x18a64c784148a8b))) (q (q (w 0x105234acaf50829 0x109420a459f8b3e 0x10562258414884b 0xa1a225c0250f9d) (w 0x3400587b30002 0x112c173844b004a 0x2c00680790fca 0x1e14359801480f3)) (q (w 0x1e4143c7b30002 0x34005844b004a 0xc42288b9a80f3 0xa1a018c44b006a) (w 0x112c012800d0016 0x36cc4c987e4850f 0xd43c2893f0aae 0xc43d2877f0896)))))))) (q (q (q (q (q (q (w 0x3400a828700f2 0x43d940158016 0x2c0068025002a 0x56006800b0ed2) (w 0x7dc006800b0065 0x5dc224400b802a 0x1ea404788a2801b 0x2c3d98015806e)) (q (w 0x1174589857c804b 0xe74444403189e6 0xce00580370f52 0x56019800b0029) (w 0xe741c8839b0b95 0x123456440338016 0x1ea44518033006b 0xdc047800b006e))) (q (q (w 0x36228800c8067 0x1ea41ce88890049 0x2c0198809006e 0xe740188688804b) (w 0x1a1c4e783910736 0xc600580250fca 0x1e244668e951145 0xce005840d073a)) (q (w 0x1e601287e50cca 0x3742047c56b1d59 0x2c0414177839a 0xa1e0058a228107) (w 0x28fa224c00b0ee9 0x2c505444b8016 0x1a260058a108b97 0x22b21c8c00b0721)))) (q (q (q (w 0x2c19d46978016 0xe76005839c8677 0xcda1cdc00b0735 0x2c66643378016) (w 0xaa600582a88d9f 0x3a3a36fc00b1ae1 0x2c45146e78016 0x159e00585668df3)) (q (w 0x3b2150c00b0541 0x2c5b140ed8016 0x64e00581928dfb 0x55a212c00b0849) (w 0x2c0a241578016 0x12ec2548bbc8017 0xffc196861c828b 0x8c405381388e0b))) (q (q (w 0x8dc0f5400f801e 0x39432641eb8592 0x19360eb82fa846f 0x5e4225827f062d) (w 0x1a8c35085f90156 0x111c2c6427f8236 0x94429c470d8ca6 0x383425488a88e23)) (q (w 0x24b45428d9f0cfe 0xba238cc9271256 0x17340eb87238a9a 0x216463882e106b2) (w 0xd9c1af472781ea 0xdc4838815042a 0xd7e75c888f0fe2 0x1cde1af8a83106d))))) (q (q (q (q (w 0xbac01b8399120d 0x18ac1af87630fe2 0x1a821ccc73710e6 0xe6440a47378236) (w 0x194413a89268733 0x24ac1cc8855139e 0xe641af89e68733 0x39c5ee81128e77)) (q (w 0x11c483873b0196 0x234c1cc87f1006e 0xe66447835f106e 0x241a39dc1f70095) (w 0x24ac4bf80370e32 0x24a44478001153e 0xebc3f847198732 0x4495892d0e32))) (q (q (w 0xe661cc8929111e 0xebe5e0859f1c95 0x3a38cc0471695 0x1a8a3a3c321133a) (w 0x19c23abc3650236 0x290444747638616 0xa5c19183990cca 0x20dc3b4c88f10aa)) (q (w 0xeee15c83ba8ee7 0x386c3b982e31d95 0x1dd62e682fa8ee7 0x2023bec1ed0d29) (w 0x223c1cc86650ed2 0x248a3b4c7730fe2 0x1da44968a1712e6 0x223c42a83990616)))) (q (q (q (w 0x2b4143814e8ed3 0xaac1528082815b 0x7743a083b2854b 0x2a3406685c483bb) (w 0xa5457b42ab96e2 0x2d21d9c323064a 0x223c1cc88e9115e 0x29c76b8ad08733)) (q (w 0x1da41cc8873102a 0x241c44780370fe2 0x17162298cd28733 0x283c534836b17a1) (w 0x2f7454688d286d7 0x39407387f1111e 0x32c1cc835f106e 0x286c6d7435f875a))) (q (q (w 0x332425d84a90842 0x140a1ccc93f169a 0x18ca1d6c3dd0932 0xf442a7437d86fa) (w 0xdc47043dd879a 0x18ce30483dc8843 0x159453e4769886e 0x221a3b9c3cd0796)) (q (w 0x1e0e480877f8002 0x323a3c6c8f90d6a 0x1e363c6835f092e 0x1d7a210c4210fd1) (w 0x23823c8c0130022 0x1a2c480479585e2 0xf3c1e8863d0ca2 0x1e761e0896a8f33)))))) (q (q (q (q (w 0xd7a35ac6b506bd 0x116c1af46bb8d76 0x115622a835e88b7 0xd7a35ec6bd06bd) (w 0x12c41af446188c2 0x117622e835e8963 0xd7a35fc6bf06bd 0x12e41af45058a0a)) (q (w 0x6760ce835e8973 0xd7a0cdc19b06bd 0x1adc1af44b38966 0x12d625a835e8d6f) (w 0xd7a25bc4b706bd 0xf9c1af44af895e 0x1396272835e87cf 0xd7a271c4e306bd))) (q (q (w 0x141c1af44e789ce 0xfb61f6835e8a0f 0xd7a284c50906bd 0x14341af445788ae) (w 0x113e227835e8a1b 0xd7a285c50b06bd 0x12941af44a38946 0x129e253835e894b)) (q (w 0xd7a270c4e106bd 0x6541af4197832e 0x67e0cf835e832b 0xd7a28cc51906bd) (w 0x144c1af450f8a1e 0x145628a835e8a27 0x13b21afc51706bd 0x13cc1f744ed89e6)))) (q (q (q (w 0x145e27986c687df 0x11a2362c4f30d89 0x13cc261446989e6 0x131627984c48987) (w 0x69a263c4f3098d 0x13cc23541a789e6 0x13ce27986c088d7 0x3722360c4b11c5d)) (q (w 0x1ae40df46c78956 0x1e861858cb8837f 0x84a0dfc1bf0731 0x96419842138726) (w 0x2060fb80808663 0x6ca1c9c6450c9d 0x12c434041b3860e 0x193e25287908733))) (q (q (w 0x1ac642897911e9 0x19c036837b0706 0x26c437347a3870a 0xa34470832d07fe) (w 0xf2c1b884370686 0x1ac03383cf079a 0xe141c1837b00da 0x1e8c465877f0ade)) (q (w 0x3014302864b10d6 0x1fac435428d85aa 0xa323d1c3d10586 0x23d2146c7a30f32) (w 0x370447a47998b4a 0xf2c2b78a7c8f47 0x7a5879a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523808833),(2,66498742336049359281397801),(4,163421384845592134983488684036),(5,1031441426817589397),(6,616568496435085010471755120786),(7,9224353924389826568355),(8,128657491853459),(9,128657491853475),(10,1139499775965011993),(14,119988322720104708374110214),(18,89070240276505),(19,1026937271796375576),(21,57181517660167),(22,125352446599271),(23,68725584338964),(24,1139499775965519937),(25,959355791340617852),(26,121504424009787),(27,5704785945),(36,9740205143287027277828),(37,1148483880039546905),(38,62870636635070971071570060),(39,101166412513432),(40,11275468937),(41,193141617416327572405648146436),(43,980486293957030770558150131772),(44,837755300987019325),(46,77078319114303442866470937),(50,3800484182881995169835),(55,1116958685332807721),(56,990910679573102745),(57,9335137999113988702364),(59,1139539363417579677),(60,1139527814585925697),(61,1630311),(62,3726571101399275610120),(63,77380587633854030900600916),(64,77078318934157812530946073),(65,11678236816),(69,801709460397195349),(70,1144045712696524903),(71,4464575972336478789668),(79,1349342103609471707718482843711576399025405958),(81,1108016361559580774),(82,77380661420846271945711688),(83,102815948365981),(85,1153054011731837073),(86,75565981135577753012355220),(87,17282012691426659095524608977703845892),(89,16711630906),(90,562992838804512827),(93,274854729018917189512484692007),(94,74356907868128918665101461),(97,14362566807),(99,77380624540873872486146174),(100,2039872),(108,8892362088803448037524),(110,30831076779917153740898320),(118,8707655931994448314525),(120,77380661429815527512277017),(124,71032435525046599641432210),(125,10256777031044749778962),(126,64987511238522682488291475),(127,1148557009375502556),(128,7859042644861767557144),(130,631424986976058851116046663832),(132,563003285440045115),(133,887268507200036900),(138,609122116151856519825827897412),(139,116558769848404),(141,140203907735654),(143,36573991008493446672171013),(148,56630687899673),(150,1148555358363074738),(151,135255903748198),(154,16912474191),(155,12013699136),(156,75565907348601459046580370),(157,486447590608248900),(158,68723839197229),(159,563001636575420442),(160,53328394526740),(161,20771236167982662500072394989102039046),(162,1139542662825353429),(171,633902378359595188225050034320),(172,53332488216599),(174,47830836387860),(176,8523079707),(181,105015844126881),(182,33551713352943919494979625),(183,3959808041),(186,1139543212782493760),(187,36573990994972750305927209),(195,1416267479735343668222032581798070109390184454),(198,8191327264452173946921),(199,1134975283939319909),(200,9445881518900375281886),(201,95668317429913),(202,88521357631584),(203,88521357598816),(205,88521223381088),(206,88521223315552),(207,88520954880096),(209,4464575990481239482406),(210,3579087232899458736148),(211,725166411626971233),(212,139104932995301),(217,309508586273170023444419575814),(218,954846692409614360),(220,6979969092),(221,2576106199980356816372123696152580),(222,11476992167),(223,77380587629366377950388350),(224,3984965149813551734820),(226,17614096554156082120578501895277133830),(229,983104),(234,33551602663466231138893873),(236,309514027140420141267359850546),(238,970576426671518795110937862179),(244,10847144907794660253730),(245,102816082632867),(246,92919941062758),(247,96218475946086),(248,95668787273890),(249,95668787273831),(250,463926292795433001),(262,1153058408234655870),(264,135253219131494),(265,1085496168426414285),(266,14295646365),(268,382851052866838547),(271,1053962173800874068),(272,117110539124780),(274,3837251568591855362053),(279,572025877857574972),(282,97858682560520),(283,120960709206169),(286,4612140935321771122748),(287,72844643613306031269232780),(290,8670965112976415367317),(291,1026915281429946428),(298,837725061732933690),(299,77380587633873824794386552),(300,138550948757565),(303,17614238560734473457059873700251541510),(304,1058448728716058778),(305,135255903486054),(306,1148554810352132309),(308,995408229403304106),(311,38085258972452033805811718),(312,4612154448317998538793),(314,1148557009979580589),(318,97318054715495),(319,77380661420849022000529510),(320,414377899861417989),(322,102262970998904),(323,9224214307852434751632),(324,9445881521099733590183),(326,139096744575055),(336,1126035161068560557),(337,499956736397221924),(338,97318390276254),(339,4612231009511663837225),(340,132503030800542),(341,1393962649985234043363411110830286633930268678),(345,631423777423049934681876611220),(351,140204444623064),(352,481942341511651369),(357,14967054535),(372,130855172620390),(376,116556756066369),(377,140204713017564),(380,1026915284315275301),(381,1108016363505762406),(384,237708971168674583382570696710),(392,136350717378708),(396,17047216314),(397,235228555994759613458237407236),(400,16712130662),(406,16577650790),(408,1135032462906589248),(409,262469585527588075253608267780),(411,13221773458),(412,13355991186),(413,14161297554),(418,8523227183),(421,3615787041520936583203),(423,11953868503918762827780),(424,549493036313698323),(426,94566523797548),(427,15302492357),(430,179226167279687),(431,9445732883617782431840),(432,179227241136199),(433,1753287),(434,17114783846),(435,14295523485),(437,4464575992129567137828),(438,98531918798011668768522248),(439,14295720083),(441,1139543211641249940),(443,16644251768),(446,1153058410315030727),(447,1153060607593128099),(448,101161244467268),(451,1144030863786180673),(452,35737148137504),(454,14942340130748496445506),(455,53331616079897),(456,13758644370),(457,37178011110860853065768980),(459,12349014074),(460,1153060609606721632),(461,14698168466),(462,15771910290),(464,8191322758108935274644),(470,563003284903239712),(471,631418638971776211596485214310),(473,1947304460243947242709170027364358),(475,9445818464106203160752),(476,1153060608667197597),(477,68726054076475),(484,68723839180841),(489,139104060407995),(490,16711360576),(491,12550627475),(492,68723839295536),(494,57181517660239),(495,68726725288027),(497,1513254010118275088),(498,1513262256791060496),(499,132505178579040),(500,563017030409355309),(502,132505178087520),(503,114912656490593),(508,1393940871913751135490910928358373325824638980),(510,14647120165776485146642),(516,117110538960920),(517,7858997591267468615704),(519,1107955335509622843),(520,4300331398031409449139686190055465),(522,77380661353268634411352166),(526,9335106465120168116248),(527,4612154448318535573549),(528,116558433738817),(530,9224362947534483267686),(531,4686036000755170156604),(537,6899816456628497383448),(543,4686036000755170156603),(544,10872922176),(546,999917878962077846),(547,132507192090726),(548,132503030833310),(549,140200551866512),(551,119311441764448),(554,136903762042976),(555,119311441272928),(557,136903762026592),(558,119311307055200),(559,8412688192240398573716),(560,136903761535072),(561,1153058410315047125),(562,68726658211932),(564,1117012018962038881),(565,1117012018827821153),(570,1148557009375559900),(574,136903493304473),(576,9224444023324234211503),(580,1139539363417989184),(591,1130529414847176891),(593,121510733455456),(594,139103053766752),(595,121510732996704),(599,121510330736736),(600,139103053717600),(601,121510330343520),(602,139103053652064),(603,121509793472608),(604,139103053258848),(609,9298154428528259072097),(610,8154442781860312612961),(611,9298154428527721807969),(615,16107593874),(619,68725584339012),(621,12913153249393756520478),(622,8744783628765450772628),(623,12913288357382577635358),(624,122610245099616),(625,140202699612256),(626,140202699579488),(627,140202699120736),(630,1004422578033639521),(631,140203773485158),(632,1360487031358234737061271220115465368170971140),(633,1157564759124410465),(642,122610379333728),(643,122610379268192),(644,121510599204960),(645,121510598811744),(646,141301808111712),(647,9445732885817342951520),(648,8744783632613942902932),(649,9445732885817342558304),(650,9445732885816805687392),(651,1157563659344281697),(652,9445723876418527690848),(656,139104127500332),(657,16711491747),(658,544757697216880305390003650601),(659,8043699253277296402579),(671,125908377247917),(674,7895909081719306002457),(675,140754200232038),(677,9224425999028509573298),(680,4686026994657910317094),(683,140203907399782),(684,136905170927718),(685,9445881521099397914726),(686,1148557009375182950),(687,1040463),(688,1108018015256232038),(691,8117540287063797285021),(701,563003285440004155),(702,8634067138275356352716),(703,1139541012482883628),(708,140204713124060),(709,57731139051584),(719,1148547111690059878),(720,436884901942632473),(737,544992185599729705),(738,1026938926835900564),(741,12819243169),(746,1648386740300103782),(747,563003284097818649),(748,1648386740300103726),(749,140754199847014),(752,842268249416818790),(754,1085496715363328102),(755,31435650392684366317953041),(756,136349978460201),(757,140203907530854),(760,9933307968),(761,463922444504809545),(762,8707917164964172300388),(784,136346489118761),(786,891782552053538841),(788,77078245494001027983794278),(790,86319783477289),(791,36574027762346912140042265),(793,57181517537359),(804,1134991223099465768),(806,1108016363505238055),(807,9335106465119563677775),(821,125352446599209),(828,123616244075262640916799494),(829,139105067008126),(836,999917878962176150),(842,140203907137638),(843,121510733242538),(851,1153061708313116862),(852,8191210140627843104791),(856,1148550407003455590),(858,141304358969440),(859,141304358903904),(861,141304224751712),(862,141304224686176),(863,141303956250720),(864,139103052759124),(865,9298122851646504771609),(866,1157564758855909473),(867,999919528095211677),(868,10219793473103403728900),(869,14352044320389790793794),(870,14499438098204019703812),(871,118761551495316),(872,1058443780578132131),(873,14647012050793696116740),(874,14794586003383372529668),(875,14794766178158820032578),(876,14610172612439680614406),(877,89070979162196),(878,15089787958356128956422),(879,990910679573217442),(881,3252489),(882,1139548160047816861),(883,9224480039473044013205),(884,137455464046739),(885,14351918195407746891782),(886,14462598659850004201478),(887,1416263395516071695166875080784786096824303620),(888,14794640053176776130566),(889,15052948535398095282194),(890,3763523139640452431888),(891,572010485164548127),(892,990909026882715794),(893,3252501),(894,972895731105914939),(896,3252503),(898,1126018118638256230),(899,3219739),(900,1966228),(902,9335137998565373460582),(903,237708063293524588112805756934),(904,31435797858561560926330916),(905,549500184615862322),(907,3252517),(908,3726571092053426774041),(909,3350821),(910,3252519),(911,3350823),(912,3219755),(913,8781541983078880698407),(915,8523538457),(916,193133457167108237248782532614),(917,140204577882170),(918,3350833),(919,12349308986),(920,3219773),(923,77380661420849022000414822),(924,3350845),(925,1148510821765619737),(926,262472305979671137239970709570),(927,3252549),(929,3252551),(930,11342651540),(931,619045283134116394514420883558),(932,33551602663466231138893870),(933,14610298737421724516418),(934,53328394526728),(935,11342651450),(936,15053020595190753755202),(939,9445881521099398168678),(941,3219805),(942,14499618272979467206722),(943,10872832079),(945,563017030878896173),(948,3837386689776091521094),(952,94568872820780),(953,463926292661264457),(954,1107994371125272678),(955,454916894383251476),(956,1286291),(958,1148550407473356902),(959,8523808847),(961,17046634575),(962,139648849559678),(963,1393938149156030701489274671420268841783050244),(964,10872914066),(966,1157493831764713551),(968,128657491853391),(970,116556756017217),(972,139104127639631),(974,15369740493),(976,4612122903328390979609),(977,9445872513899338301519),(978,544991085953933385),(980,116559105376340),(983,27490341003283),(985,10872832064),(988,9224480051020600803506),(994,66498963701488990584733843),(1010,89070643593240),(1013,8523726907),(1028,138549337931900),(1031,128657491853468),(1048,10469457941),(1053,8412706206641659478157),(1063,76171514105143635567362132),(1085,12483231802),(1089,8043699253277296517184),(1092,139103926198485),(1103,139104127500388),(1106,9335178522164785946787),(1109,102262635159577),(1112,990909029164671124),(1114,563009333559468092),(1124,2576175533691123951939647688900653),(1126,128657693253756),(1131,77380587638373576601141332),(1137,53332622811168),(1143,1148557009375428781),(1145,11342684313),(1147,9335052420825262547101),(1151,98417834737708),(1175,5838954521),(1180,9335137999115062558876),(1181,9445872508950931505176),(1183,16712130686),(1192,6510272543),(1193,139105066270805),(1195,1144051206965936168),(1196,811046),(1197,60480119693353),(1198,7822261755501461258324),(1200,71333670855769177309012108),(1201,9076798002144061595846),(1202,5838880799),(1206,563017030878896187),(1207,68726725025851),(1210,2150158270771006118228631549427716),(1211,9150418323259165704328),(1212,16980517093),(1214,12819316881),(1215,140754468954238),(1216,193138594917351635189179219972),(1217,140754199847038),(1218,486445391383207977),(1220,68724309073965),(1221,828759099802067089),(1224,9445818464105129156753),(1225,1153058410315030681),(1226,53330676514841),(1228,140754603155640),(1229,16175112365),(1231,108307600261140),(1233,14295572633),(1236,130306959974460),(1237,5838880793),(1238,1139548160517644445),(1239,10403119255),(1241,68723839295520),(1242,563003286044188704),(1243,14161477780),(1244,14295695507),(1247,136905708183705),(1248,140754603188460),(1256,2150158270771006118235229424582662),(1257,1507491),(1260,1335444),(1261,11342651456),(1263,101715094208552),(1265,101715093749800),(1267,92369178493049),(1268,102265454215226),(1272,1532088),(1273,12550742169),(1274,139102986076269),(1275,1153060609606852781),(1276,97318120980524),(1277,12349284499),(1278,3320801259330159706135),(1282,139650325790778),(1283,990912329042010260),(1286,68726724976685),(1287,544992186539212836),(1289,68725651243067),(1290,72846230195399012867645501),(1291,572025878931275821),(1292,117109935120537),(1294,1153061709319864540),(1295,633901773896604304574244364498),(1298,1062952328209211555),(1300,69827377856572),(1301,887266306096152584),(1302,117110337847453),(1304,59380608049219),(1305,69827176439895),(1306,88860733674070117867438120),(1307,1139529467410686109),(1309,12550865044),(1315,67074236309530),(1317,274854729019137883487955435547),(1319,1157564206682996820),(1320,8523595827),(1321,571990141984718890),(1322,468414498119122961),(1323,51682885672982),(1325,499958389490360388),(1326,4362215433),(1327,544994935452770340),(1329,10805059644),(1330,1139531116543770772),(1335,409607),(1336,6912622633),(1337,554002134774620196),(1338,37782916828106975730958372),(1339,1143983577336324105),(1340,3984965149814021595204),(1343,1062962223813861533),(1344,3837377677628094578708),(1345,35738087694377),(1346,141304223744096),(1348,16980418765),(1349,1153060609002528941),(1350,328785314934104084),(1351,8449171795641484419092),(1352,454914145604149268),(1354,3837377677627759034388),(1356,752158315597078564),(1360,3726571092053158297625),(1361,1157564759191527550),(1362,6912696361),(1363,20771155050723648655206415467477835782),(1364,50583374045204),(1366,1139523417479159965),(1367,139652272136318),(1368,139105066459262),(1370,463926292795432998),(1372,139105066909852),(1374,193138595101796555179694358532),(1377,972894630655230105),(1378,1728660),(1379,118761551593620),(1381,9335137998013805756587),(1382,3837377684775725506565),(1383,116559575195732),(1384,1532052),(1385,139647909871674),(1386,117110337716380),(1388,9445872512250876231885),(1392,8523849822),(1393,53332421566534),(1395,136903493476536),(1397,16711852185),(1400,69827377725500),(1404,47834460635158),(1405,67626139820100),(1406,563000536661000252),(1409,92362869407784),(1413,17047117950),(1414,50583374045252),(1415,47152018080079915230937104),(1416,463042169349179571497212215443),(1419,130300517498972),(1420,132506520682669),(1421,756671264898981928),(1423,29319919527919614859747397),(1424,122602056810576),(1425,31435797966661147397750805),(1426,53332488495121),(1427,69827377856604),(1428,1058450378587521197),(1430,1126004372998037667),(1431,16711360660),(1432,563017030879158357),(1433,1085496714625130659),(1434,3726625148994528288776),(1437,563000536660934676),(1438,483350),(1439,1139548709266817108),(1444,1130524467246309524),(1448,35738154803241),(1449,37480722275692617059024940),(1450,1876180),(1453,837755296960454701),(1454,837764099160416317),(1455,2576128492272047016320048250077190),(1459,1117021365079736440),(1460,1783474932475453458),(1463,71335257415371104779002013),(1464,382828510462550021),(1465,9335047891933377831061),(1468,1139548708125474840),(1470,1507475),(1473,137455463973027),(1475,53330676416537),(1476,120960776315028),(1481,140754468700286),(1482,1139547611433148600),(1484,1139541011611189272),(1486,1384601),(1487,1237051),(1490,16912646268),(1493,237713202408993702686436294662),(1494,1507349),(1495,50583239335955),(1496,128657491853376),(1498,1153060607592235052),(1499,2056340),(1500,999917878962077719),(1501,9445872513900143747292),(1502,131957100593356),(1503,46730989215763),(1504,140202431144114),(1505,436871705521192977),(1506,2576128492272046993798200480104454),(1508,1153060609002799277),(1509,140754468700379),(1512,56631627399209),(1515,123314344747336099095494722),(1516,463926292661215268),(1517,69825498636347),(1519,262470492148165809933201719312),(1520,250093812170447533423001124868),(1524,139103993372892),(1525,53332421550100),(1526,436884902009765913),(1529,1053962173263708200),(1531,1212563),(1532,3726571101399275610137),(1533,970583378695953346030236467206),(1535,69825498406943),(1537,140754200232062),(1540,69822948040727),(1543,35736879570961),(1545,7449493551),(1547,1139548160047939757),(1548,141304223744064),(1549,35738154819625),(1550,141304223498319),(1552,797228950245154852),(1555,105784551419031454325391380),(1556,8449279890830245142589),(1558,5192928283521803164900276073914438),(1559,141304359002208),(1562,436899747496984607),(1563,17046863998),(1565,128657491853384),(1566,12483289155),(1567,3837251552646923583513),(1570,4501505512371600637978),(1571,14295720089),(1575,468400752277372933),(1576,67074169061402),(1578,563017030409297997),(1580,486445941138989091),(1583,139104127500352),(1584,139105066909760),(1585,1769950940862922756),(1586,1135035763589218428),(1587,269902968788186869195566759980),(1588,3959676953),(1589,1085498367919128657),(1590,38387305919409498479984711),(1595,2150175607069896720337866078683142),(1598,8052374124126931631161220175904774),(1600,138549807513624),(1602,564532698138107373520033136656),(1604,136350717378624),(1605,69827176439899),(1606,6174711875),(1615,628911625031406149845175746576),(1616,128654404575399),(1617,132502761799744),(1618,1126004372997906579),(1622,468430989316923400),(1625,4095659126705032437833),(1626,3837377677625946873861),(1627,1769950938916765700),(1629,67076786634771),(1630,67076786659347),(1631,572025878663045180),(1634,53330676514847),(1635,9445872493555486244908),(1636,9445872508951536042110),(1639,1026939476592181396),(1644,1135039056016220225),(1647,959355791273533464),(1648,140754468831467),(1650,140754468692181),(1651,486445391383535689),(1653,4058752127208774099017),(1655,463922444504834121),(1657,11342676121),(1658,102816686514200),(1659,990910679707459780),(1660,4464566979983315640356),(1663,4612172464368527310916),(1667,2150185509078721673959301611405318),(1669,436884902009708561),(1670,68725987041340),(1671,140204444623032),(1672,140204444623017),(1677,463918596079820825),(1680,8523849838),(1683,6912548886),(1684,1085497816955330684),(1688,463918595274227737),(1689,4990007617582793113798049062600742),(1690,14462814860124271362078),(1691,866596112242180292797012377630),(1693,32644834507279763174400009),(1694,68726657876013),(1695,1121517267924459668),(1697,9445818464107209531561),(1698,4612172457770383605820),(1700,53332622319625),(1705,1085480221749354653),(1707,1139548160853123229),(1708,486445941139071012),(1709,3984965149813551693844),(1710,68726658211900),(1711,563009333223923732),(1712,15053110669932885622814),(1713,105015307264163),(1715,9224362949179656364115),(1716,9335169526511678734456),(1719,140204713124024),(1726,572025878931316781),(1731,101163458895933),(1732,69827176489007),(1733,12013682752),(1734,1212480),(1738,1153061708313092311),(1739,69827377872990),(1740,69825498636358),(1742,8117409651884117090444),(1743,140204713058524),(1745,1153060609606901989),(1746,9445872508948716953684),(1750,139650325954686),(1752,1153061709319676061),(1753,463918595274252313),(1754,1153060609606901933),(1756,16175161573),(1757,193140711459882176623574925321),(1760,9445872513900143747284),(1762,68725584339004),(1763,3837359656632313913361),(1768,4464598510128509558820),(1770,69825901346857),(1773,391853302507372569),(1774,172884213632034432662837222096924932440070),(1775,563005485268705340),(1776,14295720093),(1777,1153060609606951147),(1779,986392784549593245),(1782,436871705521209361),(1783,120960574849172),(1785,563003285440069652),(1786,9335038892430503157900),(1788,4464598510128509558804),(1790,8707655931443618734229),(1791,1153054011731583152),(1793,1507481),(1795,3837377677625947004933),(1796,1157562008733728868),(1797,1157561452132761696),(1798,140754468946125),(1799,140204713124045),(1800,136903761911961),(1801,131956697014313),(1802,8523096095),(1810,10256772556582583205911),(1811,76473192162263870943240276),(1812,16845365358),(1813,483366),(1817,11878801468),(1818,1153060607123234942),(1823,2550341651),(1825,4612154448320548937796),(1829,1053968221517553861),(1831,1053962173935091798),(1833,1126035161202704531),(1834,9372085528807870210174),(1837,3837341646082565283910),(1838,14462634679850527547410),(1841,102815948316756),(1844,116558500888616),(1849,1053967671761666148),(1850,116560783319124),(1851,1053962173263577112),(1852,1139528917520195737),(1853,1026939476591968404),(1854,9150670558377631498360),(1855,9150670558376892497964),(1856,9335183035107242082328),(1857,1148522371134759059),(1859,140204578537635),(1860,98531291680774055216578568),(1862,7822198678715110162497),(1864,563003284097703961),(1865,76473191901026502099288212),(1867,594282856345897863053374226580),(1868,141303419363557),(1869,51133398310982),(1870,9335178533710396555421),(1871,101165942669465),(1874,15302434957),(1875,12349317204),(1876,14295441466),(1877,9933094970),(1882,14361993223),(1883,4464612024227000295492),(1886,8412706197842211086484),(1888,85768819892295),(1890,1270061829732941851),(1895,4464440855001540362265),(1896,4686036011752366809148),(1897,8523595835),(1901,47833453600787),(1902,1765480330611736622),(1903,1139543208688459916),(1906,88515048603696),(1907,1139539363417522260),(1909,9335115469570643828884),(1912,76473450488741795987030100),(1916,2023572),(1917,9932636218),(1920,9372085528807870136446),(1921,1153058410315055257),(1922,139650326012030),(1925,139649319379070),(1926,139654688088190),(1927,1026915278745280556),(1929,15302287460),(1931,1769950939990507524),(1932,53330676391953),(1934,172881056776391677436787119654297764478982),(1935,8523620443),(1938,139104731414715),(1942,727947130590235460932083179554),(1944,1139547611096875032),(1945,9335106465116410019864),(1949,7),(1956,1139539363417530432),(1963,36573990994972750305894436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3448086510f45 0x232c47087a5190a 0x1b41bd838300d6 0x23d23d1c38500ce) (w 0x24043d187a78d5e 0x1e9c48047a3851a 0x1e643c847a7851a 0x383433f86810952)) (q (w 0x240432887a30f4e 0x18a42f54799851a 0x23d4314c3650ca2 0x1fa2146c28d1202) (w 0x23e23d1c887006e 0x17ca146c28d0f32 0x18ce2b483cf0c66 0x1e9e146879991ca))) (q (q (w 0x1da61e783cd0ed1 0x232a3d3c7a71195 0x23e22b2c8ed0aca 0x159447a87a70352) (w 0x146c1ee41a9851a 0x23940d487688acb 0x180c1ee41a9851a 0x15b446547a7851a)) (q (w 0x3fc47a47ad851a 0x146c480848d190a 0xf2c1ee868b09fa 0x1ac03383cf07a2) (w 0xe141c1837b00da 0x20bc14687ad0f4e 0x1fa4479880c87bb 0xe3e44383dd071e)))) (q (q (q (w 0xf761c784b50c9d 0x6a422b844f0841 0x3322210c887071e 0x23843b98c850f2a) (w 0xdec036806b00ce 0xa3444383850706 0xe3c47a8c1d1196 0x10ac07281a080cf)) (q (w 0x5a403383ff146e 0x143c054807b088a 0x10840d4828d0a26 0xdc2033c38f183a) (w 0x232c2b483cd0796 0x10841468cf7067a 0x139448087950352 0xe3c44381a900ce))) (q (q (w 0x189c272819080cf 0xf743ca890100d7 0x23d460e80670962 0x19e443838f0352) (w 0x23e400086bb1805 0xe3c443842100ce 0x144c054850e80cf 0x1e44162859e80db)) (q (w 0x37c25784a30ebe 0x2a619e842d0852 0x19c2ab81351201 0x232c1b181698c66) (w 0x116c22788f911ca 0x2a448041a991ea 0x10dc09a837107e2 0x19c1e783cd0796))))) (q (q (q (q (w 0xf9c257850e8153 0xdee2b18564851b 0xe0e47c877f1805 0x39407381670341) (w 0x144c215806d0916 0x1b632d84010946 0x6441b286270f31 0x157c480806d0f22)) (q (w 0x23d40d48383051a 0x15a42aa406d9196 0x13c3af81d703da 0xf3436780e501be) (w 0x392c58c404f87a2 0x4d448084e301e2 0x1b417188870fd2 0x3c66dc81f700ce))) (q (q (w 0x113c165816911c9 0x4d4078804e826b 0x1da42ab404f80da 0x240427288e506c6) (w 0x13c41785750abe 0x116c1c1404f80da 0x232c02780f191f2 0xdec054404f91ea)) (q (w 0x239402788ed1196 0x4d607a843c8153 0x2394054845d0fd2 0x2402054c3cf079a) (w 0x1b405484e50abe 0x2a62b788ca80db 0x3c402788ed00da 0x240435b88f4809f)))) (q (q (q (w 0xeba027c04f0abe 0xb143af406d87fe 0x1b42f540f1858e 0xdc4465856911ea) (w 0x232c2af890101e2 0x3c61e683cb067a 0xfc41ff843711c9 0x123440680e7085e)) (q (w 0xf3c1e683cb09fa 0x3c42a0404f809e 0x13c19e81b881e3 0x13e07888ed0152) (w 0x114447a82bf0f05 0x23e2054c04f11f2 0x4d2078c04f137e 0x23943f483cf079a))) (q (q (w 0x24fa054c0a901e2 0x13c47c80a90efe 0x238417387a2809f 0x365c49f40a9809e) (w 0x23f41e783d10c6a 0x23f2054c0a900ce 0x13c47080670f1a 0x2d52033c0a90c56)) (q (w 0x1e9447040a9809e 0x23b403388f9009e 0x357a027c8cb0152 0xdc4234067975a) (w 0xae417740a98fba 0x1a0c3fd83070c8a 0x29fc10b814b1d0e 0x6d43fe826704da)))))) (q (q (q (q (q (w 0x1f9405387df081a 0x3c6070803701b6 0xad404186b30ab5 0x3a1c0e1827d03de) (w 0x4d612e805b00aa 0xc1c15c821705dd 0x4d413541698c8a 0x10340da87fd02d2)) (q (w 0x4d601b80a70fbe 0x19443568b730d01 0x6d43fe81350ff6 0xdc3f282c5081a) (w 0x4d607880db01c2 0x1914195817d0821 0x1f9405387df060e 0x1f6c078828f01b6))) (q (q (w 0xdc070840d0ff2 0x6465b982f282d3 0x6443fd813502d1 0x1f9420681b50ffa) (w 0x4d601b80e101b6 0x3c409a82ad0fed 0x1f7a078c0e1006e 0x36c3f280a712de)) (q (w 0x3c42c780e1006e 0x2dcc47787f681e3 0x1f943fe80f10ff6 0x36c2068037036a) (w 0x1a0a078c0e10152 0x225455685b718c2 0x36c3d98b7313f2 0x4d607080f10152)))) (q (q (q (w 0x1dac38e8f2d0eb9 0x3b4c13c8c270eda 0x31a471589ab0fd6 0x13c15c8b270936) (w 0x6462b18ca282d3 0x356c1a880230011 0x1df40c8851b14be 0x7dc0d588810f3e)) (q (w 0x218c3228523112e 0x6464cd8891014e 0x64444d8b3102d1 0x2ccc6a98bb108da) (w 0x6ac44089f9112a 0x218c44c864503ee 0x1ecc0658135014e 0x3c43f080a901b6))) (q (q (w 0x6941c9413581c2 0x2aa420d852b0c1e 0x224402782b907e6 0x218c44080cb0a7a) (w 0x2a406d87b3014e 0x163c07080f10fc2 0x5a6078888d026a 0x13ac18c8b9f02f5)) (q (w 0x15411580831782 0x37f413682670292 0x27e444a8b3316de 0x1ecc0538863058a) (w 0x4d42c7816901b6 0x4d607880e10152 0x4d441380c90bd1 0xb640d140f181e2))))) (q (q (q (q (w 0x4c01841358c16 0x15020b4cbb10022 0x194c0088013066e 0x2af20bdca890caa) (w 0x13c36c4191809e 0x68e027874a8343 0x1bb20d2c04f0dd5 0x13c37841a9809e)) (q (w 0x7b602786dc8373 0x1d720f7c04f0ea1 0x13c36b425d809e 0xa3602786ca84fb) (w 0x1cf215ac04f0719 0x13c63342cb809e 0xbbe02789d085b3 0x14a199c04f0665))) (q (q (w 0x13c4c04053809e 0xe0e0278bfa86f7 0x341a1c2c04f17ad 0x13c6ee438d809e) (w 0xe4e027870e871f 0x2f821d7c04f0cf1 0x13c55343cb809e 0x97e027825e879b)) (q (w 0x2eaa1e7c04f0e51 0x13c6dd43d1809e 0x2be02780ae87bb 0x2322180c04f0601) (w 0x13c0a14411809e 0x106e02789748287 0x712210c04f0f0d 0x13c0d941c5809e)))) (q (q (q (w 0x10f60278bde8367 0xfe20ecc04f03b1 0x13c05a43f9809e 0x27e027809e816b) (w 0xaaa0c3c04f030d 0x13c1d942ab809e 0x13e02780568767 0x300a02bc6d30341)) (q (w 0x1184781444588b6 0x29c2938024895f 0x91612286da89d7 0x8ce11985ad04cd) (w 0x68a287c0e513b1 0x1cda293c34f0e7e 0x166433b455f86ca 0x167e23086388acb))) (q (q (w 0x19fc70685a51e01 0xdc60c89530d02 0x39c18845e9928a 0x17a448981f70206) (w 0x193e252821e8c67 0x19e60bd86bd1b81 0x19e44888a15084d 0x12d40b44679914e)) (q (w 0x1b045e4468b894a 0x233c023807d10a2 0x222c33c89090d7a 0x12dc25384ea80fb) (w 0x198409980ac89d7 0xf1c6ce8336815b 0x87c1f385b900b6 0x29c36d84eb015a))))))) (q (q (q (q (q (q (w 0x21bc2f288110586 0x24441e4843f10a2 0x6d444588a700fa 0x19e4013407d9116) (w 0x1f6445807d0206 0xb621e3c6c10d01 0x1ea221fc3b10af2 0xb0c36d80ad0f8a)) (q (w 0x11541b144eb814e 0x1aee15485fe8cf3 0x1a92273c4e70d3e 0x6ca34fc62709ca) (w 0x6ce1ec83250122 0x1b2e2dc85a7043d 0x17e2367cda51021 0x20c10f85df0b4a))) (q (q (w 0xf1a36bc3e707da 0x3d448246d9985e 0x6242458405021a 0x194436c8699114a) (w 0x2dcc1bf87ed0632 0x45c06580e10db6 0x398c43783071222 0x544260821e822f)) (q (w 0x18ac4bb437f9bea 0x17c04e8099080b 0xf4c16780e1078a 0x8ec65080771d26) (w 0x195c16183030506 0xc14437830b1222 0xb5202fc11710a2 0x17c03bc2390db6)))) (q (q (q (w 0x244432b82c30606 0x2144182886f0616 0x26c143405f822e 0xc2c488865700be) (w 0x2144182886f0586 0x1dc181405f822e 0x328420282ce80ef 0x172c0c980a100ee)) (q (w 0x54203bc30300ea 0x1dc0a6837f048a 0x45c428830b1222 0x2574428407780be) (w 0x38342d2864e8133 0x2434527867f0d02 0x1dc1438df48137 0x4cc6f3866100be))) (q (q (w 0x1de2da8ef080bf 0x244204ec17b1775 0x286488868111ae 0x20420c9ce830f51) (w 0x1324570423989d6 0x195403f8810848b 0xa0e4b6888a80ff 0x87a143ce8d1115)) (q (w 0x24442e085ad00fe 0x2cfc342407f850e 0x1fe03f82878cfe 0x1fc48886450505) (w 0x110a03fce7510de 0x2d4445428389ca 0xb3e73a886f114e 0x244403f858f050d))))) (q (q (q (q (w 0x2b3c3f6407f859e 0xfe463b85f2850f 0x2fe446742cf8a36 0x344441987ed1212) (w 0x403f88511226 0xdfe315890d1116 0xdfc1e2c2e71a1d 0x18ac44580011226)) (q (w 0xd1c29a437f921a 0x4a414343f983a2 0x101648481f51066 0x19946be80811225) (w 0x1684345408190a2 0x195c4bf865310de 0x11fc5dc81108983 0x26c03b846b0312))) (q (q (w 0x23a2d0c7ed0cfe 0x2144734808f839a 0x24241bf890f00fe 0x163c69d85028c9f) (w 0x168404d867f0312 0x244405084c1091a 0x20cc32787ed0102 0x243403f8851011e)) (q (w 0x243c48485630a36 0x1014482807b06fe 0x21ba040c8cf1116 0x26a202c3050d9e) (w 0x10145f6807d12fe 0x243403f8851052e 0x140a03ec9110102 0x1f444544c1887a)))) (q (q (q (w 0x19fc23f807680fb 0x16863288d9f0abe 0x243448884050649 0x222c0c4807f10a2) (w 0x139c15486d6880b 0x15742af855b09c6 0x1a2c05044e78ca2 0x139c489809b0ca6)) (q (w 0x243403e8833080a 0x243203ec9110102 0x28648880810b42 0x28448980271115) (w 0xa9c419407d80fa 0xc2c50b89088143 0xa9e18582a6880b 0xc4c154898b0105))) (q (q (w 0x19143ab855b10de 0x20cc17186710c7a 0x244c1858599054e 0x1fc428890d080a) (w 0xdfc487888b00fa 0x172040c0811212 0x2043f680a103ee 0x222c18584051226)) (q (w 0xdfc487807d0cca 0x17603f88511212 0x138c2af407d96aa 0x2064bc891080ff) (w 0x20a050c17b0c39 0x15a467542a9833a 0x139e258867c86ff 0x333a2aec2e313f5)))))) (q (q (q (q (q (w 0x97476e45a188ba 0x9e452d826e8c9f 0x2ad42a78a5502c6 0x146c1a18cef15f2) (w 0xdc44d467d86b6 0x1b3e78587fd0d33 0x76236bce351041 0x1ff44638307132a)) (q (w 0x1b5c4a541d98572 0x208236bc91303b2 0x21fc36789131bc2 0x3c2c44d86d70dbb) (w 0x26e46d646d78d9e 0x3b7a375c6cf1226 0x12fc430842f1d4a 0x2084182828f01ce))) (q (q (w 0x1b141ff83250652 0x1ff437582e50312 0x1b3c489889b1e16 0x2a144a586dd0dae) (w 0x2082376c94b0dae 0x1b12378c44f146e 0x1bb4378870f92f2 0xb9436789130dae)) (q (w 0x21fa36bc94b0dd6 0x1ff44108de1125e 0x244c36b89211e16 0x76436e46d78d9e) (w 0x226c36b86cf1e16 0x31e4bf80c683b3 0xdc3fe80e1186d 0x2a62367c0c71832)))) (q (q (q (w 0x21841748297039a 0x15c460c85b70bda 0x1ae44a481d91086 0x10bc08c8ebc8daf) (w 0x186430b867b145a 0xd8c2e186d70d06 0x18cc3fe8e791242 0x244c25f80e711be)) (q (w 0x76442185290d9e 0x31e06386b91292 0x5ec2d789ad1d39 0x1e12063c0c7126e) (w 0x116c1b385670806 0x62478687fc8acf 0x24fc173859e8c67 0x12cc2b3459f8c66))) (q (q (w 0x18cc2cf83871042 0x395434045678c56 0x106a2cfc97f1b6a 0x180c2988acd0692) (w 0x180e2328c590cde 0xf2c0e382bb0695 0x76c16d434b8da6 0x68c20d834b036e)) (q (w 0x6de23286030b2e 0x394a0edc4b11725 0x3c341c34633858e 0x1b3e551894a8cf7) (w 0x205a36bc29d1959 0x274c56a46dd8a7a 0x24e04984fc8dd7 0x21e04380890a01))))) (q (q (q (q (w 0x10dc0eb83590e45 0x294430285cd05b6 0x2262688a330d22 0x1f7a21bc5af0d05) (w 0x1bb63a787d919ea 0x13fa378c4a109fd 0x2c7c06e40938126 0x37604983f3082e)) (q (w 0x1fb2391c7430345 0x18b440247298812 0x1cde39487de8c5b 0x1f7c3ec84330201) (w 0x385404883928203 0xc8c192868d0ba6 0x1e3c4038393884e 0x40c04488050c7e))) (q (q (w 0x9c4cd8cd88867 0xc2c4008c471022 0x40c219880500b2 0x25e440d4433903e) (w 0x40c07280270e7b 0xb5416380308e97 0x2014219874b13b2 0x10cc39387d88867)) (q (w 0x1d2e15d841a8e4f 0xd9c3a7cbf70df1 0x2b43e2475181ce 0xc540cc8b10815b) (w 0x354652844b0626 0xa2c0b540d58cba 0x5ae35086a50896 0x10344a9817b004d)))) (q (q (q (w 0x100c19d428b806e 0x67c0cb80828807 0xffc3138282832f 0x131c2be4283889e) (w 0xe761ce839b0722 0x18ea3abc3ed0a31 0x34d231dc4610d6a 0x129428a475d84ba)) (q (w 0x30bc340475f89c6 0x2e407a83fc8ed3 0x1dce1aa886087fb 0xbc4428477f8d66) (w 0x439d88608f07 0x21746b787728f0f 0x1dfe3bf885c8ee7 0x21741aa893f137d))) (q (q (w 0xd54601478d8fba 0x19542008a1e86ab 0xd5442e47918952 0x2d54787841686ab) (w 0x214442983f3092e 0x2c5c29d478d8f1a 0x217c3c684608a77 0x21743ee835508b2)) (q (w 0x1f7442e82e70ee6 0x11663bf885a86ab 0x1ad4601435586aa 0x1dfe1be85568ee7) (w 0x118e42e862308c5 0x24fc4268db30efd 0x216c423800110c2 0xd54231885310ba)))))))) (q (q (q (q (q (q (q (w 0x1e1c423446390a2 0x118e1aa84631046 0x118a311c2c50ee1 0x11641aa81030152) (w 0x116635b869e86ab 0x7846c485510d21 0x1af41cc41e18ba6 0xec61d8853088c7)) (q (w 0x33da290c52109cd 0x15d461f4551889e 0x1e1e0bd86808d3f 0x1e3642480b5108d) (w 0x183c06882bb0d91 0x842958669197a 0x32f421044138826 0x14c456686670a57))) (q (q (w 0x1eba364c49b0a36 0x7c1024795857a 0x390c2104017802e 0x1e6606680ae840b) (w 0x1e8e30483f70409 0x1e9632086430345 0x1f723d3c2c511fd 0x113c22e88530252)) (q (w 0x22422e80d88f5b 0x170c41140d981ca 0xb5c3d7c35505c6 0x39406c88610aae) (w 0x36611b836310a6 0xa240cb87570105 0x208c0fa855b0d2a 0x10ac30d86131432)))) (q (q (q (w 0x214c22e86b71692 0xb3a144c0e5046e 0x295475b85970032 0xcf429a853106ea) (w 0x7942a789b7085e 0x2ad41ad87af03ce 0x1e5c14485eb0a36 0x217c11b88531092)) (q (w 0xd5406c88570ade 0x11745c440d981ca 0x39406c88610112 0x148206cc23710a6) (w 0x117435e8b490f22 0x2246cf88608513 0x8dc42985290512 0x2182144c0e501b2))) (q (q (w 0x27407f86bd0112 0x3fc144885681ff 0x216c11b885301b2 0x1b4062862281b3) (w 0x189c245810500f6 0x364315846909d2 0x1b632d840106aa 0xaca07fc2c50565)) (q (w 0x122c07f8771018a 0x31632d840109c6 0x1b406287ad06c9 0xf402b406d940e) (w 0x10ec0878a5507f6 0x34c40f281e702ba 0x15a442980f506b6 0x21243cb83650c4e))))) (q (q (q (q (w 0x304311405786aa 0x1b406580570c3a 0xcf406c87dd0cb6 0x1ec20740578802) (w 0x3ac2648853089a 0xae459e8ed31356 0x1b606c87dd0c7e 0x1b4422849f0c39)) (q (w 0x100402b88610f4e 0x1b4050885e80db 0x216a036c4010f4e 0x30630880a1886e) (w 0x1b2062c9af0d11 0x1e3442f406d8182 0x200412286c68183 0x218442f80c1108a))) (q (q (w 0x1504725805700da 0xbcc6cf8e9680af 0x1bd2036c80101ce 0x69c1b880850a9a) (w 0x5540a98b5f02ce 0x10bc19e8ea51d6e 0x21243cb880101ce 0x9e47698c690ade)) (q (w 0x1bf42278e2b0fd6 0x215c497885307fe 0x30606c87dd06aa 0x214c1ff806d10c2) (w 0x3643ee8057125e 0x3fe110884480db 0x10c0c8406d80da 0x2d407f403d807a)))) (q (q (q (w 0x1b442f88471092 0x19bc2cb81ee8087 0x60461a410588ca 0x1b4c1c68224821f) (w 0x38fc16d83610576 0x68c13c85d30e86 0x2245e284cd0d1a 0x364426415d8ade)) (q (w 0xca40c487dd01b3 0x103440086d9097e 0x12e43b442218ca2 0x106405880fa844b) (w 0x389427d84f901ba 0x157c2468b2081bb 0x37442d8d9f0d5e 0xb7455281a10e02))) (q (q (w 0x8940c1818b02de 0x23cc411878310c2 0x214401b80a90516 0x30206ec2b90f2e) (w 0x2184426804317d2 0x2d7406e8221097e 0x217c17683230652 0x19443b4404387b2)) (q (w 0x2184060884c81bb 0x216c35e809d01ba 0x88601b80268183 0x1af404e80c110a2) (w 0x30606e886110b6 0x30606084b91001 0x106401080b101a1 0x1bec3808e25082e)))))) (q (q (q (q (q (w 0xdc59281590342 0x28614580a081bb 0x9c4308d9f10b5 0x9cc06e848d0142) (w 0x214401b82dd05b6 0x30402182b90f2e 0x28625f80d88087 0x10bc036839506ad)) (q (w 0x39c25f83ff109a 0x1b4497885280db 0x2132036c0a10fba 0x12fc0368be900ae) (w 0x217a021c8010086 0x10e4248043016a 0xd3c010801b0225 0x58426a81648037))) (q (q (w 0x10c07f405781e6 0x1604389406d90a2 0xb5407088008143 0x211403680a90586) (w 0x1adc03540438086 0xffc227842a80d7 0x121c0b984ec80db 0x15e0c080568153)) (q (w 0x98a060c3ff08d1 0x10c42340d983ae 0x3fe28681548087 0x10c20b0c64b081d) (w 0x368a060c42f0182 0x1b9471381658ca6 0xaa20c0c17b0f0e 0x113c37e4225832a)))) (q (q (q (w 0xd94328827e848b 0xd9413f42738d5e 0xfdc1fa841a84ff 0x1abc71a4289882e) (w 0x1fec3f687fd0fb2 0x123c20b42a98fee 0x93c12983228567 0x146c2b785350a62)) (q (w 0x7bc1d78326849f 0xcac0c5805284a7 0x164c2c1825b12a2 0xd04197802b04a6) (w 0x9e4571824f068e 0x2ad428d835b0a9e 0x58c2f940538ade 0xfec050425b8876))) (q (q (w 0x6a4167c6cd18c6 0x2b8c015895104be 0xbce1ad854f04f2 0x31dc3b383af0de1) (w 0x297c2c9827d03de 0x14c14d82f3035a 0xd041a1832f0056 0x9e4571824f068e)) (q (w 0x2ad428d835b0a9e 0x93452f40538ade 0x36642ec42f384a2 0x6a2193c25d0ef6) (w 0xfec36689511e32 0x62c19443558be6 0x134c16782790352 0xd1c02982f306aa))))) (q (q (q (q (w 0xc9c2c98a5f0392 0x153c5718ab504f2 0x93c197834106b6 0xf342b7851b0056) (w 0x2ad42a78ae304f2 0x146c2b7802b06b6 0x14e1278341065e 0xc2c1ef82470c9d)) (q (w 0x90429485991afa 0x128437b82ee848f 0x1dec3b3829b0bb2 0x94e12e827d04a6) (w 0x62c1f08d49012d 0x137c0d480870536 0x21e015876b198a 0x318c65b80b90141))) (q (q (w 0x2e6015832f0d9a 0xd1c52f81c9010e 0x91c12985cf00a6 0x93c19783430682) (w 0x164c2b7851b0056 0xd0c28d802b04a6 0x93c1978341048e 0x62c0d440878ade)) (q (w 0x94e19482478306 0x164c52f81c90172 0xbcc1a3851b0056 0x2e6127856f010e) (w 0xbcc05c825d04a5 0xd0428d802b010e 0x21e2b7824f065e 0xc9205cc46f0a01)))) (q (q (q (w 0xb3e194825385e6 0x60c0c58f1f04dd 0xac043838b059e 0x13f2043c56f0a36) (w 0x13f20c5c47908e6 0x3582137c47708e2 0x140c27e8183075e 0x97432086470942)) (q (w 0xc8a0c5c75b0316 0x161452f82490486 0x183c137825d0b26 0xda40c5834718c6) (w 0xd0402980870a9e 0xac127832f0686 0x140a043c56f0a36 0xa6c0d440b98172))) (q (q (w 0x62e123832b198a 0x91c0c582f30651 0x146c2b7802b010e 0x2dc6318e5c810f) (w 0xac0f382e105b6 0x6240348347065e 0x21c149851b0652 0x14e2b7824f00a6)) (q (w 0x1682043c56f07f1 0x258a05bc3ff01ca 0xbc433e418b889e 0x79e28d802b081a) (w 0x166c199825b0601 0x153c29883711d6e 0xd6c28d856f0056 0x153c13c81c900a6))))))) (q (q (q (q (q (q (w 0x2ad41ad856f0a36 0x14d41ad856f14aa 0x146c043851b0ade 0x90e1ff8244810f) (w 0x10f2122c45b0c6d 0x125c1f442498bce 0xf7c301424f8c7e 0x10a12dc497175e)) (q (w 0x126c1e5426f9632 0x30b467740cd819a 0x25642a9429386b6 0x381c3d18416859f) (w 0x1aaa180c5730686 0x294a193c65d0896 0x84068432b8572 0x97a068caa9161a))) (q (q (w 0x22d42ce85951a1a 0xe6c261432f8616 0x24bc40943338722 0xd561ea87e08683) (w 0xd5e40283670881 0x1b9c1188697001d 0xda61618ad10cba 0x2b1a025c04b0fb5)) (q (w 0x3a9c3188371866e 0x103407383670ef2 0xe2c01a881e8717 0x449f83690166) (w 0x9aa01ac62b06ae 0x1a5c26383c10786 0xdbc211839d0462 0xd6c16740b395a2)))) (q (q (q (w 0xda62b681e30fde 0x1ff449f877f041a 0x27da1c5c62b0002 0x125c46e438d82f6) (w 0xdc4824391919e 0x1a5446c439d8fde 0x10a1e6c5750787 0x46c2ac43d59336)) (q (w 0xf660f181d71c26 0x24ca1f4c0370fe5 0xd402143d987b2 0x78c0eb83c287f3) (w 0x25021e1c3d90ae6 0xf660f181d70d2a 0x10de00980110671 0x1fda1ecc0c907b1))) (q (q (w 0x116e708844d806e 0x1a542a3837d00fa 0xd940eb821107b2 0x116c486447183c6) (w 0x171a22dc63115ce 0x109401a853d0f3a 0x1a543568363121a 0x98c349821109de)) (q (w 0x11340f1836503ae 0x11c422d863905ce 0x75c1e182110d2a 0x25041ec81e306ca) (w 0xd60f181d70d2a 0x111c196836305d1 0x444b42e98ac2 0xf6601a89490787))))) (q (q (q (q (w 0x3822037c06f1265 0x237c5aa86350ae6 0x1ff419089bf05ce 0xf6401a80c90002) (w 0x4448442583c6 0x4064444d926e 0x3a641be445b928a 0xc8422682630422)) (q (w 0x98e064838708b6 0x4131857311bd 0xf6401a81d70192 0xd6212810303c6) (w 0xb0c3828661086d 0x84c31f840f10d2 0x158446788d111ba 0x23641e688df0422))) (q (q (w 0x78c01a857503ae 0x84419688d08423 0xd60f180350aea 0x10a108c97911b9) (w 0xdf630082638b66 0x6d43c381650839 0x431586870d8a 0xf3660b804282cb)) (q (w 0x6d21eccbc90085 0x118c3fb44098812 0x1af45dd440f836a 0x16c07f8eea883b) (w 0x1f64258868501ce 0x3fe20781b516f2 0x17f428a828f1dc9 0xc143fb86bd07ce)))) (q (q (q (w 0x2de425880ff0086 0x1a342e6868f0992 0x195c3ef81b50c7a 0x103c5bc8b99081e) (w 0x1a3c09e83d081ff 0x1fec31f878b0616 0x3624213413d81fe 0x1f8c1c943e78c7e)) (q (w 0x3fc3fd863f0f16 0xb0c05686f88727 0x4043ec80a70966 0x1fec0da83070fbe) (w 0xe4c09e804301fe 0x3fe27b868e815b 0x102c31f8ed10159 0x3a043404101836a))) (q (q (w 0x39c1b986c50772 0x1a1c02187d9097e 0x2b4000862b036a 0x5a209ec1010ff6) (w 0x1cda1b9c5a50b6a 0x6d4206813d060a 0x2b44bc8164827b 0x5520b2c1010ff6)) (q (w 0x1fbc0be83ff1076 0x12fc0738bdb064a 0x10243ef81650fb2 0x2b408087fb027a) (w 0x2bec62a40ad836a 0x264402141018692 0x129425a8e76827b 0x6d632e827482cb)))))) (q (q (q (q (q (w 0x6ce15c83070365 0x12d40b28b791bc5 0x1fdc35e893b0d7a 0x9d605687e082cb) (w 0x1dd21c9c6ad0ffa 0xee6715868d03ae 0x1402204c07b0505 0x15ac4ad440b9a6e)) (q (w 0x10961ad8554881f 0x201407089d90881 0x1f6407a88128883 0x1db426f809288c7) (w 0x389438187010372 0x24e5548beb0832 0x10a11cc2390085 0xe34021422d845a))) (q (q (w 0x157426782d2871b 0x1c2220cc2e301c2 0x1fdc01b890d01ce 0x10a20cc8950832) (w 0x11c62c7826784ce 0x10a20cc4191035 0xd0c2104477944a 0x243401b88948843)) (q (w 0x1c24070881a88f3 0x822243c4790fee 0x140c1238049052a 0x14bc1a6825d0dc6) (w 0x342c6e2804f087a 0x40411e867715fa 0x37ca027c49708ca 0x8a224fc4971646)))) (q (q (q (w 0x10a114c24b141a 0x16f4021424b855a 0x131e2db8042855b 0x10a266c5b90085) (w 0x258402144cf8b4e 0x9b6136804289a7 0x10a26ac5c10085 0x16c02144ed8b7e)) (q (w 0x9ae135804280b7 0x10a11dc2410475 0x9042e442318462 0x14862d5804289f3) (w 0x171a2a3c5ad0085 0x904030454f8482 0xabe157804280c3 0x10a115c22b0085))) (q (q (w 0x1124021405580aa 0x9a613480428893 0x10a2a9c8830085 0x14fc021423f847e) (w 0x155659680428a7f 0x10a2accdfd0085 0x29c021455b9a52 0x9861308042814f)) (q (w 0x10a150c2a10085 0x95c02140ed81da 0xbe612082f884af 0x962198c2410661) (w 0x1b4402142418482 0x15766a1804284b3 0x10a2b0c5e50085 0x2c021456d8bc2))))) (q (q (q (q (w 0x15ce59480428017 0x10a152c2a50085 0x1d1c021400f801e 0x168654580428b0b) (w 0x10a08bc1170085 0x8cc021459f8b3e 0x35606a80428467 0x10a2d3c6cb0085)) (q (w 0x2cc02144eb89d6 0x10e0da80428167 0xef41df823104d5 0x10a436f857d0cc6) (w 0xe1c44541b58c2e 0xef6118813884d7 0x20121dfc3071009 0x1afc22d442981e2))) (q (q (w 0x11141c3445b8c56 0xb9c064857d8002 0xe1a2d5c45b0c56 0x24fc122863708c2) (w 0x16ac064862b0002 0xfa4448424588b6 0x91435a899887d3 0x914343877288b7)) (q (w 0x7d42ab848688c3 0x1fbc3f38b5507d2 0x1f6c23084550cf2 0x116c17382e5048a) (w 0xdc06442e5881a 0x19742c242e585ca 0x1186222807c88b7 0x91434386b505ca)))) (q (q (q (w 0xa4e28d8292848b 0xb9631580011805 0x1a0433f85470289 0x21ea0a2c94312fe) (w 0x449f872b0542 0x151c77342a18c56 0x1ab44e08db10b12 0x1dfc0a24585881a)) (q (w 0x18ac000893f07f2 0x26ac42741458b0a 0x207c15c80e7028a 0x2bac15085850ff6) (w 0x37c5fb4145881a 0x337a2c2c0250543 0x16162c2874f01ca 0x206a22dc2c508b5))) (q (q (w 0x21ec497881304ca 0xd9c23e87d908b6 0x116e3158585058a 0xb922c2c0250fc9) (w 0x2ef420a836308a2 0x206c1b384ab097a 0x449f85db0efe 0x51433283f90c56)) (q (w 0xd043fb414588b6 0x15143ec42e590f6 0x1b0c3fd43419016 0x116e1a0804a882b) (w 0x383c25485470f71 0x194435689c10b12 0x16ae00885848a8b 0x514172807b0019))))))))) (q (q (q (q (q (q (q (q (w 0x24fc4c980e70cba 0x3631580df0002 0x12c00682650681 0x37c07385850a46) (w 0x449f8993028a 0x24fc30e82d50c56 0x116a006c62b0002 0x44c142658c56)) (q (w 0x3c20142e58c56 0x85413243418c2e 0x264c00683ff05ca 0x18ac000893f028a) (w 0x9961328144801b 0x34fc228807b0179 0xfe40a2826507fe 0x449f8545001a))) (q (q (w 0x1cec3ec400d8c56 0x11f43158215001a 0xb1c5758584801b 0x167a006c00d058a) (w 0x18ac00086650d9e 0x22ac49040bd801a 0x186c20083ff0682 0x18ac0008aeb0ffa)) (q (w 0x26541224145801a 0x252c1838aeb0ffa 0x18ac000800d017a 0x3c32f81b484cb) (w 0x37841b780b30f0a 0x2f4122826510f6 0x2ce006862b0002 0x187205ec0011615)))) (q (q (q (w 0x2f405986df0906 0x449f800d028a 0xd9c41040b38c56 0x3431580010166) (w 0x237c2b38dda8167 0x2bac3fe81d91086 0x3405984511242 0x1bf2006c62b0002)) (q (w 0x2f6c44683ff08a2 0x914315887b1136 0x378440240b3801a 0x2012059c00d0166) (w 0x122205ec00d0ea2 0x3435689c10a8e 0x3409b41458166 0xfe4601400d85aa))) (q (q (w 0x2f40068423028a 0x2a52006c0b30d0e 0x19ea059c34d019e 0x2f63158001001a) (w 0x19fc2a38f330fb1 0x1fec14583930b12 0x33e05e8037165e 0x33c31581091d55)) (q (w 0x121a067cd8d048a 0x244c03e81378d66 0x33c3158001001a 0xfa448440cf9b1a) (w 0x274c07886da828b 0x40c067800d01d2 0x38440f40e996fa 0xefc2bd41b5819e))))) (q (q (q (q (w 0x2f43568245036a 0x33c07080e906aa 0x3406780e11022 0x99607887d8817b) (w 0x33c00680bd0fda 0x2f6315839701d2 0x18ac1c3842904d5 0x3405e82e7019e)) (q (w 0x2f40068136817b 0x27c41428672817b 0xdc3ec82e71b0e 0x1f412284970c56) (w 0x33c078800d017a 0x3a600680bd00fa 0x1f401b8265019d 0x131209bc00d017a))) (q (q (w 0x274c70785890736 0x35c173800d048a 0x6d41738f05019e 0x33c07880e9026e) (w 0x400680bd00fa 0x10a406740e98c56 0x3a400680bd00fa 0x2f62b88420801b)) (q (w 0x51c095844909a5 0x33e16182610ae6 0x2872074c4a51761 0x16aa078c5bb096a) (w 0x106441e41378026 0x1f9c01b8460828f 0x187c25780c90d0e 0x1a1c22241b58d66)))) (q (q (q (w 0xda42ab42458d66 0xdc15f867908aa 0x18ac025824500fa 0x187c2578d110192) (w 0x233a0dac1b50d66 0x2442122c7e7006e 0x3cc2132c7fb006e 0x324359807d006e)) (q (w 0x18a471a845a84d7 0x834064862b1a22 0x9ae34386b304d6 0x1f9c688838b0fb5) (w 0x32142c0c90d66 0x12c20a82bf8f42 0x18ac142873b0efe 0x9ac0da80c90c3e))) (q (q (w 0x12e34386b3041a 0x12c13288b50369 0x8362c780c904d6 0x512142c30b0019) (w 0x83433b85990a7a 0x9941428497001a 0x3240da826b0096 0xf14359804b00fa)) (q (w 0x3240008f0c8097 0x83602581b58c56 0x40ec87a11085 0x1afc5ca894b0c56) (w 0x43fe893f0c6a 0x34025820d0c56 0x18ac2be426b8192 0x32435f820d0096)))))) (q (q (q (q (q (w 0x113438c88de850b 0xafc4a586b9037e 0x1ff41c3800d052e 0x3240008285041a) (w 0x44ab804b0c56 0x18ac025826b0192 0x6fe34c89128097 0x24da106ca770221)) (q (w 0xbac502426b87aa 0x231c081889b016a 0x76a142c1d90096 0x6fc142894b0d7a) (w 0x123419e80c0837f 0x19bc489853901ce 0x40c539825b1042 0x25242b888c70faa))) (q (q (w 0x3060ec8843039a 0x252c063c0c71041 0x12c0df80c103b7 0x3042cc81da8183) (w 0x38fc3a582de8183 0x3cc3a6803b03fa 0x3ce46387d5193e 0x96e686825107bd)) (q (w 0x2cc443f8de11225 0xa162ca8641141a 0x3ca15fc3ad11bd 0x3ce14c829104b6) (w 0x1f540f68a770e99 0x231c0f781d91086 0x3d415d82de84b7 0x10f401d840b0836)))) (q (q (q (w 0x38fc0e28ecf0402 0x1f5412d806903be 0x9f43b781d91086 0xd4100403b918e) (w 0x137c0e28c7d136a 0x1046f680f501de 0x9f43b7803b00c6 0x3cc46387d50346)) (q (w 0x764421894b050a 0xf7c31788de806b 0x208415f80351a1a 0x30449b80c71296) (w 0x25240df81d91086 0xee1ea80358096 0x14bc010837b0d3d 0xdd41ac83a08083))) (q (q (w 0x244c07583ff0082 0xf8408880cb0162 0x237c0238a8d0556 0x248401d89370ae2) (w 0x43c27f84c90996 0x190c24883df0172 0x76442188c70faa 0x1060258949037e)) (q (w 0xbac4e989b90029 0x17a4489859f1832 0x76408180411296 0x140200ac0350096) (w 0x43421e840b02c6 0x9f43b78bc3151a 0xd1c5078e888083 0x44405880d3003e))))) (q (q (q (q (w 0x1d0c02088df008e 0x6fc00a81a30df6 0x7644218571118e 0x210a020c04b1292) (w 0x102023c1d9041a 0x24da020c04701ea 0x922020c0410076 0x125c2b88301038e)) (q (w 0x19bc322830c808f 0x106c02382d90cee 0x252c24b8503175e 0x10401b85e916e2) (w 0x1f5400a81ef0e72 0xd40ec8843118e 0x560258949037e 0x252c24b846504d5))) (q (q (w 0x1060df80350bd2 0xcf42468aaf1bdd 0x15c42c8813b08ca 0x764421803b126e) (w 0x104489804b1292 0x186455882d4808f 0x131c72a868300c7 0x11c4a540698aee)) (q (w 0xd4020891300d2 0x24dc2b88cfe806b 0x140c1d483a50076 0x6fc0ec88430932) (w 0xd400a804b1292 0x1384233401583b6 0x226a01ac5190a2a 0x560df80150312)))) (q (q (q (w 0x25fc1ec84bb02d1 0x131c33f86530caa 0xf647a488048077 0xec02e828b0ca6) (w 0xee263867f071a 0x2042020c04b1035 0xc2c13840478dd6 0x1a62cc86dc80bb)) (q (w 0x2e6186873903dd 0x1dec364816d0bb1 0x126c249857904ba 0xbc42b5840f087e) (w 0x1ffa060c493081a 0x1e3c06080d393e6 0x201401b87d9100e 0x2d2060c041103a))) (q (q (w 0x304075c803100e 0x58c3ae40c1900a 0x163c03480c081e7 0x19144188b3a80d3) (w 0xba034c0690ce6 0x32f40db82050826 0x19b4334851b159a 0x30a456840c18ad6)) (q (w 0x3d4060881681eb 0x10440e88070f1e 0x1a402c89f30ffe 0x1a640280370fb2) (w 0x306020818d1039 0x13242728ae11041 0x3d406080d281eb 0x200c01b87d908ae))))))) (q (q (q (q (q (q (w 0x306402806912de 0x58c24d86410eb9 0x2be433b86711b8a 0x201c4058ec119de) (w 0x201420682f100d2 0x70c18981f281a7 0x1a44b7872e81eb 0x3d42aa410f900a)) (q (w 0xb5406b87890462 0xb0c185810f05c6 0x1a44b788030cba 0x30440984331042) (w 0x34c40280370fb2 0x22d2060c0c11026 0x22a069c0c100d2 0x125c06980590586))) (q (q (w 0x1a603488050182 0x83a045c2e30dd9 0x1f6414781d705c6 0x22a060c805006e) (w 0xc8c06082db0572 0x22e40280370fb2 0x200c19182970085 0x206c04587ff154a)) (q (w 0x207c20682f11042 0x3ea045c80500d2 0x29740ad80490b86 0xaf469380370652) (w 0x29c463186ff0dc2 0x78c2b58c4f040e 0x1cc41c186bc8093 0x10c18785a11042)))) (q (q (q (w 0xa5c14a829d1036 0x200c53886070092 0x207c403878f154a 0x20143ff808b00d2) (w 0x1f646798041103a 0x206a024c805006e 0x1af440d4069898e 0x383423f80728117)) (q (w 0x1abc2af8d9f0cfe 0xbc4410881b00e7 0x306024828b081a 0x1c9c409832d02c1) (w 0x306060880481a7 0x208406bc7271025 0x1ca07ac365065a 0xf241ea40738cae))) (q (q (w 0x13a07dc0c1103e 0x144a027c571006e 0x1adc22b84e514c6 0x43c1db880e821f) (w 0x295c4098d9500d6 0xa5414e83d10766 0x13c35b8e330646 0xdc3ec88070f1e)) (q (w 0x103411088210236 0x206c07d88170092 0x30440f8041103a 0x138c09e880e809f) (w 0xd9435b855f02ae 0x1ae32e85610236 0x34417781df0f29 0x1bec01b89511552))))) (q (q (q (q (w 0x6bc11340d18346 0xa540ef827b0406 0xb840fe8b34821f 0xca42818159087a) (w 0xd840878247161e 0x1e0459285d501a2 0xad412e87430e4a 0x201c3c7846d0346)) (q (w 0x125c2328101077e 0x13c02c82c300d6 0x884410857100ba 0x10440e8049081a) (w 0x3ec40b80c1103e 0x17ea035c81b100a 0x34626682af07d6 0xbf40b9822d0105))) (q (q (w 0x344225832705fe 0x1974161806b101e 0x17402780590ac2 0x15c441083650236) (w 0x201407d88170442 0x30440f8049081a 0x13e020881d1036 0x734035c5991ba1)) (q (w 0x206c3be8e9e81a3 0xdc3ec82e30092 0x12602787ff100a 0x208207dc649045d) (w 0x30440f80fb0092 0x201401b87d9009e 0x13e6ef825e8093 0x337a023c049008d)))) (q (q (q (w 0x9607280df004a 0x3066868d0b05dd 0x3ee568856d0049 0x37ba087c6c100d9) (w 0x9416a4111867a 0x20420acc2c302af 0x43a0abc04902ae 0x24bc40f8813132a)) (q (w 0xb0c4018b5b016a 0x2044012880702ae 0x43e17187d90092 0x2b440abcb5b16a1) (w 0x1ffc0248811004a 0x43e4028047021e 0x20420adcad11005 0x2014075804902b2))) (q (q (w 0x58441040eb903e 0x201407d880304e6 0x3ac26380491022 0x56607a881b021e) (w 0x204c1ff84530df9 0x1abc35e88210112 0x12440888030076 0x158446683d282c7)) (q (w 0xbaa0b6c4c70cca 0x5b4020804702c6 0x204440d810f01d6 0x1ffa075c1f70092) (w 0x2082075c0eb02b2 0x3ec3be880301a6 0x2042069c0491022 0x34c17580490a1e)))))) (q (q (q (q (q (w 0x206c0208047100a 0x1c1406b404781d6 0x207c03986571042 0x204440281570792) (w 0x3ac162881b0092 0x38a43824047808e 0x1c9c05188130b9a 0x1ffc3be882101ea)) (q (w 0x206c07582c5008e 0x139a023c0491022 0x107440d4073985e 0x28e024817b0d82) (w 0x34e40985f31015 0x3a6c16583a71cb5 0x34c079843a81d7 0x19dc30286430b3a))) (q (q (w 0x3b042b480eb0ce6 0x12440388131016 0x1024020881d1a7a 0x34e02488111042) (w 0x2bc4208846f15c1 0x11c024880701a6 0x2014051881f0616 0x3a4439e881e8147)) (q (w 0x204407287d901a7 0x3ae40280a30092 0x28e40280d30145 0x3ac0238aa502b5) (w 0x34c3a287fe81a7 0x28e07580a30fb2 0x20444ec82a10f11 0x11bc21f40d38092)))) (q (q (q (w 0x28a431f868d15c2 0x14fc743812c81d7 0x94231800b058a 0xb84024881101ca) (w 0x358c0b881d7063a 0x8c42aa83030386 0xb144b788030cc2 0x163c0698805004a)) (q (w 0x20442768521101e 0x14f4156881f0092 0x2654402400b8146 0x311c05a88028147) (w 0x1244088805100e 0x28c07ac7d901e7 0x82c6ff881a8147 0x7ac0e184f3011a))) (q (q (w 0xef407c865d101e 0xb0c3328041008e 0x9411886eb01be 0x28c02c80491022) (w 0x11c404f40df900a 0xc0c0b88a5d054a 0x7dc06f86610aaa 0x11c403878f05d6)) (q (w 0x40c161800b102e 0x62406581130dd6 0x8c40d58041103a 0x1640248811004a) (w 0xb0c16a88050146 0x3d440280a300b2 0x8cc105825880b3 0x164034881e8147))))) (q (q (q (q (w 0x173c52e8b0e81bf 0x36241d187eb1e3e 0x200c31e8ab91562 0x222406f83d30d06) (w 0x44c17581410146 0x9416687d90312 0x1bac06980cb01ca 0x20440238059103e)) (q (w 0x16602088050092 0x124360808b0d09 0x35a034c06900b2 0x18fc337848d0aa2) (w 0x158c298833d00b2 0x2c40b80470a36 0x10440e8069103e 0x27a02cc0491022))) (q (q (w 0xbac22581f7010a 0x164410865d0aaa 0x2b443ec80250356 0x1e3c4b7880301e6) (w 0x2c40b8047100e 0x20744028069103e 0x12440886eb0082 0x2b4423b802480b3)) (q (w 0x2d417588030496 0x1bac0208805100e 0x206c2c780491022 0x166034881f00b2) (w 0x16403480f3103d 0x28742d2893880b3 0x166423a881e80d3 0x16400588170b1e)))) (q (q (q (w 0x1a635780688117 0x22c0348763103d 0x11b42468059100a 0x206a034c81b08e6) (w 0xc2c69e408b8116 0x149c39f87650942 0x74404fc3ab069e 0x201c02985330a62)) (q (w 0x146c2b188050092 0x20740058817008e 0x32ea051c0590082 0xdfc369858107f6) (w 0xb2c24e88130eca 0xcf41d5809f0aa2 0x14cc298811f0392 0x12440888070f1e))) (q (q (w 0x11c28d8563100a 0x10440e800b102e 0x22c051848d00b2 0x2b0a034c48d00d2) (w 0x4a43ec845d05c6 0xcf404589850ffe 0x207402c8805010e 0x1ec14188130082)) (q (w 0x205c02380491022 0xc2c2b2408b8016 0x1b04045880a813f 0x2014024809f103e) (w 0x1a402c800b102e 0x14e029880a80d3 0x2014020881d00d2 0x1640058817008e)))))))) (q (q (q (q (q (q (w 0x205c029804680d3 0x10440e80590016 0x94c0234053900a 0x205c02c8041103a) (w 0x201419488050016 0x144c22780d68083 0x12436088110992 0x35f440f881b0d7a)) (q (w 0x2014005881700b2 0x2084029804102fa 0x18f41cc404180d2 0x12440880410d1e) (w 0x207c029881b0d7a 0x1a441080591afa 0x2e402800b102e 0x70a020c4fb06f1))) (q (q (w 0x24bc43e40478462 0x1e8a024c7fb123e 0x125c24f8417039e 0x1664e9802480a7) (w 0x2512034c2d505d6 0x39c005408b818e 0x2a063c3110147 0x12c45c440d381c2)) (q (w 0x251206bc0e508ba 0x2b4a00ac7fd002a 0x22c4a588c7016a 0x226c005801501c2) (w 0x22e259800a802b 0x2a06fc0e30015 0x15fc33f40e18336 0x2ed425a84a518c2)))) (q (q (q (w 0x39e15a872481c7 0x6d203fc07f0029 0x2e0c19b40f38c76 0x2a07cc42d01eb) (w 0x494622410f842a 0x136c3b5870704ba 0x18b4413411f8572 0x9a0a0c897025b)) (q (w 0x12e425f86c50302 0x12d47274157802a 0xe744464159894a 0x194435e8de282b7) (w 0x21e1a1808682c7 0x3a20b6c2451109 0x194435e841d01e2 0x12d45d840e982c6))) (q (q (w 0x5ce6cf80f1894a 0x1a742ff418182c6 0x1af428a816b0b96 0x227c29e416b8ca2) (w 0x2d9c2b481e71ce6 0x5ac25284b502b2 0xdc0b28457014a 0x157c0b1804b0302)) (q (w 0x1af41e386510d7a 0x1af41e3416b8ca2 0x8ec09c41818ca2 0x4c32882c30086) (w 0x12e425a897d0022 0x5940cf85150ebe 0x1af40b18181006e 0x2a021c16b00ea))))) (q (q (q (q (w 0x3c428a8139844a 0x58c0b580750086 0xdfc44240438d7a 0x3a4448888d0a36) (w 0x1af42af804b112e 0x367a074c5cd0ca2 0x18401d40f18a16 0x103c5f982b1009a)) (q (w 0x12e425a8b67026e 0x12c07885150ebe 0x3a42e6855f02c6 0x10c22c86bd0d4e) (w 0x146c739404d8ca2 0x4dc052837f12f2 0x1d7c25a815916ce 0x157c02581630a2a))) (q (q (w 0x4da030c6510d7a 0x65c0b38ad90916 0x13404180610a16 0x184c2e685e301d2) (w 0x10c22c86a50d4e 0x10e0b186510d7a 0x1365b380871ce5 0x10e02185091b3d)) (q (w 0x186021850508e9 0x30ec03b804d0aad 0x393c09b833908ba 0x131c62f80130022) (w 0x14145dd80610b6a 0x12c02184e509c6 0x10e0b186510d7a 0x138c00980110d61)))) (q (q (q (w 0x58c32886bd0abe 0x12946cf40618b6a 0x16bc0b18e7300ef 0x2940b240878b6a) (w 0x1e4403e803719ce 0x29632886bd09c6 0x30ec03c8ce70f51 0x58c05280130022)) (q (w 0x16d42d7858f0086 0x58c0b98061010e 0x17d203cc47500c3 0x56461d85690526) (w 0xcdc19d80430886 0x87c00980110672 0x1dc5b3806100e6 0x1af42af81630096))) (q (q (w 0x132021c0790ca2 0x87c025803b0a7a 0x189c0ac8c3b0d7a 0x1af42af80790086) (w 0x194403080731762 0x17da021c16300ee 0x141c03086bd0d36 0x14f4739404d8086)) (q (w 0x12c5b385690526 0x1cc10f84e51c9e 0x1944030804d1876 0x58c03b80430d7a) (w 0x194403086bd04fe 0x20ca021c06108ea 0x11d2026c827006e 0x10e0308043096a)))))) (q (q (q (q (q (w 0x18628e85930a65 0x2c6a039c5df0901 0x1af467040778ae2 0x1a2c35e868480f3) (w 0xdcc021801500f2 0x2212021c043002a 0x12945e5407982ee 0x106a021c6bd0086)) (q (w 0x2212043c21b043a 0xf0c70540a58b16 0x99444c40e98096 0x1384062848a81e3) (w 0x184c32583b8818b 0x58e18583d482b3 0x109a0b5c4ab0015 0x54108889d02c6))) (q (q (w 0x54000856b0aea 0x54000857511b2 0x42b8857511aa 0x12b40054163802a) (w 0x58c2ba888482e7 0x384c025806e82ef 0x5dc0b181ca80df 0x5de0de858c82c7)) (q (w 0x606191829505dd 0x19ba0aac1550015 0x520c6c49b0b3a 0x1adc00a419b89ca) (w 0x12dc0678136833f 0x40c00584eb094e 0xf5401340cf890e 0x1f435b8015019e)))) (q (q (q (w 0x123411c40cf890e 0x18fc067858f0cde 0x1adc00a80431222 0x3aa067c48700fa) (w 0x19cc45380270a52 0x3ae437864b060e 0x6140bf83cf0645 0x229c3da832507ce)) (q (w 0x1494075886f060e 0x19cc24680eb0206 0x3ae437864b060e 0x5a20bfc995149d) (w 0x1a0c1d186530caa 0x140a0c2c48d0942 0x6943b0818518d6 0x2e1c2e6828f052a))) (q (q (w 0x1a345ff8f1f181e 0x121c52784c70312 0x2444325807d0f6a 0x1f40bf886f060a) (w 0x293c488417f9222 0x2444387818580fa 0x4315807d0d0e 0x6160c28995004e)) (q (w 0x15640a486a901d9 0x13244ec822b167a 0x99c136868f0062 0xc64325824b098e) (w 0x1de423c868705da 0xbb4488817f1066 0xc60c283050016 0x5ec1e6897902ad))))) (q (q (q (q (w 0xc140058031004e 0x43158687030a 0x20424340319222 0xe941d485388103) (w 0x5260ff823481db 0x147429a83470375 0x5240768bc507c6 0x1bdc28181a50ea6)) (q (w 0x624341848d09fe 0xa742438a4f098e 0x229c3da8297052a 0x20401389090cae) (w 0x244403e868702c6 0x526018886f0586 0x5240408b87004d 0xc443786570136))) (q (q (w 0x10c243409b9222 0xdcc47b800a8293 0x132426883d3120a 0x6242818501091a) (w 0x204013890d0086 0x9e018886f1222 0x18ac343870f00f9 0x1c32040c9110002)) (q (w 0xdcc0b482f31596 0x2541a2805f079e 0x15c1948995051e 0x355c0c480811212) (w 0xb0c56786c5015a 0x18ac34387b500fa 0x26c41986570002 0x2444005802707b6)))) (w 0x24440a4803110de 0x4f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8523808833),(2,66498742336049359281397801),(4,163421384845592134983488684036),(5,156),(6,2039852),(7,9224353924389826486316),(8,128657491853459),(9,128657491853475),(10,2080894),(11,468396903785209861),(13,97926090784102505085403161),(14,119988322720104708374110214),(18,117108861214785),(19,954832948313096257),(21,57181517660167),(22,125352446599271),(23,68725584338964),(25,959355791340617852),(26,5192910943293313884733216637780064),(27,5704785945),(29,140754468872236),(30,22065331385368988333826057),(32,31435650397205560278917128),(33,16980516960),(35,842270997994561580),(36,1135024766325031036),(37,2040049),(38,116559507161113),(39,20771337619650505298670600593906966534),(40,11275468937),(41,2535558722513586158553627894292486),(42,86321394720812),(43,69825498177561),(44,117110337609793),(45,112710479093804),(46,4612154448318334083113),(48,481942341511651364),(49,16980598910),(50,3800484182881995169835),(51,828731058161418325),(52,9150544425148377923649),(53,37783396429933295928975396),(54,990910129816895584),(55,125352379490345),(56,990910679573102745),(57,9224457534123116322991),(59,92367097765989),(60,36573990994972749701947433),(61,1630311),(62,17181605972),(63,77380476912861037133086816),(65,11678236816),(67,1825605051164074658084740332044292),(68,8523620439),(69,14832803936),(70,1144045712696524903),(71,4464575992129030299689),(73,20937308555150637809678441499974598662),(76,7822261746704629530668),(78,1153060609002873052),(79,563005484933062701),(80,61030076661810),(81,1745045),(82,7047258176),(83,102815277228076),(84,122609909063777),(85,1153054011731837073),(86,83571407069208),(87,2109620689871344523598971118075908),(89,3837377677625611460613),(90,68723906453563),(91,1026938926835900512),(92,262470491963644319402769727532),(93,274854729018917189512484692007),(94,170161290082639321332046295835908593729540),(96,170158797698995300256861058696333647659014),(97,14362566807),(98,619036518643415742070060679264),(99,136353737408664),(100,2039872),(102,20771236202649517957442891528949252100),(103,7822261713165363978284),(104,37783396429933295928975401),(105,1253525),(106,9408681737044121247788),(107,139102516355168),(108,135255902961703),(110,29319845709406025585713158),(111,14295441557),(112,10805780576),(113,1153060599270735916),(115,1346634568740470850),(116,141303418388576),(117,524942796393649328015591088172),(118,468429892020183076),(120,138552693424252),(121,136901546942560),(122,1126035160867315858),(124,75566940496893220112990354),(125,7859155241446165454892),(126,64987511238522682488291475),(127,572024229395669025),(128,563005484933226573),(130,123315045836205289259089986),(132,563003285440045115),(133,887268507200036900),(135,1745074),(136,120960574455877),(138,609122116151856519825827897412),(139,524944308657859074771586097196),(141,140203907735654),(143,166076240043206043639892055320525231341586),(148,56630687899673),(150,11275280448),(151,135255903748198),(154,4464575984432985825303),(155,1053962173263577153),(156,11678261344),(157,486447590608248900),(158,9445818464105128927276),(159,563001636575420442),(160,16644374592),(161,2535551290036503357078804080230406),(162,125358553890916),(163,1966120),(170,120957017686156),(172,950368381549985851),(173,117661972496470),(174,11602029756485432190695307541321939796803278995462),(176,135248453877819),(178,139098422247448),(180,1139539363216588927),(181,14832853205),(182,14228324424),(183,3959808041),(185,16980353243),(186,1139543212782493760),(187,9224444023324234023079),(189,16980599013),(192,17614096549201299612062010069265547270),(195,172884213834880818874759836638673818034182),(197,9076798001594171441248),(198,563017029335490605),(199,1134975283939319909),(200,19948973277232295430979588),(201,77076843275706607147917396),(202,88521357631584),(203,95668317397088),(205,122609975935072),(206,88521223315552),(207,141303418437728),(208,1783450743219552262),(209,1783483732595408962),(211,725166411626971233),(212,1765436344710070278),(217,562985691508965382),(220,1805968741356404742),(222,11476992167),(224,3984965149813551734820),(229,983104),(234,33551602663466231138893873),(238,970576426671518795110937862179),(240,572014334193295401),(244,10847144907794660253730),(246,1841997538375368710),(247,1837526928123854914),(248,95668787273890),(250,463926292795433001),(258,170158465473180467546736421825231422799876),(265,1085496168426414285),(268,382851052866838547),(272,1026937271796539457),(276,737850046256866534952769200162),(278,102816082649132),(280,102815814148140),(283,120960709206169),(286,4612140935321771122748),(287,72844643613306030530854956),(288,138550947848237),(289,968391026396627003),(290,116558433681473),(291,14462684238689358585862),(293,132503030800428),(295,4686036000207494881325),(298,837725061732933690),(299,77380587633873824793952300),(302,1769972933713297474),(304,1058448728715903020),(305,132507057823788),(306,1135023664531472449),(307,129754184630316),(308,995408229403279404),(310,129754184384556),(311,132506520682540),(314,10201587736),(318,1806001730732261442),(320,414377899861417989),(323,116559574630424),(324,2150163224646783453100124716187652),(326,1751958535203815490),(336,1745043),(337,499956736397221924),(339,4612231009511999381545),(340,684616420915052568),(343,132503030603820),(345,436899197338927172),(346,1824016129241743426),(352,481942341511651369),(359,57181517430822),(372,132506923090022),(376,116556756066369),(380,1026913078312542245),(381,1108016363505762406),(392,136350717378708),(397,235228555994759613458237407236),(400,16712130662),(405,69823015378986),(406,16577650790),(407,37782510914149717935235078),(408,1135032462905704493),(409,9298154425226368270433),(411,13221773458),(418,8523227183),(421,65964988037048598108664762930160517124),(423,11953868503918762827780),(424,549493036313698323),(427,1744960),(430,179226167279687),(431,9445732883617782431840),(432,179227241136199),(433,1753287),(434,17114783846),(437,4464575992129567137828),(438,98531918798011668768522248),(439,14295720083),(440,972894628373233810),(441,1139543212782469247),(443,16644251768),(445,19948788832312304915841028),(446,9445818459157528182828),(448,101161244467268),(450,15053020599040051159106),(452,35737148137504),(455,21104029984379202763163859773554819078),(456,1135023660840230984),(460,1153060609606721632),(461,14698168466),(462,963886878691082305),(471,15089873537195483340806),(472,3837377684776262672452),(477,68726054076475),(481,16644038776),(484,68723839180841),(485,30529029805961730265759748),(487,14811038588914364519153670),(489,139104060407995),(490,16175112236),(491,12550627475),(494,22065331362853739311546377),(495,68726725288027),(497,1513254010118275088),(498,1513262256791060496),(502,132505178087520),(503,114912656490593),(510,14647120164676905934871),(513,14295916706),(514,68916593709546993598603309),(519,66527836299305),(524,1966249),(525,262470491963644302907209203716),(527,4612154448318535573549),(530,4058752127208035786790),(532,81919321047084),(539,128657491853511),(544,1253440),(546,1153058408099725408),(547,132507192090726),(549,140200551866512),(551,119311441764448),(555,119311441272928),(558,119311307055200),(559,8412688192240398573716),(562,68726658211932),(564,1117012018962038881),(565,1117012018827821153),(571,1062952328209129516),(579,1966292),(593,121510733455456),(595,121510732996704),(600,139103053717600),(603,121509793472608),(604,139103053258848),(608,2150175606163313036094636332154896),(609,9298154428528259072097),(611,139104396091436),(615,132507057872940),(617,71333670855769176100929580),(618,139104127393836),(619,68725584339012),(622,8744783628765450772628),(629,8117522258368079233068),(631,140203773485158),(632,1360487031358234737061271220115465368170971140),(633,1157564759124410465),(636,9298226494919463764013),(643,122610379268192),(646,141301808111712),(648,8744783632613942902932),(649,9445732885817342558304),(651,1157563659344281697),(661,1393962649985234075551967863123984768374456324),(669,1031432075196973148),(677,9224425999028509573298),(679,9298240007368015970349),(680,990910129817288800),(681,8043699253277161422892),(685,1085497816954929196),(686,9445818464107209498668),(688,1085496715362746412),(694,842266049990410284),(703,1139541012482883628),(706,89070643593281),(723,8892398116500685881388),(738,1026938926835900564),(747,563003284097818649),(749,140754199847014),(760,9933307968),(784,136346489118761),(786,891782552053538841),(790,8120696873),(793,137455464013971),(806,1108016363505238055),(821,125352446599209),(847,4464440851153048338457),(858,141304358969440),(859,141304358903904),(861,9445818464105330450590),(866,1157564758855909473),(873,14647012050793696116740),(874,14794586003383372529668),(875,3837386673830085402632),(884,137455464046739),(887,1416263395516071695166875080784786096824303620),(889,15052948535398095282194),(890,3763523139640452431888),(892,990909026882715794),(894,972895731105914939),(902,9335137998565373460582),(904,31435797858561560926330916),(907,3252517),(909,3350821),(910,3252519),(911,3350823),(912,3219755),(913,1472735358306844738),(916,102814538432536),(918,3350833),(924,3350845),(927,3252549),(929,3252551),(932,33551602663466231138893870),(955,454916894383251476),(970,2550308883),(972,141574247968184522471087592073047790632964),(978,1783494180170465346),(985,10872832064),(1010,89070643593240),(1013,8523726907),(1028,138549337931900),(1112,990909029164671124),(1114,563009333559468092),(1126,128657693253756),(1137,53332622811168),(1175,5838954521),(1196,811046),(1202,5838880799),(1207,68726725025851),(1212,16980517093),(1218,486445391383207977),(1220,68724309073965),(1226,53330676514841),(1231,108307600261140),(1233,14295572633),(1236,130306959974460),(1237,5838880793),(1241,68723839295520),(1247,136905708183705),(1260,1335444),(1261,11342651456),(1263,101715094208552),(1265,101715093749800),(1267,92369178493049),(1268,102265454215226),(1272,1532088),(1274,139102986076269),(1276,97318120980524),(1277,12349284499),(1278,3320801259330159706135),(1283,990912329042010260),(1286,68726724976685),(1289,68725651243067),(1291,572025878931275821),(1300,69827377856572),(1301,887266306096152584),(1304,59380608049219),(1305,69827176439895),(1306,88860733674070117867438120),(1309,12550865044),(1315,67074236309530),(1317,274854729019137883487955435547),(1325,499958389490360388),(1327,544994935452770340),(1330,1139531116543770772),(1335,409607),(1338,37782916828106975730958372),(1340,3984965149814021595204),(1344,3837377677628094578708),(1345,35738087694377),(1346,141304223744096),(1351,8449171795641484419092),(1352,454914145604149268),(1360,3726571092053158297625),(1362,6912696361),(1364,50583374045204),(1378,1728660),(1382,3837377684775725506565),(1384,1532052),(1405,67626139820100),(1409,92362869407784),(1414,50583374045252),(1427,69827377856604),(1432,563017030879158357),(1437,563000536660934676),(1438,483350),(1444,1130524467246309524),(1449,37480722275692617059024940),(1450,1876180),(1455,2576128492272047016320048250077190),(1459,1117021365079736440),(1460,1783474932475453458),(1473,137455463973027),(1476,120960776315028),(1481,140754468700286),(1486,1384601),(1490,16912646268),(1495,50583239335955),(1496,128657491853376),(1498,1153060607592235052),(1499,2056340),(1503,46730989215763),(1506,2576128492272046993798200480104454),(1512,56631627399209),(1516,463926292661215268),(1517,69825498636347),(1524,139103993372892),(1525,53332421550100),(1529,1053962173263708200),(1532,3726571101399275610137),(1540,69822948040727),(1545,7449493551),(1548,141304223744064),(1549,35738154819625),(1552,797228950245154852),(1565,128657491853384),(1566,12483289155),(1571,14295720089),(1575,468400752277372933),(1576,67074169061402),(1578,563017030409297997),(1580,486445941138989091),(1584,139105066909760),(1586,1135035763589218428),(1588,3959676953),(1590,38387305919409498479984711),(1600,138549807513624),(1604,136350717378624),(1605,69827176439899),(1606,6174711875),(1625,4095659126705032437833),(1626,3837377677625946873861),(1627,1769950938916765700),(1630,67076786659347),(1631,572025878663045180),(1634,53330676514847),(1635,9445872493555486244908),(1650,140754468692181),(1651,486445391383535689),(1660,4464566979983315640356),(1663,4612172464368527310916),(1669,436884902009708561),(1670,68725987041340),(1677,463918596079820825),(1680,8523849838),(1689,4990007617582793113798049062600742),(1698,4612172457770383605820),(1708,486445941139071012),(1710,68726658211900),(1711,563009333223923732),(1715,9224362949179656364115),(1716,9335169526511678734456),(1726,572025878931316781),(1733,12013682752),(1734,1212480),(1740,69825498636358),(1756,16175161573),(1763,3837359656632313913361),(1768,4464598510128509558820),(1770,69825901346857),(1775,563005485268705340),(1783,120960574849172),(1788,4464598510128509558804),(1793,1507481),(1798,140754468946125),(1802,8523096095),(1813,483366),(1829,1053968221517553861),(1849,1053967671761666148),(1851,1053962173263577112),(1853,1026939476591968404),(1854,9150670558377631498360),(1855,9150670558376892497964),(1864,563003284097703961),(1874,15302434957),(1876,14295441466),(1882,14361993223),(1890,1270061829732941851),(1895,4464440855001540362265),(1897,8523595835),(1901,47833453600787),(1916,2023572),(1917,9932636218),(1929,15302287460),(1931,1769950939990507524),(1932,53330676391953),(1934,172881056776391677436787119654297764478982),(1935,8523620443),(1938,139104731414715),(1949,7),(1963,36573990994972750305894436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f427980cf01d5 0x1994000862b0d0e 0x2d542024031804e 0x1ada013c031004e) (w 0x1f401380150bae 0x17e05381928063 0x45c24285a709a5 0x112c4ca82af00aa)) (q (w 0xc443784eb00be 0x9c00a86b70016 0x1f2018c48700fa 0x2444243805f8d5e) (w 0xc601380150062 0xa1a040c15f13f9 0x35404c40958062 0x306c66280c08133))) (q (q (w 0x25bc18385970b22 0x1adc488809910de 0x229c3da807d0d5e 0xc43f68027002a) (w 0x2c04a88331212 0x17c00a4031890e 0x13a02fc487004e 0x13e3388d0d0c82)) (q (w 0xc2c2cc807d0d6e 0x229c3da805f1222 0x24240188027002a 0x84a013cb55090e) (w 0xa8c3464031872a 0x34340c0405f8c96 0x12c3fb40959bbe 0x331404a40998ff2)))) (q (q (q (w 0x12c46c40959aba 0x11436b409b91b6 0x18544f182d2808b 0x1c622e8070814f) (w 0x210441480b51049 0x33e013888a8183 0x9a06ac2f1004d 0x19ac03740eb8442)) (q (w 0x45e006837680df 0x1c320a4c04b1ad1 0x12c73e41578b4a 0x5fe0258e7e82c7) (w 0x720c0c24b06f9 0xb24007401d8052 0xa61fa82b2801f 0x32da080c49b0201))) (q (q (w 0x8a411141859e76 0x1a600680688327 0x520d2cc8d0511 0x189c00a41af8cba) (w 0x6de32c8014836b 0x520ddc65b0029 0x1ab400a41bf86ca 0x71635780148387)) (q (w 0x5208dc11b0029 0x178c00a41d98bba 0x79e274801483b7 0x520f5c3150029) (w 0x13bc00a41f38626 0x80635a801483ff 0x52103c6a30029 0x1a1c04640158d42))))) (q (q (q (q (w 0x82e34384f2811b 0x2a106c6870d89 0x4ac00541318262 0x4ce099800a8257) (w 0x2a107c4bd0015 0x36c005405b80b6 0x84625f800a81b7 0x2a0ccc1990015)) (q (w 0x154005414b8296 0x84e253800a80ab 0x2a10ac4b70015 0x674005421b8972) (w 0x6560ca800a833b 0x2a0a7c14f0015 0x544005415382a6 0x2e0a6800a82a3))) (q (q (w 0x1eca083c10706e9 0x16c136414d81b6 0x87e1eb8260843b 0x218a110c3d70f65) (w 0x4cc181422582c2 0x10c2113c231001e 0x281a114c0df0116 0x1540a8422b82d6)) (q (w 0xf2c05882dc82a3 0x10c44c422f8c16 0xc6c3474233912a 0x4ba11ac64b05ee) (w 0x6fc0dd81b7086e 0x6ec0db8e728473 0x92609b8bb08477 0x81c28381790d75)))) (q (q (q (w 0x21020bcc1bf002a 0xdc44b4253881e 0x46a12cc04b0132 0x84c124425b964e) (w 0x161c1e08e0304bf 0x161c1e0825e84c3 0x163c246825a84bf 0x84c2078bf284b7)) (q (w 0x161c2e683c104b6 0x96e130825f05c6 0x188422b84251239 0x65c0f1835f11b6) (w 0xf0c23f81db0236 0x12c12d89df16ce 0x161c2f685cd0782 0x65e130825f0bde))) (q (q (w 0x394009801106e1 0x46a008c4a308ba 0x22644a3825301aa 0x97c1718011032e) (w 0x17341e080430096 0xbea008c2610b0e 0x128c5aa40d5886e 0xe7c02183c109f2)) (q (w 0x65c08b8258832f 0x65e02584a3121e 0x123448783431a89 0x12c4a388970616) (w 0x58c49988db0116 0x10c025819702fe 0x6d40c541638b1e 0x6d400a417f8336)))))) (q (q (q (q (q (w 0xd0c53c418b8336 0x237449a89110ade 0x123453c807c832f 0xd0c03e42538b1e) (w 0x94e045819f04a6 0x96e0dd81b71875 0x146c1dd8ad110d1 0x163c0cb8c3b00fe)) (q (w 0x123455480cb07e6 0x440c588d1119e 0x94c0cf83c104b6 0x97e0b180430116) (w 0x9860cf8ef90029 0x19d40af83090245 0x1b54321813f0e16 0x132421c80b10836))) (q (q (w 0x1eac44e81c904c2 0x67c0c588d107e6 0x48e1a480210196 0x65c091898914e9) (w 0x233c5868aa90b1e 0x440c588d1091a 0x58c129819f04b6 0xf0412f84cf0aee)) (q (w 0x20b2091c0430116 0x19ac08d823902f2 0xf04091802d0ade 0x2242016c19f02c6) (w 0x20e473984cf0792 0x67c1e0817900fe 0x1b4c3d2866e8247 0x3b6c09a82db03ca)))) (q (q (q (w 0xcfc091835b0876 0x2aa41f98b0d0042 0x163c246818b122e 0x58c45987c1033e) (w 0x12342c78163032e 0x22c48488d50086 0x441e0802d0476 0x26a41858bb08023)) (q (w 0x84c0218c6504c6 0x4600885a30782 0x2b4010c037004d 0x21f430a8160804f) (w 0x24d2016c0fb05aa 0x2b12021c001031e 0x28c56840fb8146 0x16602c82d68247))) (q (q (w 0xd1c28f819105b9 0x94429c85331ab2 0xb209ac24d0536 0x6ac01e402d8146) (w 0x32c0128113021a 0xf3c2a68dc6804b 0x31a471587eb0486 0x94568887d0092)) (q (w 0x1fec1a28135005a 0x1f44192805905c6 0x9646e81f71186 0x10bc016cea502a9) (w 0x22c051803d81f6 0x5f43fd89950093 0x24d40218025063e 0x19411140fb81d6))))) (q (q (q (q (w 0x1fac51a81e50b06 0x21f2032ce2b0656 0x1c7439080651476 0xd1470a81a10352) (w 0x24407d82e301ca 0x1f440758025063e 0x237402181f7126a 0x1fec0c48048804b)) (q (w 0xca402c817d05c6 0x247a012c0eb004a 0x3ac07280890b8a 0x16405b80ea80b3) (w 0x10b41ee8a2a80cb 0x56426c80f7086a 0x21f47698b3d1c56 0x247c1b181f515a2))) (q (q (w 0x39402c845d00ca 0x210449a88c301d6 0x279a021c043004a 0x9402180598146) (w 0x2e22012c00101d6 0x2372021c0a30116 0x2244384025804a 0xd6c0ea4065846e)) (q (w 0x366447186910c8e 0x62478f84d11466 0x2de12687108123 0x2764663823f0419) (w 0x59c0d38075016e 0xcf4752815502a6 0x24443883ff085e 0x26540c48329051e)))) (q (q (q (w 0x21942b78065015a 0x844000862b10ea 0xec2032c0eb0146 0x3c7428186f50a92) (w 0x296c0f681ef16be 0x3a9426e826c8123 0xc141478def158a 0x28c10889950652)) (q (w 0x144205bc18901d6 0xdcc10640f78146 0x3dc30b84010d02 0x3ac10880010c56) (w 0x10bc08c802c81ef 0x186430b8b4905a2 0x2dc13a80f70d06 0x3ac051821100ca))) (q (q (w 0x3a94286815480cb 0xe64562842f0856 0x3de0518211176e 0x2dc468823704e9) (w 0x3dc032886917b6 0x28c56880eb0422 0x8a2012c02501d6 0x8b417e402d805a)) (q (w 0x6dc0bb82fa80cb 0x161205bc1bf03fe 0x3de08182c7058a 0xb3a07dcf170e81) (w 0x78c00b80fb06ba 0x4ac17f40178ad6 0x3fe31f80fe81f7 0xb5201dc1c50075))))))) (q (q (q (q (q (q (w 0x28c0a2410d81ee 0x7cc032412b81a6 0x7ac07d4065835e 0x4ac16a40fb835e) (w 0x39422f412b9e26 0x4fe0518a3a826b 0x46a032c2c300c9 0x9b20a2c5cd081e)) (q (w 0x117473d41599d4a 0x86c340415f81ca 0x5de26a821c82c7 0xb20bcc2c9044d) (w 0xb6045845d01be 0x130c13482310665 0x554005813307ae 0xb9c079400b80aa))) (q (q (w 0x236c03781c081bf 0x37c41f81cd0b32 0x1f2037c12b022e 0x2504074806f005a) (w 0x2e2037c0e101be 0x11941a486430c8a 0x8ba03eccff0cde 0x37446fc8531039e)) (q (w 0x81205cc3430ae2 0x37e30483f7159a 0x105c24d866d0171 0xd0c2b884d701be) (w 0x3ce440879f01d3 0x351426b849b0171 0x3cc3cf80b98686 0x4740cd80c281e7)))) (q (q (q (w 0x6ec03f40c38a26 0x209c1b580b71762 0x32f4102411d833e 0xd8c08e852d039e) (w 0x16c02880c308ae 0x199c0aa814f00aa 0x38406f8417091a 0x209c2b888810f3e)) (q (w 0x163c4428343033e 0x34c413888501e6 0x4ac02480cf112a 0x2212024c06f01c2) (w 0xb2028c12b00d6 0xbe402880cf01c2 0x20a024c06f0092 0x121a028c06501f6))) (q (q (w 0x4f406a406b881a 0x158402881f100fe 0xb0c03281af02f2 0x1fe08d81bf033e) (w 0x1fc7ab896f10d1 0x2ac028407f94be 0xdb2055c19f0586 0x25641f2896503fa)) (q (w 0xc8c14a829d0286 0x29bc3a0875501d2 0x135c305833504ba 0x30e2b883430a6a) (w 0x37e44e80b510d1 0x4ac0a280ab0186 0xfb415786008157 0x30e0cf82c300a2))))) (q (q (q (q (w 0x163c2c885970155 0x17fa03fc12b00fe 0xb0c02883ed055e 0x3a405c40ab833e) (w 0x25bc05588690f36 0x4ac2b881451462 0x2f452388648157 0x199c0a78cbd0242)) (q (w 0x3ad40d2848d0cda 0x62c06f85970b22 0x14b4061819f028a 0x2edc055858f0a5e) (w 0x34c03f81cf038e 0x1bc035812b01c2 0x1c540e9407f8092 0x4ec00f851f051a))) (q (q (w 0x15bc6fc85390a62 0x30c06040ab8686 0x135c03580ab0b1e 0x199441683430202) (w 0x20a403780490256 0x1174021406b80fe 0x1ae03580cf00ff 0x20b405cc343083d)) (q (w 0x1bc03580770792 0x33a024c12b0092 0xb60708049005a 0x1260318a8502c5) (w 0xb402480d31749 0xdc00687f8805b 0xc42037c1cb00d7 0x1bc06780a3001a)))) (q (q (q (w 0x2f607b810e80df 0x19da037c02d00dd 0x10a4188407d80fa 0x31c06740c38c56) (w 0xb4037862b0186 0x55405f85848187 0xd0c12240bf82a2 0x62c1ce8b0d018f)) (q (w 0x85409b81b703b2 0x67c206848d0426 0x2fa06fc0370fee 0x6bc0bc805100aa) (w 0x1f7a002c0050586 0x67404180651366 0x37c002817d032a 0x103401b816501e2))) (q (q (w 0x1402c80ce800b 0x4ac016806f0186 0x1660b287fa800b 0x1960e583c90009) (w 0x9944a382010889 0xb40e5804900ca 0x33c068888480cb 0xd8c326869e80df)) (q (w 0x6fc08d80a300da 0x16640e68885130a 0x1f8444a806f0116 0xb40958065000a) (w 0x126024889880db 0x2a141cc406d80da 0x2fe446e806f80c6 0xa9c02c8037019e)))))) (q (q (q (q (q (w 0xb4095800500ca 0x43c026400580da 0x1441387db01ee 0x42c0384005805a) (w 0x1361618068805b 0x6dc09b405d80ba 0x2d43ef40658376 0x302038c7e300db)) (q (w 0x20e33280e515a2 0x2fe06989e305ad 0x29e426b849b0155 0xb6a055c3430ade) (w 0x2bc004860d035a 0x135c5d78281082e 0x1e7c05585970cda 0x7dc05f87e11102))) (q (q (w 0x33c1a181cb0ade 0x14616180508013 0xbd476282190249 0x218c32282b918d2) (w 0x1c2c10b805500a2 0x165c13e826704da 0x2ac26b858f0b22 0x1f8444083430012)) (q (w 0x33c0e581f7017e 0x1409589f9110a 0x3061a183808013 0x1f8444682b71355) (w 0x28c22e844f05aa 0xb72004c0090086 0x2a1407140c381de 0x1e52004c0091132)))) (q (q (q (w 0x29c1e5811503ae 0x135c67385310936 0xb8c53c80d31bf2 0x15bc1a18dd103a2) (w 0x16640fb81cb0f3e 0x1400488850256 0x12053c0cf0092 0x57c05340d185c6)) (q (w 0x74406640a781a2 0x37446fc8a790a62 0xd0c2b7859909ae 0x72c3cf8049019b) (w 0x29c3f080cf110a 0xcc2024c12b0012 0x12405180a795a2 0x22c5c980098012))) (q (q (w 0x2a1400440498092 0x163c05540098092 0x14402a826d048a 0x10640d9824b0fbe) (w 0x1643f1878b03ee 0x2e74067806b006e 0x12609580050012 0x2e2035cb9d0009)) (q (w 0x339c12240b98ade 0x16643fc82010bb6 0x912068c03700b2 0x1ac02c80d10172) (w 0xdc002812b0092 0x106a024c009019e 0x117409a40b983ca 0x1ca40d987de81a3))))) (q (q (q (q (w 0x140fb878b081a 0x2403587fb0092 0x1405e8048800b 0x16024806f0012) (w 0x2600681170ff1 0x16640e6808b0059 0x1266858094805b 0x121a035c0c90281)) (q (w 0x27c004406f8096 0x36c06987e4812b 0x1440bc82af0016 0x954029400b835e) (w 0x42464680db9e76 0x121c00584970ae2 0x125c04a80cf054e 0x1cc06a4095819e))) (q (q (w 0x2a40f383170ab6 0x6fc103801502e2 0x6ec0db80d480e7 0x53c0aa805b00e6) (w 0x6fc0eb80dd091a 0x2a94715816f05ba 0x2c069887d0572 0x5143e880f1019e)) (q (w 0x13f407683e280e7 0xebc3ac838519f2 0x542648f190652 0x6fc43e81df035e) (w 0x23c54182c10406 0x15c40398297039a 0x1f444618947028a 0x5624380cf012a)))) (q (q (q (w 0xcbc0d9800b1049 0x1ce41487931082 0x33c0378487002a 0x56095800500d6) (w 0x424646800b01b5 0x27c24b80090ae2 0x2c002408f892e 0x2bc0588a80812b)) (q (w 0x10419440a98686 0xde2020c1f903f6 0x2a428e803f16a6 0xd0c0208dd10a6a) (w 0xfe24a848f0ae2 0x5bc16e80dd11ba 0x25443e82b91c56 0x4ac00288c30fa2))) (q (q (w 0x61405880928083 0xebc123837b070a 0xa5c78c83290306 0x8241018cb503be) (w 0x10414b81cd0582 0x1f4446189470ae2 0x4ac0678005011e 0x14037851700e6)) (q (w 0x5600a806b019e 0x36a020c497013d 0x3234020819900a2 0x1ce24b85710212) (w 0x1cc3c580c700a5 0x1040048571191a 0x4ac0678005092e 0x142020c06b002a)))))))) (q (q (q (q (q (q (q (w 0xfc1c840738332 0x38ac0b782dd01ba 0x3c4039887d0572 0x251c06788c30fa2) (w 0x1ac020806f0712 0x540be812b000a 0x4240398824807f 0x1e4c41480cf065e)) (q (w 0x1f6c41380051082 0x13a00ac015007e 0x3aa201fc30b0b32 0x21940244041860e) (w 0x46470140498f36 0x2e242178ea502aa 0x122027c0e5158a 0x104027848d1426))) (q (q (w 0x54623812b000a 0xfc004404180d6 0x1c201fc78b0fc6 0x10401f857100ba) (w 0x1ac002812b002a 0x6fc0ff80d8807f 0x311c43e8aa51c56 0xfc3fd804f119a)) (q (w 0x6cc581403f802a 0x20c3ed40418f26 0x54035803f1082 0xfe05e80ce802b) (w 0x540358049806e 0x17605e80f0802b 0x19fa035c4410fc1 0x225460c868102ea)))) (q (q (q (w 0x2f64442406f80c6 0x70c0e2894080e3 0x5401d848680e7 0x13c1884083881a) (w 0x33c00682110146 0x121a041c0150106 0x19fc0b982110292 0x5403180730d02)) (q (w 0x169467c8c3a811f 0x383433f848d02e6 0x33c24381c50d02 0x46401e409380c6) (w 0x4fc29c833d0862 0x7142c78a8310f2 0x28c15486810d06 0x15c4049840d0422))) (q (q (w 0x1ac0318665011e 0x540958083039a 0x1ae0068256807b 0xa5c0958aa10135) (w 0x18c039806b039a 0x72c01b80cf0256 0x3222035c03d002a 0x1ac039c62b0206)) (q (w 0x1a40674083807a 0x40c041803701ee 0x71446c4083807a 0x33c10886811d9e) (w 0x7340378037052e 0x4ac01e806b0106 0x2fca01ec01500c6 0x1a0470685a502e6))))) (q (q (q (q (w 0x18c0a381c50cfe 0x221200ac03d002a 0x125c4f1803d8182 0x362a035c1f71132) (w 0x278c07282d313f6 0x7dc3f0806b019e 0x34cc1b0810680d7 0x6b43a081b505be)) (q (w 0x14b412e888d07e2 0x135c5868417034a 0x33e4548828108d6 0x324440879f0686) (w 0x125c23281010206 0xae444281cb019e 0x9b402a805110c6 0x125c440807d0b1e))) (q (q (w 0x5405280cf13f2 0x1ac1ab80050256 0x22640958005002a 0x83c0b5824880d7) (w 0x125c171806680fb 0x1ca40364067819e 0x1302036c40d0fc6 0x144005808502fa)) (q (w 0x4241ef84650fbe 0x19c3f181010156 0x33c24b841903ee 0x15402840098012) (w 0x4245ce87df04da 0x242c784190496 0x2e740364009819e 0x54002812b0012)))) (q (q (q (w 0x12400a8c8100d6 0xd2453c400980d6 0xee01d84188017 0x10ba024cb9d0029) (w 0x14653288b10a96 0x2600a803b0011 0x540fb89df1c05 0x96401f80988077)) (q (w 0x540e584190076 0x15602e87fa8077 0x221202ec9db0029 0x1f84033c79f019a) (w 0x3bea035c0cf1132 0x1ac0518599141a 0x24095889900ba 0x3a44036403b8076))) (q (q (w 0xc2c2cc88b5019e 0x4ac01d804900aa 0x922002c009000a 0x383433f81730b4a) (w 0x51c03181c50d02 0x124002801503ee 0x146c0888530800b 0x561ab80ce8013)) (q (w 0x2201dc34300a5 0x166c0054049891a 0x93c095400b892a 0x600081ca80a7) (w 0x84411b4055800a 0x276c03c882680bb 0x18e02e80cf0256 0x5c1ae8beb0e45)))))) (q (q (q (q (q (w 0x1d2200bcbd917a2 0x1ae0b787eb1e3e 0xf4c2468cf91109 0x163c00b806b10c6) (w 0x174067800b00c6 0x15c4044888d00c2 0x1e7c4ed882705f2 0x4ac44c888104ea)) (q (w 0x5e002802500aa 0x2efc65e864b024d 0x2cc13e841b0e16 0x176002812b00c2) (w 0xd4459e80870469 0x2efa031c64b0572 0x9f420d870b024e 0x191c2e7868c80d7))) (q (q (w 0x1740e8806300d6 0x32c0a68beb0356 0x146c02b879f1102 0x4ac00285630016) (w 0x38ac78f80b880bb 0x2cc77d864b06a2 0x146c3cf888100c2 0x4ac00285630016)) (q (w 0x3c7c031406180ba 0x74416a82c310c6 0x2c02e80610392 0x1e7c440851b0ac6) (w 0x176002812b00ae 0x2cc540848f0f31 0x15bc67c83430016 0x2e095879f110a)))) (q (q (q (w 0x5846fc859300d5 0x32c5f58777110a 0x4ac02b879f1102 0x14044888d065a) (w 0xb54161822480c3 0x2c0e481d100c2 0x224446805d065a 0x22005c0050256)) (q (w 0x242004c12b13ea 0x1fac7158f1f04f2 0xcb479288631da6 0x5f40d380850012) (w 0x15bc0a9815502ce 0x37bc442833d1d4a 0x33c051821107fe 0x1e7c44081030016))) (q (q (w 0x4ac02b8089111a 0x140128899000a 0x2212004c055002e 0x14c004400b81d6) (w 0x2b441204017800a 0x19946be80a680a7 0x33c00280a30256 0x4aa004c0170012)) (q (w 0x225400bc0051afa 0x17620380fc80ab 0x2400280250465 0x103407580be80c3) (w 0x268c0674063800a 0x33a031c1f700c6 0x209c44281c1005a 0x18c03b801705f2))))) (q (q (q (q (w 0x2400283c304ea 0x12c09580610b32 0x4ac01b80668013 0x141e1800900c2) (w 0x14c50b40098096 0x1406786650146 0x26004812b00c2 0x26004805500c1)) (q (w 0x5e49782431119 0x72a005c00b0009 0xde002802d81d6 0x31846c6814b0d05) (w 0x2264263826d02ee 0x209c00489f9028e 0xf2029c00501d6 0xf624b812b05c6))) (q (q (w 0x41437e87390619 0x105c014888d07e2 0xd0c11e846b161a 0x209c440803d0016) (w 0x4ac31580eb0012 0x125c01b80050c7e 0x111c2ae400b80a6 0x5c4314029899e)) (q (w 0x2214094888c802f 0x15b41b787b2806f 0xf60048005002e 0xda021c44f0085) (w 0xde0028275017a 0x10c01b80bd0079 0xde068800504ea 0x1f6c41380f700d1)))) (q (q (q (w 0xde03f80370012 0x2b201ec221029d 0x197c0074043817a 0x27c400b400f8026) (w 0x7dc13a862b05d6 0x22c0278005006e 0x4c02180048027 0x14000808b009e)) (q (w 0x106c12e81dc8027 0x47a00bcaa9005e 0x2cf476987eb01de 0xf2017c92f18d2) (w 0x99c0a6822d0272 0x2ac442403788ee 0xbc43180370b1e 0x27e4440848d0926))) (q (q (w 0x4ac11981010c7e 0x3ac4138b9d04ea 0x10e0098009000a 0x3b4c017847b18a1) (w 0xdc109855280ab 0x85c02d805510c6 0x19bc2c7826704da 0x18fc4fc88810086)) (q (w 0x9d409582330202 0x4c0758827173a 0x8d201bc0050012 0x1ca021cb3d1812) (w 0x9d400981f701d6 0xf202ac037000a 0x3084023403d829a 0x3182023c2c308ee))))))) (q (q (q (q (q (q (w 0x34c0aa868300b6 0x15fc09887b280c3 0x34c03089d9029e 0x3ac00488990436) (w 0x15407080050026 0x14bc1a8820480c3 0x3142031c1cf0a5a 0x1471587eb0176)) (q (w 0xdc31f80678012 0x1840958591000a 0x384069814f0242 0x218c02f807100aa) (w 0x15c4002801301d6 0x19a034c12b006e 0x143f58ed31496 0x18c02f859118aa))) (q (q (w 0x3ac440879f0c7e 0x15c400280610026 0x5a035c12b006e 0x2f64566835109e2) (w 0x1a4246806b0a36 0x1e7c440857100c6 0xdc62a80550206 0x4ac03085910c7e)) (q (w 0x1400980eb10c6 0x14b4297852a802f 0x1eca031c571039e 0x8541098bb1043e) (w 0x15c40318047007a 0x3154070879f1102 0x4ac2c7863f006e 0xb0c02a800900c2)))) (q (q (q (w 0x1400980eb002e 0x160c0738192802f 0x22040b787eb18a2 0x10a023c0050c7e) (w 0x147415a87250446 0x14e42998d59069a 0x2204004804700be 0x316431f8c550f3e)) (q (w 0x142b88b270926 0x4cc00740438256 0x10c431400f807a 0x53c02d8121001e) (w 0x2c9c24680d302aa 0x4c0758009002e 0x18402a80e1006e 0x3e00980cf000a))) (q (q (w 0x3c00280130059 0x2e206800b001f 0x72c2b8803b1109 0x3ac09588810f3e) (w 0x2c0078005081a 0x14206802c8017 0xb0c1eb805c8027 0x5e06988630be2)) (q (w 0x2044428cb300cd 0x2cf4552816f1e3e 0x223400b864b0fd6 0x7dc039808904ea) (w 0x4ac00780530ae2 0x1420680eb0026 0x322c13e400b8016 0x119418685970e6a))))) (q (q (q (q (w 0x240958673164e 0x4e002863f001e 0x38ac7698279030d 0x5e002800f0fd6) (w 0x4e09584650026 0x4ec2998023069d 0x1cd439f827d0a3a 0x8e005812b0e66)) (q (w 0x3bc62883fd16d1 0x2cf400b85830142 0x18fc00582b90fd6 0x5e002800f00ae) (w 0x371c0dc85d11a41 0x8c3a1827d06c2 0x28a418687330e6a 0x3c02b80890012))) (q (q (w 0x182c0614023800a 0xb60958535015e 0x74c00381b10ddd 0x18fc0058009005a) (w 0xb6002800f0256 0xb7c04b801d0225 0xe3c0f4829f0072 0x3c09580570012)) (q (w 0x3482001c003000a 0xe00280031826 0x6600c801f0225 0xb4001860b0a6a) (w 0x1431f812b0d1e 0x1cb438f871b0346 0x371c0ae400383de 0x1d0c1b080030036)))) (q (q (q (w 0x68c27a84f70e7e 0x8c2c8866d0d1e 0x4ac044863f0016 0x124400b8499000a) (w 0x183a001c00f0026 0x74c00381b10de6 0x2c004834f0a6e 0x3fc00240078256)) (q (w 0x6429b401d801e 0x1474003801d0036 0x1ce439f871704fa 0x28a418687330e6a) (w 0x22431f800b0012 0x124400b8499000a 0xc2b7800f0026 0x48c61e40038256))) (q (q (w 0x1e002800b114e 0x92c05181591bdd 0x4e00580cf0012 0x5e413804d1049) (w 0x24014807d0025 0x5a009c00b019e 0x240098827016a 0x40c2c7800b019e)) (q (w 0x1401288988027 0x240208826802f 0x6613a8017173a 0x3c10581470026) (w 0x4e00b862b000a 0x33c05e879f0005 0x6400980170016 0x2c01f4003800a)))))) (q (q (q (q (q (w 0xaf4627834a8027 0x68c60981df04ee 0x348478f81d50e92 0x1400785711e76) (w 0x5c09585970b22 0x13c13a401b8006 0x6c593848d0026 0x2c06780030c5a)) (q (w 0x52001c005002e 0x2c06780bd0016 0x31b2009c0050032 0x2f446ea8bc5008a) (w 0x140f0800f0256 0x165c009862d0056 0x158c28d80170b22 0x2c9a009c12b0006))) (q (q (w 0x2c06780a30092 0x4ac2b18017000a 0x43a001c0030026 0x83426386830c32) (w 0x19941088025176a 0x3c00480050006 0x1c315800b019e 0xf54001c0050002)) (q (w 0xa844ec89e8800b 0x14ea003c0a315a2 0x191437c8337091a 0x28c4ec82a1000e) (w 0x14f400140078006 0x28c0868d8c8013 0x283474888628017 0x100437480f4801f)))) (q (q (q (w 0xa844ec88088027 0x5e6dc8002802b 0x5200cc63301f1 0x392a00ac7fb01ca) (w 0x6e0018543016e 0x5600580070029 0xa00ec5af0005 0xd4c001401f84c6)) (q (w 0x962dd80028047 0xa014c5b10005 0x16a4001402b8a82 0xde1378002805b) (w 0xa01cca8f0005 0x2fa4001403b813a 0xfe4bc8002807b 0xa020ce4b0005))) (q (q (w 0x604001404396aa 0x11e0bd8002808b 0x3d2001c0310005 0x4bc1b183ff0c66) (w 0x8c2a7858700ca 0x4025802b0012 0x26fc00680c90c56 0x79c245400d8642)) (q (w 0x8ac1cd84690262 0x8e20181bb02d6 0xfc023820d0d01 0x2401680410952) (w 0x312018c0150056 0x102024c401089e 0x11c2a88049007a 0x189444640498962))))) (q (q (q (q (w 0x1240b28363017a 0x102018c0150062 0x24015802d0026 0x540df8013808e) (w 0x4c00680318062 0xba2006c0310642 0x1a0a009c157037a 0x4c0b44031808e)) (q (w 0x7400180310952 0xe00689a3002a 0x19fc012802d02d1 0x11c001820d19ca) (w 0x5400680d7002a 0xffc07280188007 0x54023800d08a6 0x2da009c003037e))) (q (q (w 0x2e0c1cd4019805a 0x7602384010dd2 0x11c02880250035 0x6fc00e804101ca) (w 0x84400689a30032 0xc00a801306c6 0xc19089be8007 0x2cc2001c043001a)) (q (w 0xcf42c7849715f6 0x2cea006c02b0012 0x9473b40138072 0x560238683007a) (w 0xb5406580131abd 0xfbc03a808c8027 0x2e00582748033 0x1142fc83b50031)))) (q (q (q (w 0xc00f80370496 0x90416180128033 0x6424b8665197e 0x82c00580cf002e) (w 0x4b4000862b0cca 0x600580270002 0x2c000803f01e1 0xac6b3899e8003)) (q (w 0x198409982d50196 0x220401788630586 0x22009c21308da 0x63400982490052) (w 0x8cc31f80cf04ea 0x5c00580270002 0x60058487000a 0x3a002c0051129))) (q (q (w 0x1f84004858f0246 0x3064108803a8017 0x2c44c400f912a 0x160028001001e) (w 0x5fc44681290005 0x4002807b110a 0x2262002c0030fc2 0x14067806f001a)) (q (w 0x4e401a400b8002 0x440cf81db0bde 0x346c0ad400d8002 0x9240dd800d0316) (w 0x5c0b680090052 0x1406787e10192 0x2254000800b033e 0x28c08680038006))))))))) (q (q (w 0x260368002800b 0x2764011400b800a 0x2c3fd8211002a 0x18ac00080a3000a) (w 0x400480588003 0x262000c043000a 0x262002c001000a 0xc00080050042)) (w 0xb1416380328003 0x10c0008007021e 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h14 h27 h28 h31 h44 h56 h58 h59 h64 h66 h82 h90 h94 h96 h100 h113 h116 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3961 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z991 u28 28) u148 148),(R u121 Z2096 121),(R Z2911 u116 116)⟩,⟨⟨(R u71 Z332 71),(R Z4065 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1167 71),(R u101 Z2307 101),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R Z545 u91 91),Z4130,(R Z545 u91 91),(R Z545 u91 91)⟩,(R Z1497 u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3425⟩,⟨Z765,(R u37 Z1876 37),(R u37 Z2714 37),Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3979 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1041,Z2154,(R u121 Z3027 121)⟩,⟨⟨(R u71 Z365 71),Z4082,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1205 u56 56),(R Z2354 u14 14),Z3258⟩,⟨⟨Z599,Z4146,Z599,Z599⟩,(R (R (R Z1627 u28 28) u31 31) u160 160),(R u57 Z2499 57),Z3519⟩,⟨(R Z805 u96 96),(R u101 (R Z1904 u69 69) 101),(R Z2777 u56 56),(R Z3910 u96 96)⟩⟩,⟨⟨⟨Z158,Z3997,Z158,Z158⟩,Z1076,Z2201,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z421 65),Z4098,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1254 57),Z2375,(R Z3313 u96 96)⟩,⟨⟨Z682,(R Z4162 u56 56),Z682,Z682⟩,Z1724,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3644⟩,⟨(R u65 Z854 65),(R u101 Z1939 101),Z2799,Z3927⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4016,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1112,Z2268,(R u121 Z3150 121)⟩,⟨⟨(R u90 Z478 90),Z4114,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2409,Z3352⟩,⟨(R u7 Z720 7),Z1791,(R Z2646 u113 113),Z3742⟩,⟨Z924,Z2029,Z2837,(R Z3945 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3967 u14 14),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z996 u28 28) u148 148),(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z338 7),(R Z4069 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1174 71),(R u101 Z2320 101),Z3225⟩,⟨⟨Z551,Z4134,Z551,Z551⟩,Z1509,Z2472,Z3445⟩,⟨Z777,(R u37 Z1883 37),(R u101 Z2736 101),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3985,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1049 u5 5),(R Z2164 u122 122),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z369 71),Z4086,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1215,Z2361,Z3262⟩,⟨⟨Z626,Z4150,Z626,Z626⟩,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2541,Z3545⟩,⟨(R Z810 u96 96),(R u37 Z1908 37),Z2784,Z3914⟩⟩,⟨⟨⟨Z163,Z4003,Z163,Z163⟩,Z1081,Z2220,(R u57 Z3117 57)⟩,⟨⟨Z436,Z4102,Z436,Z436⟩,(R u121 Z1279 121),Z2382,Z3317⟩,⟨⟨Z689,Z4166,Z689,Z689⟩,Z1729,Z2606,Z3663⟩,⟨Z871,Z1958,Z2804,(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4053 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1126 u94 94),(R Z2274 u100 100),Z3167⟩,⟨⟨(R Z488 u66 66),Z4118,(R Z488 u66 66),(R Z488 u66 66)⟩,Z1440,Z2420,Z3380⟩,⟨(R u71 Z736 71),Z1819,Z2655,Z3750⟩,⟨Z940,Z2052,Z2856,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3971 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1019 u82 82) u116 116),Z2124,(R u121 Z2935 121)⟩,⟨⟨(R u7 Z342 7),(R Z4073 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1183,Z2332,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4138,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R Z1526 u14 14) u26 26),Z2483,Z3472⟩,⟨(R Z782 u14 14),(R u101 Z1890 101),Z2758,(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3989,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1054,(R Z2169 u122 122),Z3097⟩,⟨⟨(R u1 Z389 1),Z4090,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1227,Z2367,Z3293⟩,⟨⟨Z632,(R Z4154 u56 56),Z632,Z632⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u58 58) u178 178),Z3599⟩,⟨(R u1 Z819 1),(R u37 Z1913 37),Z2791,Z3919⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4008,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1091,Z2252,(R u121 Z3132 121)⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4106 u100 100),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2388,Z3321⟩,⟨(R Z702 u94 94),Z1735,(R (R Z2616 u59 59) u179 179),Z3670⟩,⟨Z883,(R u37 (R u7 Z1974 7) 37),Z2821,Z3935⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4057,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1132 7),(R u37 Z2281 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z497,Z4122,Z497,Z497⟩,(R (R Z1470 u31 31) u157 157),Z2434,Z3386⟩,⟨(R u71 Z745 71),(R (R Z1839 u44 44) u164 164),Z2662,Z3756⟩,⟨(R Z964 u91 91),Z2064,Z2889,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3975 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1025,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z361 71),(R Z4077 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1194,Z2343,Z3247⟩,⟨⟨Z591,Z4142,Z591,Z591⟩,(R (R Z1601 u91 91) u96 96),Z2487,Z3495⟩,⟨Z795,(R u101 Z1896 101),Z2771,Z3902⟩⟩,⟨⟨⟨Z152,Z3993,Z152,Z152⟩,Z1067,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u1 Z402 1),Z4094,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2371,Z3301⟩,⟨⟨(R Z647 u69 69),(R Z4158 u56 56),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2567 u58 58) u178 178),Z3604⟩,⟨(R u1 Z830 1),(R u101 Z1934 101),Z2795,Z3923⟩⟩,⟨⟨⟨Z289,Z4012,Z289,Z289⟩,(R Z1099 u150 150),Z2259,(R u121 Z3142 121)⟩,⟨⟨Z470,(R (R Z4110 u56 56) u100 100),Z470,Z470⟩,(R u27 Z1355 27),Z2401,Z3325⟩,⟨(R u7 Z707 7),Z1765,(R (R Z2642 u113 113) u116 116),Z3696⟩,⟨Z918,(R u101 (R u71 Z2000 71) 101),(R Z2830 u56 56),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4061 u56 56),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1148 7),(R u37 Z2290 37),Z3186⟩,⟨⟨(R u27 Z512 27),Z4126,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1487,Z2444,Z3413⟩,⟨(R u71 Z751 71),(R (R Z1844 u44 44) u164 164),(R u37 Z2703 37),Z3816⟩,⟨Z971,(R u57 Z2076 57),(R Z2907 u116 116),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3964 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z992 u28 28) u148 148),(R u121 Z2100 121),(R u57 Z2923 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4066 u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1169 71),(R u101 Z2310 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z546,Z4131,Z546,Z546⟩,(R Z1498 u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3427⟩,⟨Z768,(R u37 Z1879 37),(R u37 Z2716 37),Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3980,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1046 u5 5),Z2156,(R u121 Z3028 121)⟩,⟨⟨(R u71 Z366 71),Z4083,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1206 u56 56),Z2356,Z3259⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z4147,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u57 Z2503 57),Z3522⟩,⟨(R Z807 u96 96),Z1905,Z2780,Z3911⟩⟩,⟨⟨⟨Z159,Z3998,Z159,Z159⟩,Z1077,Z2217,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z424 65),Z4099,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 (R u90 Z1268 90) 121),Z2376,(R Z3314 u96 96)⟩,⟨⟨Z683,(R Z4163 u56 56),Z683,Z683⟩,Z1726,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3645⟩,⟨(R (R Z859 u82 82) u113 113),(R u101 Z1940 101),Z2801,Z3928⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4050 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1118,(R Z2270 u100 100),Z3155⟩,⟨⟨Z479,Z4115,Z479,Z479⟩,(R u90 Z1434 90),Z2411,Z3353⟩,⟨(R u7 Z723 7),(R Z1813 u100 100),Z2649,Z3743⟩,⟨(R u27 Z926 27),(R Z2034 u56 56),Z2841,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3968 u14 14) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,Z2112,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z339 7),(R Z4070 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1175 71),Z2325,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z557,Z4135,Z557,Z557⟩,Z1515,Z2474,Z3446⟩,⟨Z778,(R u37 Z1885 37),(R u101 Z2742 101),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3986,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1050,(R Z2166 u122 122),Z3052⟩,⟨⟨(R u71 Z370 71),Z4087,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1220,Z2362,Z3263⟩,⟨⟨Z628,Z4151,Z628,Z628⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2547,Z3548⟩,⟨Z811,(R u37 Z1910 37),Z2786,(R Z3915 u100 100)⟩⟩,⟨⟨⟨Z164,Z4004,Z164,Z164⟩,Z1083,Z2221,(R u57 Z3118 57)⟩,⟨⟨Z440,(R Z4103 u100 100),Z440,Z440⟩,(R u121 Z1280 121),Z2383,Z3318⟩,⟨⟨Z696,Z4167,Z696,Z696⟩,Z1730,Z2607,Z3665⟩,⟨Z876,(R u37 (R u7 Z1962 7) 37),Z2805,(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4054,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1127 u82 82) u94 94),(R Z2275 u100 100),Z3168⟩,⟨⟨Z493,Z4119,Z493,Z493⟩,(R (R Z1445 u91 91) u96 96),Z2421,Z3382⟩,⟨(R u71 Z739 71),Z1822,Z2656,Z3752⟩,⟨Z944,Z2053,Z2858,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3972 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1020 u82 82) u116 116),Z2126,(R u121 Z2937 121)⟩,⟨⟨(R u7 Z343 7),(R Z4074 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1184,Z2335,Z3239⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4139,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1594,Z2484,Z3475⟩,⟨Z785,(R u101 Z1891 101),Z2760,Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3990,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1056,Z2170,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u1 Z395 1),Z4091,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1229 u96 96),Z2368,Z3295⟩,⟨⟨Z635,Z4155,Z635,Z635⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u58 58) u178 178),Z3601⟩,⟨(R u1 Z823 1),(R u37 Z1915 37),Z2792,Z3920⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4009,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1094,Z2253,(R u121 Z3136 121)⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z4107 u100 100),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2389,Z3322⟩,⟨(R Z703 u94 94),Z1755,(R (R Z2618 u59 59) u179 179),Z3689⟩,⟨(R Z885 u26 26),(R u101 (R u71 Z1988 71) 101),Z2824,Z3936⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4058,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1135 7),(R u37 Z2284 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u27 Z499 27),Z4123,(R u27 Z499 27),(R u27 Z499 27)⟩,(R (R Z1471 u31 31) u157 157),Z2435,Z3388⟩,⟨(R u71 Z746 71),(R (R Z1840 u44 44) u164 164),Z2663,Z3757⟩,⟨(R Z968 u91 91),(R u57 Z2067 57),Z2900,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3976 u14 14) u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1028,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z362 71),(R Z4078 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1196,Z2346,Z3254⟩,⟨⟨Z593,(R Z4143 u56 56),Z593,Z593⟩,(R (R Z1602 u91 91) u96 96),(R u57 Z2490 57),Z3496⟩,⟨Z797,(R u101 Z1898 101),Z2772,Z3907⟩⟩,⟨⟨⟨Z155,Z3994,Z155,Z155⟩,(R Z1072 u69 69),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R Z410 u137 137),(R Z4095 u56 56),(R Z410 u137 137),(R Z410 u137 137)⟩,(R u57 (R u27 Z1250 27) 57),Z2372,Z3302⟩,⟨⟨(R Z651 u69 69),Z4159,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3613⟩,⟨(R Z833 u145 145),(R u101 Z1936 101),Z2796,Z3924⟩⟩,⟨⟨⟨Z293,(R Z4013 u56 56),Z293,Z293⟩,(R Z1100 u150 150),Z2261,(R u121 Z3143 121)⟩,⟨⟨(R u90 Z472 90),(R Z4111 u100 100),(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2404,Z3327⟩,⟨(R u7 Z710 7),Z1773,(R (R Z2643 u113 113) u116 116),Z3701⟩,⟨(R u27 Z919 27),Z2011,Z2833,Z3940⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4062,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1151 u31 31) u151 151),(R u37 Z2291 37),Z3187⟩,⟨⟨Z515,Z4127,Z515,Z515⟩,(R Z1494 u94 94),Z2450,Z3415⟩,⟨Z754,(R u37 Z1873 37),(R u37 Z2706 37),Z3820⟩,⟨Z973,(R u57 Z2080 57),(R Z2908 u116 116),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3965 u14 14) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z994 u28 28) u148 148),(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨⟨Z334,(R (R Z4067 u96 96) u100 100),Z334,Z334⟩,(R u71 Z1171 71),(R u101 Z2311 101),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z547,Z4132,Z547,Z547⟩,Z1502,Z2462,Z3441⟩,⟨Z775,(R u37 Z1880 37),(R Z2722 u181 181),Z3854⟩⟩,⟨⟨⟨Z88,Z3983,Z88,Z88⟩,(R Z1047 u5 5),Z2158,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z367 71),Z4084,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1209,Z2358,Z3260⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4148,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u57 Z2506 57),Z3524⟩,⟨(R Z808 u96 96),(R u37 Z1906 37),Z2781,Z3912⟩⟩,⟨⟨⟨Z160,Z4001,Z160,Z160⟩,Z1078,Z2218,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z430 65),Z4100,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 (R u90 Z1270 90) 121),Z2377,(R Z3315 u96 96)⟩,⟨⟨Z685,(R Z4164 u56 56),Z685,Z685⟩,Z1727,Z2594,Z3651⟩,⟨Z865,(R u101 Z1941 101),Z2802,Z3929⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4051,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1123 u82 82) u94 94),(R Z2271 u100 100),Z3158⟩,⟨⟨(R u90 Z482 90),Z4116,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u90 Z1435 90),Z2414,Z3359⟩,⟨(R (R Z728 u31 31) u143 143),(R Z1814 u100 100),Z2650,Z3745⟩,⟨(R u27 Z932 27),(R Z2035 u56 56),Z2843,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3969 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1004,Z2117,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z340 7),(R Z4071 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1177,Z2329,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4136 u56 56),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R (R Z1521 u14 14) u26 26),Z2480,Z3449⟩,⟨(R Z779 u14 14),(R u37 (R Z1888 u5 5) 37),(R Z2748 u113 113),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3987 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1051,(R Z2167 u122 122),Z3085⟩,⟨⟨Z386,Z4088,Z386,Z386⟩,Z1221,Z2365,Z3291⟩,⟨⟨Z629,Z4152,Z629,Z629⟩,Z1659,Z2548,Z3551⟩,⟨(R u1 Z814 1),(R u37 Z1911 37),Z2788,(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z184,(R Z4005 u100 100),Z184,Z184⟩,Z1087,Z2222,(R u57 Z3123 57)⟩,⟨⟨Z444,(R Z4104 u100 100),Z444,Z444⟩,(R u90 Z1317 90),Z2385,Z3319⟩,⟨(R Z699 u94 94),Z1732,Z2613,Z3666⟩,⟨Z877,(R u37 (R u7 Z1971 7) 37),Z2806,Z3933⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4055,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1128 u82 82) u94 94),Z2276,Z3178⟩,⟨⟨Z494,Z4120,Z494,Z494⟩,Z1447,Z2430,Z3384⟩,⟨(R u71 Z740 71),Z1831,Z2657,Z3753⟩,⟨Z947,Z2057,Z2887,Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z3973 u14 14),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R (R Z1022 u82 82) u116 116),Z2135,(R u121 Z2938 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4075 u56 56) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1187,Z2340,Z3244⟩,⟨⟨Z582,Z4140,Z582,Z582⟩,Z1595,Z2485,Z3488⟩,⟨Z788,(R u101 Z1892 101),Z2762,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3991,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1058,Z2188,(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u1 Z398 1),Z4092,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1233 u96 96),Z2369,Z3296⟩,⟨⟨Z637,Z4156,Z637,Z637⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u58 58) u178 178),Z3602⟩,⟨(R u1 Z827 1),(R u101 Z1932 101),Z2793,Z3921⟩⟩,⟨⟨⟨Z287,Z4010,Z287,Z287⟩,(R Z1097 u150 150),Z2255,(R u121 Z3137 121)⟩,⟨⟨Z467,(R Z4108 u100 100),Z467,Z467⟩,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2392,Z3323⟩,⟨(R Z704 u94 94),(R (R Z1760 u66 66) u100 100),(R (R Z2619 u59 59) u179 179),Z3690⟩,⟨(R Z889 u26 26),(R u101 (R u71 Z1997 71) 101),(R Z2827 u56 56),Z3937⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4059,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1139 7),(R u37 Z2285 37),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R u27 Z503 27),(R Z4124 u56 56),(R u27 Z503 27),(R u27 Z503 27)⟩,(R Z1472 u157 157),Z2437,Z3390⟩,⟨(R u71 Z748 71),(R (R Z1842 u44 44) u164 164),Z2667,Z3774⟩,⟨(R Z969 u91 91),(R u57 Z2070 57),Z2905,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3977 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1032,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u71 Z363 71),(R Z4079 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1199,(R Z2351 u14 14),Z3255⟩,⟨⟨Z594,Z4144,Z594,Z594⟩,(R (R Z1604 u91 91) u96 96),(R u57 Z2493 57),Z3501⟩,⟨Z799,(R u101 Z1899 101),Z2773,Z3908⟩⟩,⟨⟨⟨Z156,(R Z3995 u56 56),Z156,Z156⟩,(R Z1073 u69 69),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3105⟩,⟨⟨(R u65 Z415 65),(R Z4096 u56 56),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2373,Z3304⟩,⟨⟨Z679,Z4160,Z679,Z679⟩,Z1712,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3632⟩,⟨(R u65 Z849 65),(R u101 Z1937 101),Z2797,Z3925⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4014,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1105,Z2262,(R u121 Z3144 121)⟩,⟨⟨Z473,(R Z4112 u100 100),Z473,Z473⟩,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2406,Z3328⟩,⟨(R u7 Z714 7),Z1787,(R (R Z2644 u113 113) u116 116),Z3703⟩,⟨Z921,Z2022,Z2834,Z3941⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4063,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1161 71),(R Z2299 u173 173),(R Z3205 u122 122)⟩,⟨⟨Z523,Z4128,Z523,Z523⟩,(R Z1495 u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3417⟩,⟨Z758,(R u37 Z1874 37),(R u37 Z2710 37),Z3821⟩,⟨Z976,Z2086,Z2909,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3966 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z995 u28 28) u148 148),(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z336 7),(R Z4068 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1172 71),(R u101 Z2317 101),Z3211⟩,⟨⟨Z548,Z4133,Z548,Z548⟩,Z1504,Z2463,Z3443⟩,⟨Z776,(R u37 Z1882 37),(R u101 Z2729 101),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3984 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1048 u5 5),Z2161,(R u121 Z3037 121)⟩,⟨⟨(R u71 Z368 71),Z4085,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1212,Z2359,Z3261⟩,⟨⟨(R (R Z623 u5 5) u14 14),(R Z4149 u56 56),(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2511,Z3525⟩,⟨(R Z809 u96 96),(R u37 Z1907 37),Z2783,Z3913⟩⟩,⟨⟨⟨Z161,(R Z4002 u96 96),Z161,Z161⟩,Z1080,Z2219,(R u57 Z3116 57)⟩,⟨⟨(R u65 Z431 65),Z4101,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 (R u90 Z1271 90) 121),Z2379,(R Z3316 u96 96)⟩,⟨⟨Z687,Z4165,Z687,Z687⟩,Z1728,Z2601,Z3661⟩,⟨Z868,Z1957,Z2803,Z3930⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4052,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1124 u82 82) u94 94),(R Z2273 u100 100),Z3166⟩,⟨⟨(R u90 Z485 90),Z4117,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u90 Z1436 90),Z2418,Z3372⟩,⟨(R u71 Z733 71),Z1817,Z2651,Z3746⟩,⟨(R u27 Z935 27),Z2051,Z2855,(R Z3948 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3970 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1018 u82 82) u116 116),Z2122,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u7 Z341 7),(R Z4072 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1182,Z2330,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4137,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R Z1525 u14 14) u26 26),Z2482,Z3469⟩,⟨(R Z780 u14 14),(R u101 Z1889 101),Z2753,(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3988,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1053,(R Z2168 u122 122),Z3088⟩,⟨⟨Z387,Z4089,Z387,Z387⟩,Z1224,Z2366,Z3292⟩,⟨⟨Z631,Z4153,Z631,Z631⟩,(R u37 (R u1 Z1666 1) 37),Z2560,Z3598⟩,⟨(R u1 Z817 1),(R u37 Z1912 37),Z2790,Z3918⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4007,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1089,Z2250,(R u57 Z3124 57)⟩,⟨⟨Z455,(R Z4105 u100 100),Z455,Z455⟩,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2386,Z3320⟩,⟨(R Z701 u94 94),Z1734,(R (R Z2615 u59 59) u179 179),Z3668⟩,⟨Z880,(R u37 (R u7 Z1973 7) 37),Z2817,Z3934⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4056,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1129,(R u37 Z2278 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u27 Z496 27),Z4121,(R u27 Z496 27),(R u27 Z496 27)⟩,(R (R Z1469 u31 31) u157 157),Z2432,Z3385⟩,⟨(R u71 Z742 71),Z1837,Z2661,Z3754⟩,⟨Z956,(R Z2059 u100 100),Z2888,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3974 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1023,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨(R Z360 u136 136),(R Z4076 u96 96),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1193,Z2341,Z3246⟩,⟨⟨Z588,Z4141,Z588,Z588⟩,(R (R Z1600 u91 91) u96 96),Z2486,Z3491⟩,⟨Z791,(R u101 Z1895 101),Z2770,Z3901⟩⟩,⟨⟨⟨Z141,Z3992,Z141,Z141⟩,Z1060,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3101 u122 122)⟩,⟨⟨(R u1 Z401 1),Z4093,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1235,Z2370,Z3298⟩,⟨⟨Z644,Z4157,Z644,Z644⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2566 u58 58) u178 178),Z3603⟩,⟨(R u1 Z828 1),(R u101 Z1933 101),Z2794,Z3922⟩⟩,⟨⟨⟨Z288,Z4011,Z288,Z288⟩,(R Z1098 u150 150),Z2256,(R u121 Z3138 121)⟩,⟨⟨(R u90 Z469 90),(R Z4109 u100 100),(R u90 Z469 90),(R u90 Z469 90)⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2394,Z3324⟩,⟨Z705,(R (R Z1761 u66 66) u100 100),(R (R Z2641 u113 113) u116 116),Z3691⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),(R Z2829 u56 56),Z3938⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4060,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1145 7),(R u37 Z2287 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u27 Z509 27),(R Z4125 u56 56),(R u27 Z509 27),(R u27 Z509 27)⟩,(R (R Z1473 u31 31) u157 157),Z2439,Z3412⟩,⟨(R u71 Z749 71),(R (R Z1843 u44 44) u164 164),Z2700,Z3810⟩,⟨Z970,(R u57 Z2074 57),(R Z2906 u116 116),(R Z3956 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3978 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1034,Z2152,(R u121 Z3026 121)⟩,⟨⟨(R u71 Z364 71),(R Z4080 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1204 u56 56),(R Z2353 u14 14),Z3257⟩,⟨⟨Z596,Z4145,Z596,Z596⟩,Z1620,(R u57 Z2497 57),Z3506⟩,⟨Z802,(R u101 Z1901 101),(R Z2776 u56 56),(R Z3909 u96 96)⟩⟩,⟨⟨⟨Z157,Z3996,Z157,Z157⟩,(R Z1075 u69 69),Z2198,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z418 65),Z4097,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1253 57),Z2374,Z3307⟩,⟨⟨Z680,Z4161,Z680,Z680⟩,Z1723,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3635⟩,⟨(R u65 Z851 65),(R u101 Z1938 101),Z2798,Z3926⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4015,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1106,Z2265,(R u121 Z3149 121)⟩,⟨⟨(R u90 Z476 90),(R Z4113 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2408,Z3351⟩,⟨(R u7 Z716 7),Z1788,(R Z2645 u116 116),Z3706⟩,⟨(R u27 Z922 27),Z2026,Z2836,Z3944⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4064,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1163 71),(R u101 Z2304 101),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R Z540 u91 91),Z4129,(R Z540 u91 91),(R Z540 u91 91)⟩,(R Z1496 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3424⟩,⟨Z764,(R u37 Z1875 37),(R u37 Z2712 37),Z3823⟩,⟨Z982,(R u121 Z2093 121),(R Z2910 u116 116),(R Z3960 u14 14)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
