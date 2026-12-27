import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13893058618) (lf 155653) (lf 155653)) (lf 106114751766697) (lf 8389369947) (lf 3326223)) (node (node (lf 5436219409) (lf 123159664394326) (lf 5436219409) (lf 5436219409)) (lf 140200686117047) (lf 15705358498) (lf 3424585)) (node (lf 10805829783) (lf 7969930299079227113608) (lf 62129856897071) (lf 3482023)) (node (lf 8486285992611741450374) (lf 186923151433810) (lf 8523833451) (lf 12215058456))) (node (node (node (lf 581639) (lf 126456722931776) (lf 581639) (lf 581639)) (lf 20669939748) (lf 139103322218701) (lf 3391773)) (node (node (lf 10256524826167014998022) (lf 138554572243056) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1441187619047604256) (lf 16040911015) (lf 3473749)) (node (lf 2214797329) (lf 6241787981) (lf 9372026984762365821102) (lf 3416479)) (node (lf 58827831894059) (lf 12618104419007622332438) (lf 139104060407996) (lf 12215189544))) (node (node (node (lf 110511187435657) (lf 13893173320) (lf 110511187435657) (lf 110511187435657)) (lf 136351657033880) (lf 105785658223678075989245982) (lf 3195179)) (node (lf 153933775577096) (lf 4899512325) (lf 1925227) (lf 3473761)) (node (lf 1008911880453079192) (lf 647239) (lf 1085498367919587536) (lf 1409159)) (node (lf 8707709976289488437388) (lf 119311441666201) (lf 140203706269886) (lf 12483657786))) (node (node (node (lf 1433745) (lf 15436734566) (lf 1433745) (lf 1433745)) (lf 139100906021037) (lf 1585320401457250336) (lf 3375425)) (node (lf 156132798840844) (lf 1646665) (lf 68727060930637) (lf 3359083)) (node (lf 335909) (lf 132505178579145) (lf 8523800679) (lf 14362001415)) (node (lf 1450033) (lf 1794139) (lf 3547567) (lf 1491011)))) (node (node (node (node (lf 1335431) (lf 126456320278586) (lf 1335431) (lf 1335431)) (lf 132503030833297) (lf 68725987057741) (lf 3227927)) (node (node (lf 14027071633) (lf 138552827412566) (lf 14027071633) (lf 14027071633)) (lf 105015911309471) (lf 195720318058532) (lf 3162443)) (node (lf 12819095707) (lf 8560262142083443753096) (lf 110620845065368920025317422) (lf 3252619)) (node (lf 26940786647049) (lf 120960776315076) (lf 8255135803) (lf 109961363914776))) (node (node (node (lf 1630343) (lf 139650862661696) (lf 1630343) (lf 1630343)) (lf 104465886920854) (lf 1826911) (lf 3457315)) (node (node (lf 118208171548823) (lf 139654889193596) (lf 118208171548823) (lf 118208171548823)) (lf 12953575585) (lf 132506789404873) (lf 3408215)) (node (lf 6509830161) (lf 7315497029) (lf 62129856946225) (lf 3539325)) (node (lf 96218878664867) (lf 999917878962077846) (lf 69826975227967) (lf 109962437656616))) (node (node (node (lf 900812294652502150) (lf 126457259802696) (lf 900812294652502150) (lf 900812294652502150)) (lf 34638576050203) (lf 123710025162911) (lf 3309873)) (node (lf 10805780617) (lf 117111747322053) (lf 16040960235) (lf 3375461)) (node (lf 3422855203) (lf 1695943) (lf 1085498367650955440) (lf 12483354682)) (node (lf 7449485359) (lf 123709622493337) (lf 3195139) (lf 1409103))) (node (node (node (lf 1695903) (lf 16644694136) (lf 1695903) (lf 1695903)) (lf 1564735) (lf 123710025212065) (lf 3506497)) (node (lf 156136825372684) (lf 44535120437257) (lf 132507057873069) (lf 3195245)) (node (lf 11275640994) (lf 123709085524113) (lf 2039929) (lf 15435874311)) (node (lf 35737416572945) (lf 6376087579) (lf 3293449) (lf 14228570196)))) (node (node (node (node (lf 4630585349) (lf 139650460008506) (lf 4630585349) (lf 4630585349)) (lf 132504104607889) (lf 6241820749) (lf 3424537)) (node (node (lf 5570256915) (lf 136354475212896) (lf 5570256915) (lf 5570256915)) (lf 140200551833775) (lf 1892455) (lf 3293515)) (node (lf 14966841503) (lf 1794253) (lf 140203907735787) (lf 3449251)) (node (lf 1333091880732508168) (lf 120960574849172) (lf 208915598884956) (lf 117657945423896))) (node (node (node (lf 40134925950981) (lf 14362001475) (lf 40134925950981) (lf 40134925950981)) (lf 12282306713) (lf 69825498701911) (lf 3309863)) (node (lf 963857191877664902) (lf 565315) (lf 128108608430249) (lf 3539287)) (node (lf 53330676293657) (lf 14832771277) (lf 1657386792662171696) (lf 3441023)) (node (lf 1053937981860438178) (lf 123709622509781) (lf 14093884496544902529086) (lf 117659019165736))) (node (node (node (lf 112711552868493) (lf 139651399532616) (lf 112711552868493) (lf 112711552868493)) (lf 105016045559963) (lf 140202699579551) (lf 3424565)) (node (lf 3959644179) (lf 56630687899719) (lf 16040943787) (lf 3506533)) (node (lf 11476983971) (lf 62128917192781) (lf 974899) (lf 1105987)) (node (lf 7449468967) (lf 136904298930377) (lf 3285391) (lf 15033794656))) (node (node (node (lf 1140957193) (lf 17047347326) (lf 1140957193) (lf 1140957193)) (lf 69823350956079) (lf 8302034753247350751392) (lf 3195205)) (node (lf 4228128799) (lf 1477224663142137864) (lf 132507057627309) (lf 3244399)) (node (lf 10846892702916925472774) (lf 6107603027) (lf 25233924214) (lf 16643981319)) (node (lf 11215908654132681310224) (lf 14967070875) (lf 3244301) (lf 16107618416)))) (node (node (node (node (lf 1105927) (lf 13893107776) (lf 1105927) (lf 1105927)) (lf 3959840803) (lf 139103322218715) (lf 3195163)) (node (node (lf 17044108140563) (lf 136354877866086) (lf 17044108140563) (lf 17044108140563)) (lf 1581121) (lf 1612349146650951718) (lf 3227987)) (node (lf 6509830175) (lf 1925339) (lf 140203773485287) (lf 3187075)) (node (lf 11879653513) (lf 65426780905495) (lf 16980476092) (lf 136349643374616))) (node (node (node (lf 40134926082057) (lf 16643981379) (lf 40134926082057) (lf 40134926082057)) (lf 16711688361) (lf 52232909938719) (lf 3424553)) (node (lf 1261025489527685128) (lf 46734412161093) (lf 136904835670185) (lf 3342687)) (node (lf 123705863905425) (lf 15906611405) (lf 132507192107217) (lf 10201653272)) (node (lf 130304812884133) (lf 123709622509769) (lf 140203773386943) (lf 136350717116456))) (node (node (node (lf 385055) (lf 14362992726) (lf 385055) (lf 385055)) (lf 103366643761306) (lf 1585320401457348688) (lf 3359035)) (node (lf 10404369013426501148690) (lf 127008023060679) (lf 68727060930667) (lf 3424615)) (node (lf 2751766563) (lf 62128917192721) (lf 1666398940255895602) (lf 1105999)) (node (lf 16040452267) (lf 9150593986187843240136) (lf 3416479) (lf 16912842876))) (node (node (node (lf 3288473609) (lf 131955623329876) (lf 3288473609) (lf 3288473609)) (lf 11732417495893935505438) (lf 1013430876934635680) (lf 3227975)) (node (lf 4228112407) (lf 128107132035271) (lf 1957999) (lf 3375473)) (node (lf 127005338443943) (lf 6107586579) (lf 8523849851) (lf 17046683655)) (node (lf 132503030849709) (lf 68725987057755) (lf 3211535) (lf 105565599039546))))) (node (node (node (node (node (lf 548869) (lf 116560715481146) (lf 548869) (lf 548869)) (lf 132503030833321) (lf 53332555767885) (lf 3358995)) (node (node (lf 10805715081) (lf 126458199326806) (lf 10805715081) (lf 10805715081)) (lf 140200686117039) (lf 7315431461) (lf 3457353)) (node (lf 12819112095) (lf 8560226109437932765320) (lf 69826572574767) (lf 3539313)) (node (lf 1384489) (lf 186922681647172) (lf 8523833435) (lf 102264782405656))) (node (node (node (lf 1122439) (lf 131954281152576) (lf 1122439) (lf 1122439)) (lf 2523172) (lf 139103053717709) (lf 3440925)) (node (node (lf 84023517438318590189256710) (lf 139654083887216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1441187619047604256) (lf 15503777959) (lf 3490133)) (node (lf 4362346521) (lf 7315529805) (lf 9372022478413690945710) (lf 3441021)) (node (lf 58827831861283) (lf 12618104422856248573974) (lf 2089087) (lf 102265856147496))) (node (node (node (lf 110512261177481) (lf 116561655005256) (lf 110512261177481) (lf 110512261177481)) (lf 1116998272919339160) (lf 123710025195735) (lf 3309867)) (node (lf 10268893333) (lf 5704884293) (lf 7449976939) (lf 3490145)) (node (lf 1008911880453030032) (lf 778319) (lf 1085498367919587504) (lf 1490951)) (node (lf 3288719403) (lf 136903762043033) (lf 140203706269886) (lf 12886310976))) (node (node (node (lf 1302663) (lf 16107044943) (lf 1302663) (lf 1302663)) (lf 139101174472877) (lf 1585320401323032608) (lf 3408193)) (node (lf 1279072873855795212) (lf 44535120453701) (lf 8389501005) (lf 3391851)) (node (lf 2751766533) (lf 132506252353741) (lf 8523800663) (lf 14362402902)) (node (lf 35737416622121) (lf 6376104027) (lf 3178761) (lf 13423263816)))) (node (node (node (node (lf 1327238) (lf 131953878499386) (lf 1327238) (lf 1327238)) (lf 106114751733905) (lf 6510321741) (lf 3277079)) (node (node (lf 14027202705) (lf 139652339056726) (lf 14027202705) (lf 14027202705)) (lf 140200551866551) (lf 23891312676) (lf 3195211)) (node (lf 14966579355) (lf 876611) (lf 110621361578709332567638062) (lf 3375481)) (node (lf 10920688686960707141640) (lf 990910679573102740) (lf 2072701) (lf 10201194520))) (node (node (node (lf 1122313) (lf 13422362691) (lf 1122313) (lf 1122313)) (lf 12953510057) (lf 53332690034775) (lf 3162407)) (node (lf 118209782161559) (lf 12953559217) (lf 132506789404841) (lf 3424599)) (node (lf 6510092321) (lf 5167947789) (lf 62129856716849) (lf 3359103)) (node (lf 102816082665643) (lf 122060287959190) (lf 69826975096895) (lf 11274936360))) (node (node (node (lf 1155085) (lf 131954818023496) (lf 1155085) (lf 1155085)) (lf 11585104751532957909034) (lf 140202833862815) (lf 3326257)) (node (lf 7969714099905612644488) (lf 13691846853) (lf 1941739) (lf 3391845)) (node (lf 10699336765825203077155) (lf 1827023) (lf 1085497268139327664) (lf 12885426183)) (node (lf 4228243499) (lf 136903762026697) (lf 3227907) (lf 1695916))) (node (node (node (lf 1695919) (lf 16912449615) (lf 1695919) (lf 1695919)) (lf 35738356244527) (lf 123710025113761) (lf 3522881)) (node (lf 156136825421836) (lf 1477224663142154308) (lf 139104127639725) (lf 3309933)) (node (lf 1368103) (lf 132505178546321) (lf 25233924214) (lf 15436144742)) (node (lf 62126769446953) (lf 104576584825608357357961242) (lf 3326217) (lf 14362787926)))) (node (node (node (node (lf 2483134469) (lf 12885450816) (lf 2483134469) (lf 2483134469)) (lf 483379) (lf 8389369941) (lf 3473689)) (node (node (lf 10109185075051814371347) (lf 138553498501216) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 140200551833759) (lf 65428391780391) (lf 3342667)) (node (lf 1318945) (lf 1925325) (lf 140203907735783) (lf 3473785)) (node (lf 1333091880732491784) (lf 990910679573102740) (lf 1711436586065690716) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 15033172035) (lf 22541666230281) (lf 22541666230281)) (lf 16711606441) (lf 53332690001951) (lf 3326247)) (node (lf 1253401) (lf 581699) (lf 136905372803273) (lf 3359067)) (node (lf 53330676293649) (lf 15906513101) (lf 1657386792661942320) (lf 3506559)) (node (lf 1053944579064422562) (lf 119311441764553) (lf 14093884496544902398014) (lf 123156577386536))) (node (node (node (lf 13691388045) (lf 14227767375) (lf 13691388045) (lf 13691388045)) (lf 104466222637226) (lf 8265145767599913156766) (lf 3473717)) (node (lf 6107127827) (lf 98530627489893313900199942) (lf 1925291) (lf 3539301)) (node (lf 1368227) (lf 62128917192777) (lf 1007699) (lf 13422362631)) (node (lf 7449600047) (lf 123709622395033) (lf 3293443) (lf 15436447846))) (node (node (node (lf 2214731789) (lf 117661971955796) (lf 2214731789) (lf 2214731789)) (lf 69823350956063) (lf 1013431976714764448) (lf 3227973)) (node (lf 6375612447) (lf 119310502125765) (lf 139104127393965) (lf 3285391)) (node (lf 10847144907794593103878) (lf 5704933395) (lf 3080313) (lf 16644104312)) (node (lf 11216124826914795094032) (lf 122060556427418) (lf 3293453) (lf 16644489336)))) (node (node (node (node (lf 73735) (lf 116561118134336) (lf 73735) (lf 73735)) (lf 20669939748) (lf 139103053766869) (lf 3244315)) (node (node (lf 47830433718291) (lf 138553901154406) (lf 47830433718291) (lf 47830433718291)) (lf 1441187619047604256) (lf 1612353544697462822) (lf 3375445)) (node (lf 35736342749209) (lf 128657491869900) (lf 140203773485231) (lf 3219847)) (node (lf 15637749897) (lf 12618104422856248672326) (lf 16980345020) (lf 138548666662936))) (node (node (node (lf 79790579942186610048679940) (lf 16912449603) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16711688345) (lf 69825364418591) (lf 3457321)) (node (lf 153933775577110) (lf 5167980613) (lf 1117024664621465768) (lf 3375457)) (node (lf 123708011454617) (lf 14832738445) (lf 132507192107185) (lf 11274616839)) (node (lf 8707709976289488486564) (lf 136904298930391) (lf 17114710238) (lf 138549740404776))) (node (node (node (lf 9961593105864873607174) (lf 15033172047) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 104466155389082) (lf 12986944728738600452128) (lf 3244351)) (node (lf 12483543195) (lf 963883583378350214) (lf 8389501035) (lf 3457383)) (node (lf 2751766563) (lf 101553310987325458780586000) (lf 8523817079) (lf 1695879)) (node (lf 12819226791) (lf 8265118743802991411352) (lf 3449251) (lf 17047060606))) (node (node (node (lf 5435957257) (lf 136353669906516) (lf 5435957257) (lf 5435957257)) (lf 11732696719070832476190) (lf 1925351) (lf 3342663)) (node (lf 6375596055) (lf 114912455614601) (lf 62129856929895) (lf 3408241)) (node (lf 127005875314855) (lf 102157552558725185994768402) (lf 8389615723) (lf 17046757502)) (node (lf 106114751783081) (lf 6510321755) (lf 3244303) (lf 12482797626))))) (node (node (node (node (node (lf 548899) (lf 117660227125306) (lf 548899) (lf 548899)) (lf 106114751766673) (lf 68725987057749) (lf 3490067)) (node (node (lf 11879456905) (lf 131955757547606) (lf 11879456905) (lf 11879456905)) (lf 140200686117023) (lf 23891640388) (lf 3490121)) (node (lf 14966595743) (lf 8560262138234951729288) (lf 69826438324327) (lf 3359091)) (node (lf 22542605918217) (lf 1531274456545771588) (lf 8523833403) (lf 105563317338136))) (node (node (node (lf 1237127) (lf 136352327729216) (lf 1237127) (lf 1237127)) (lf 12819292327) (lf 1008927827197329612) (lf 3490077)) (node (node (lf 10256777031044682629126) (lf 138555109113976) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 175926222913568) (lf 1071984270166769830) (lf 3539285)) (node (lf 6509830169) (lf 5436448781) (lf 1974385) (lf 3473789)) (node (lf 1342104577880973346) (lf 122610110881991) (lf 69827243663423) (lf 105564391079976))) (node (node (node (lf 110512261243017) (lf 117661166649416) (lf 110512261243017) (lf 110512261243017)) (lf 136352328122520) (lf 140202833862875) (lf 3178801)) (node (lf 88520954912905) (lf 5704818693) (lf 7315742763) (lf 3514795)) (node (lf 2617548835) (lf 909391) (lf 8892402629997261095088) (lf 1491079)) (node (lf 3288719399) (lf 123709622493385) (lf 3162371) (lf 1409091))) (node (node (node (lf 1433735) (lf 16107823216) (lf 1433735) (lf 1433735)) (lf 105565801365676) (lf 123710025212121) (lf 3440961)) (node (lf 156136825421850) (lf 40136939708425) (lf 13429788193594314408012) (lf 3441003)) (node (lf 303109) (lf 132505178579089) (lf 7986798679) (lf 15033171975)) (node (lf 62125695688745) (lf 6241869907) (lf 3211529) (lf 1491023)))) (node (node (node (node (lf 872488965) (lf 136351925076026) (lf 872488965) (lf 872488965)) (lf 132504104607913) (lf 8389402717) (lf 3375385)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 140200551866543) (lf 195720318058532) (lf 3244363)) (node (lf 12819095703) (lf 12175328519692063703106) (lf 110621361574202983892762670) (lf 3408249)) (node (lf 1333091880732508196) (lf 120960776315028) (lf 1711436586065690716) (lf 13892780056))) (node (node (node (lf 22541666164741) (lf 1695811) (lf 22541666164741) (lf 22541666164741)) (lf 12953510041) (lf 69825498701915) (lf 3211559)) (node (lf 118209782210711) (lf 12953559201) (lf 136904835915977) (lf 3473751)) (node (lf 35736342700049) (lf 7315628109) (lf 62129722499121) (lf 3383707)) (node (lf 102815948431523) (lf 118761685827734) (lf 69826438225983) (lf 13892911144))) (node (node (node (lf 5167521805) (lf 136352864600136) (lf 5167521805) (lf 5167521805)) (lf 11585104751532957909018) (lf 140202699612375) (lf 3375413)) (node (lf 1269787) (lf 14228750533) (lf 15906726059) (lf 3424613)) (node (lf 11476967587) (lf 1958095) (lf 1007735) (lf 12886007872)) (node (lf 7449468971) (lf 119311307448473) (lf 3252619) (lf 14228488276))) (node (node (node (lf 927837191354318982) (lf 16913129596) (lf 927837191354318982) (lf 927837191354318982)) (lf 35738356244511) (lf 123709890961617) (lf 3547567)) (node (lf 2214846491) (lf 1477220814650114056) (lf 139104396091597) (lf 3342701)) (node (lf 56627600613411) (lf 132506252353681) (lf 25233924214) (lf 16107044871)) (node (lf 62125695639569) (lf 14967087323) (lf 3178765) (lf 15033876576)))) (node (node (node (node (lf 4630618117) (lf 109964048269376) (lf 4630618117) (lf 4630618117)) (lf 417827) (lf 8389369933) (lf 3490073)) (node (node (lf 1245333) (lf 139653010145376) (lf 1245333) (lf 1245333)) (lf 7084410014100092207262) (lf 1612353545167495238) (lf 3178833)) (node (lf 2214846489) (lf 1794255) (lf 132507192058031) (lf 3506553)) (node (lf 11879653543) (lf 1761367) (lf 208915598770268) (lf 126454038577176))) (node (node (node (lf 40133852274697) (lf 15435874371) (lf 40133852274697) (lf 40133852274697)) (lf 16711606425) (lf 69825498701855) (lf 3375401)) (node (lf 18143619768329) (lf 680003) (lf 136905372803241) (lf 3244383)) (node (lf 123705863954585) (lf 14832738501) (lf 1657386792527724592) (lf 3539327)) (node (lf 103915728511147) (lf 136903762043093) (lf 14093884496544365527102) (lf 126455112319016))) (node (node (node (lf 139271) (lf 14228774996) (lf 139271) (lf 139271)) (lf 104466222637210) (lf 9371954918371161129118) (lf 3506485)) (node (lf 6107389979) (lf 98531217785703672605851654) (lf 1941613) (lf 3359079)) (node (lf 1400995) (lf 53331750363153) (lf 1007667) (lf 13422878792)) (node (lf 12819243183) (lf 136904298930329) (lf 3326211) (lf 16107536496))) (node (node (node (lf 3288473613) (lf 123159530176596) (lf 3288473613) (lf 3288473613)) (lf 69823216705583) (lf 1013431976714698912) (lf 3162439)) (node (lf 2080595991) (lf 110514274869385) (lf 1080994218401956012) (lf 3309935)) (node (lf 100616656707747) (lf 6107619411) (lf 16712016089) (lf 16912449543)) (node (lf 11216124835161333678096) (lf 1810525) (lf 3326221) (lf 16912924796)))) (node (node (node (node (lf 188423) (lf 117660629778496) (lf 188423) (lf 188423)) (lf 20669939748) (lf 123709890928845) (lf 3277083)) (node (node (lf 47830836387863) (lf 139653412798566) (lf 47830836387863) (lf 47830836387863)) (lf 175926223028272) (lf 15638257863) (lf 3391829)) (node (lf 53328528793625) (lf 1679437) (lf 140203773452463) (lf 3375485)) (node (lf 8560081976655523119240) (lf 12617996332616565440534) (lf 139104060407996) (lf 139648178307096))) (node (node (node (lf 79791760533807327459983364) (lf 17046683715) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16711491737) (lf 105784551419033653416149022) (lf 3506473)) (node (lf 153933305790472) (lf 5704851525) (lf 1080992019110232232) (lf 3408225)) (node (lf 123708011454609) (lf 1695823) (lf 132507192074449) (lf 11275395112)) (node (lf 8707655931444491223180) (lf 123709622509721) (lf 17114710206) (lf 139649252048936))) (node (node (node (lf 1187975) (lf 15034081376) (lf 1187975) (lf 1187975)) (lf 106115557187757) (lf 1585320401457348640) (lf 3277119)) (node (lf 14631026843) (lf 1035941177416278150) (lf 8389533805) (lf 3506535)) (node (lf 303139) (lf 101553901283135817486237712) (lf 8121147495) (lf 14227767303)) (node (lf 16040452263) (lf 9150562459341049888920) (lf 3482023) (lf 12483739706))) (node (node (node (lf 3288604689) (lf 138552693194836) (lf 3288604689) (lf 3288604689)) (lf 106115691405495) (lf 1892515) (lf 3375433)) (node (lf 6375858207) (lf 128107668906183) (lf 69826572574827) (lf 3441009)) (node (lf 127005875298467) (lf 1744981) (lf 8389615707) (lf 92369177608216)) (node (lf 132503030849705) (lf 68725718605909) (lf 3260687) (lf 109963645616186))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157785346106) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132504104607917) (lf 6510321749) (lf 3211543)) (node (node (lf 11879587985) (lf 136353804124246) (lf 11879587985) (lf 11879587985)) (lf 105015911309487) (lf 23891640356) (lf 3539273)) (node (lf 10671579287) (lf 8560262142083443769480) (lf 69826438291503) (lf 3228023)) (node (lf 26940786663433) (lf 186923151433796) (lf 8255266875) (lf 10201096216))) (node (node (node (lf 1368199) (lf 138551351017536) (lf 1368199) (lf 1368199)) (lf 12819292311) (lf 1135028616763703500) (lf 3522845)) (node (node (lf 100615985504407) (lf 139654620758136) (lf 100615985504407) (lf 100615985504407)) (lf 12953575613) (lf 136905372803303) (lf 3359063)) (node (lf 4362346513) (lf 6241755205) (lf 62129856946257) (lf 3506557)) (node (lf 1342130966160039970) (lf 122060287959238) (lf 69827243532351) (lf 11274838056))) (node (node (node (lf 756688309946753158) (lf 123158724870216) (lf 756688309946753158) (lf 756688309946753158)) (lf 1531963) (lf 140202833862871) (lf 3244337)) (node (lf 14563877013) (lf 97926090784102505085681668) (lf 13355992209000642732074) (lf 3539297)) (node (lf 2885984291) (lf 1712335) (lf 1085498367919390896) (lf 12482723847)) (node (lf 4228259887) (lf 136904298930389) (lf 3187075) (lf 13423181896))) (node (node (node (lf 1433759) (lf 16643981391) (lf 1433759) (lf 1433759)) (lf 138551351550124) (lf 123710025212113) (lf 3473729)) (node (lf 1279072873855795212) (lf 44535120453641) (lf 139104396091627) (lf 3539307)) (node (lf 95119098552483) (lf 132506252353737) (lf 13798732086666477748310) (lf 15033491552)) (node (lf 62126769446959) (lf 6241869851) (lf 3227913) (lf 1695926)))) (node (node (node (node (lf 2483101701) (lf 138550948364346) (lf 2483101701) (lf 2483101701)) (lf 132503030800529) (lf 68725718556749) (lf 3408153)) (node (node (lf 1812127763) (lf 131956428636256) (lf 1812127763) (lf 1812127763)) (lf 140200551866527) (lf 195720318058532) (lf 3260747)) (node (lf 14966579351) (lf 1695949) (lf 132507192090855) (lf 3424633)) (node (lf 1333088032240467976) (lf 118761551593620) (lf 208915598884972) (lf 116558433779736))) (node (node (node (lf 40133852209157) (lf 14227767363) (lf 40133852209157) (lf 40133852209157)) (lf 16711688375) (lf 53332690034719) (lf 3227943)) (node (lf 819742003801809030) (lf 869299194305052832) (lf 136904835915945) (lf 3490135)) (node (lf 53328528744465) (lf 7315496973) (lf 1657386792662171728) (lf 3408255)) (node (lf 129205167038635) (lf 122060220711062) (lf 14093884496544902529118) (lf 116559507521576))) (node (node (node (lf 1207006482650996740) (lf 138551887888456) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 11585104749883086422042) (lf 140202699612319) (lf 3391797)) (node (lf 3959676955) (lf 1630279) (lf 1958123) (lf 3457381)) (node (lf 1351843) (lf 1712209) (lf 974931) (lf 548871)) (node (lf 4228243495) (lf 136903762026649) (lf 3260675) (lf 14362706006))) (node (node (node (lf 1187857) (lf 17046683727) (lf 1187857) (lf 1187857)) (lf 69823350956091) (lf 1013431976714764496) (lf 3178821)) (node (lf 2214846487) (lf 1477224663142154248) (lf 139104396091565) (lf 3211631)) (node (lf 56628003282983) (lf 5839167571) (lf 25233924214) (lf 16107233392)) (node (lf 62126769446929) (lf 14832853147) (lf 3195149) (lf 15436529766)))) (node (node (node (node (lf 4630814725) (lf 12885549120) (lf 4630814725) (lf 4630814725)) (lf 417811) (lf 123709890978005) (lf 3522841)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 9371810785588751483038) (lf 1612353545167495206) (lf 3342673)) (node (lf 4362346527) (lf 1925327) (lf 140203907735727) (lf 3539321)) (node (lf 15637749927) (lf 52232641372183) (lf 16980476124) (lf 131951596797976))) (node (node (node (lf 40134926016521) (lf 16107044931) (lf 40134926016521) (lf 40134926016521)) (lf 12953395353) (lf 69825364451415) (lf 3408169)) (node (lf 1261025489527685128) (lf 1613893) (lf 132506789159081) (lf 3318163)) (node (lf 123708011454623) (lf 15906480325) (lf 132507192107241) (lf 10200743943)) (node (lf 130304007577771) (lf 119311441764505) (lf 14093884494345342271550) (lf 131952670539816))) (node (node (node (lf 253969) (lf 14362001487) (lf 253969) (lf 253969)) (lf 855787295844155546) (lf 1843297) (lf 3522869)) (node (lf 50029859659795) (lf 98531217821735768159698950) (lf 7584194667) (lf 3408231)) (node (lf 1351717) (lf 62127843385361) (lf 679987) (lf 1695751)) (node (lf 11745452199) (lf 136903761928345) (lf 3350935) (lf 16644407416))) (node (node (node (lf 2214731785) (lf 126458065109076) (lf 2214731785) (lf 2214731785)) (lf 69823216705567) (lf 1013431976446263456) (lf 3211591)) (node (lf 4228112411) (lf 119311039013063) (lf 1135037413930401964) (lf 3342703)) (node (lf 100617059377319) (lf 5839151123) (lf 16712007896) (lf 16912539772)) (node (lf 106114751783085) (lf 53332555817045) (lf 3162383) (lf 17047142526)))) (node (node (node (node (lf 319495) (lf 123158187999296) (lf 319495) (lf 319495)) (lf 2523186) (lf 139103322218709) (lf 3375389)) (node (node (lf 47830836371475) (lf 136355548954736) (lf 47830836371475) (lf 47830836371475)) (lf 175926223028256) (lf 131407277777095) (lf 3424597)) (node (lf 53330676293663) (lf 5436448837) (lf 8855513644349823500462) (lf 3391869)) (node (lf 1400875) (lf 12618104422856248672278) (lf 139104060407996) (lf 11544100904))) (node (node (node (lf 79791760605864921497911300) (lf 13422420040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 105565331456152) (lf 105785658228184424664121374) (lf 3522857)) (node (lf 1261025489527685128) (lf 46734143692805) (lf 1117020816129196200) (lf 3440993)) (node (lf 864779649745617040) (lf 663631) (lf 132507191877809) (lf 1409031)) (node (lf 8707709976289488486540) (lf 136903762043081) (lf 17114579134) (lf 1491116))) (node (node (node (lf 1302673) (lf 15435874383) (lf 1302673) (lf 1302673)) (lf 139101174472891) (lf 12986944728738600452128) (lf 3350935)) (node (lf 119859250970779) (lf 1035945575865442438) (lf 7584194637) (lf 3539303)) (node (lf 2751766533) (lf 101553901350691461298487312) (lf 8121147479) (lf 14228185172)) (node (lf 16040583343) (lf 9150593986187843141784) (lf 3514795) (lf 12886392896))) (node (node (node (lf 5436088337) (lf 139652204838996) (lf 5436088337) (lf 5436088337)) (lf 140200686117051) (lf 1925283) (lf 3408201)) (node (lf 10805829787) (lf 8560262142083443769540) (lf 69826572574823) (lf 3457393)) (node (lf 6715398561535624495238) (lf 1531274456545771588) (lf 8389615675) (lf 11543969816)) (node (lf 132504104607919) (lf 6241869909) (lf 3293455) (lf 12482895930))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15cc4c4c9890e1d29d6367848694e70dbc15e8383132a1212538c045060929be202838094db154c1c04a6b857a1212327c64f0d3a29a61108a678aae0e024c6c09708520eba31dc98d0c7529962c98a6393ce0e02530c58f0c8b24fc29a420585a2126a0fbc20503ee01b20f8c1f10c8a016a52fc6cf0909266609284628d9f26643674a5d9322185230bc4dd0b1d184638886108bc3178430b45f98bf2016a10dc21302c2086c52dc92101812966168849494af12b42bb45dd8bba18ea52ac35d14a7016c34a87190bed268e09588e2916f15ac45b848692d3157c1b7857112d20e0231cc7110c71238e4d185728d97238c31c45d98d96176438685710a9e122c528c99507051a36346830c8d971b2c24549439286290248fc91f0d39293e4c58636949b02ac1d64a4b8056064a524c1310175291e2038a40948b07ac1524a43857a2612520c2bd070d28fe0928a3d8072030251dc2630b3922d62b988b5119928e62ae889c946f098c3ed4a358aba15c2468c4b70a951a3e46885728ba30c342e8868e946300e42b98a31017928ce2b980bb14631c54517c6c50c2928b647186108e0b04d43824a2b86a60bba493c5550aa2249a514c1311292163a513c573116a08721c9c41f078e0e4a353c72d0d4d289613e82549447016c13d865d8bfa1bcc32e4a2189ba22f250fc8b90b1d2876082808700d9286e28884e70a81286622183a6942f11142dd4a1582260a7a0fec1fd00d9284e23e800a94230a044d44a0f8a2616ea0ffc21103fe01b2506c2830b79282e2738a0694130dac0364a0789da0c6a502c0ab07551a262ad856c8b8f171c344830c940702ac4d24a0189fe10c42da49ff8e3617224fec5790b1d27ee38887228287042406d41418282017c0a149f9898612124fbc10b07e211524fac36f073d27ce176807b05d527c610f85b78aae0e0a2dac5b70a9a16d24f7c585049527b62a885550b6527ae2aa897493d3235c10e49e78e461a7e388869e93cb06b412949e38a0a16ba4f0c5550b210a1e0d5828693bf0dc41fe838493bb13fc29749db89aa167a4ecc2d9075d275e345830c850f0a1c129462589aa165a2efc5df0c490a3e146828f00d9275622385be93a715442b749cf939e03824e8c4310b65245e48b82528d9b273c11145db8bb61b3424549cf9186188a4e6c4b30aed272e03c866a854309a415049c993560b324e3c36707a611e24e2c283050a01b237cc6f90da9270e48e83829383122c4dfc6cf0bba26f63298222937713bc4bf49b984c6166a4dbc335059918863908620936b25b411145a189de16824d9c4d507ea165a4d8c20309de152a4d7c55f0add26b62378479020a04fa4d5c337066a165a4d4c5130b79269e11189419282193a4d2c2d90759268e38785db0cca0a924a0c5d9128119ae33582a4934315fc2c8499f870a154c2c8499d8d3e1c44311499b8d7a11824ccc7010e49265e14085bc932b1b3c38086a09327009c00549918d8a1c9a4c7c1d5020601b24c6c5dd0ca5189e2f08626916f22dc36541fb83f601b24c5c7210d95262623185db0d7d261e20680ea930b0dbc1c1498389de16624c0c44707552436151866b921a19aa4bfc2630b31186638d861892fb1dbc005497b8ee6002a4a1c46312861a724bcc9690ae125de2b68969070d25d6110865312e71774367848a922b122c48a86ca92e30a6c4b7c21b12db22cc33147418e82002a4b5c407070d190638d864092d32324386496786ce0c1a4b2c3d7079a21ea4b1c75f10aa01b24b0c36708f1257e3a6800a92bb1c44366495b87ae0f044434959841a1522493c9270539255e08580dc92ab0cd416546f98e5a1be24a9c05b061a17e438d868a92a30adc1c7494f84d2253621485be9297107c1c6494991ee0a924a3c6690d871b14361494588ba1c7e38f89438e421af24a0c663054924fe47a86fa927b24e437c49278b621cae493872a8db31c4436c493b880e04ac22e49398e5a1caa49bc7110e6124d6388870e92671b5424b493191d21c2a497c43108b924b609182a492571cc4355c7110d5524a626a8598924f1cb43304925843e195e2f08656924714e423a49218c9e247e390860e923b23f432a491b88261642382c13900d9156638285589233016c01f85f70e32178a48bc1ad0015180633d85d780b6175c30049158bb21c342b64913881a1172488c137027a01b2487c657121b15c42f08716921704ac14f49098426241e0b0821c920b0f0c422490382620a7a480c2130b26087c47fc8c30e4523f62ef86a28367084c10f414d838206fc0a681b291f7105c20e831a91f30a7c47bc66311eb1c8438f48f386da11d2478c123053d23be09588e691db036c1f948eb8d9223a639686d4829f053c24048e78ae2239614f870f11c71c4433248e1800e016c2e4871b0bf1237e10987fd05161f8a46ec0eb01ca013c06885f10b9b001c2e5c5cd0b95236e10e88d9890e235e32988d58e021b3a469c57111a31c34467c5d90c9e087a466c2130439232e2f0866a91931c8434e48c7800e0c342e587090d19231620f8596884f0c6421348c38bb61942460c57f0b1d22fe1b6820f0a91175600385d70ba922f62c788bb8ada22e638f88b78e421c3245ac70d11671c8432748b180b607cc322c5f70e321912457c5170b7922b61a8840b08c522ae1fd842b08b9) (ReplayFast.packedGroup 6 0x101c1c04b7d8cfe262c2454b7b8b0a2daa5bcc02b060b0c1415b848a96ef194c46a8b758c4a121a495c5af12560e6a5b9c65311aa2dd42bb84b316e52dd61df8b7396c61e225b8c3f708061a4a5b7cb0711992db627e86ae93a3158c4e84b6b8ac213fc2d84b698ba619e416a4b6789662d2a5b2c16116c70af42454b6184c616825afc9b90fad2d76216843512a52d6e019812f01812d6601c819296af223c567888c940f1f2c50387d496ab0dcc1c04b53877e20525a8c4a7169f0eec2bb4b4d895a2d2e1df85768c2718a43094b498f2a2d1e23e86e8968b0d444a94b4385ba1ace23e86b296832a9c22e4a2b807228aa16bc3410c020b5a59fc4d5090d2cf651680c0959f129c2bb49d7881a04ac072475f8f561e9c470475b86da11e2396c1e709b2254a390c28b04b51c6e10a82170b991c6614582528e2313743db4709835a1b92383c5cd09c61a32380c1ad12bd1bfe3b3800a8de71ddc00546e98e72002a373c74500151b963af800a8dc71dec00546e18e7a002a36dc75500151b163ad831a8d6f1d6400546b38052002a16fc34905bd0b6e1a482da85bb0d2416e465f8eb6002a16bc34105ad0b561a082d485a70d0416942d785660b5a16ac2b305a90b4e15982d28c97197c32546338cbe18ca2fac65f0be917ae32f85ea861b1adc186405b8d6e016a003c6b7000d17ce35b85f28bd31adc2f445cf8de6173a2b3c7090acd0dee384837a8c5f1c2431746098e12182233cc7090cf11abe38d89d68b931c6c2e446758e361ba2338c71b0ce117be38d85ee8bef1c642fb462b8e3218aa336c7190ce918fe336863e8d031c4434045ff8e4217fa2fdc6c50bf51a6636286ae8d0b1b14342414b8e02052a348c7010dfd1a0e38086da8c531c0434146058e5a18121f5c72d07d5024e39680928acf1c1c2b344c78dca131a302c6e1098d180e37384c68bff1b8c26343eb8d660faa1bdc69906f50c36348830c829718a40a540938c06024a2fdc6050125016e2ff805a8bef17dc02d45d38bf6016a003c5d3000d173e2e7800695870d2c561499193222b3a345c3450d15246600d891882e7007c0b94171803e05c2050c01d01410dee15a837a8a170d14285435d867e0d72284c3450a1114361a2850c88830d0c220443d868610f221fc343087d0b1e15882c6807f006c01f403d803600f201dc01b00750b5e01082d685ab008416a42d380420b4a1adc33f06b50d7e19f835e814b007405240a3803a028a59dc28b0b8528761a58a1c808f008c02340b1804a02c2057c025015d060601381808a3f0d3428f417f804e05fa22ac34b08a914861a6852088a70d2c2294523869a148a024c0230091031601180c493ef0d2c4fb4b39888e11ca538c2d914e117f62fe805a93ff001c4ff8606966f15442a68b3588262aca387c56f0e1e1c4439184050b212cce43882810b852cc610b821502be173232ec5b10a6207942d7853101fa07b413cc65d04f12cbe13489168b93172400349378e1e24dc2d84b2d812e0eb2595c8d5091d2ca610988d28cb31cb432c4b27880a193a4c7c087131d2c96109868e964711142df4981877a2602590c41313f52c7e2238367077211ba29fc44b08ea14fc2e04b1d841207e40364b1b83662c6632685598e5a15622e5c0070b96186a345c30d0a121a2c38d86ee962f10a41d34b1587da16fa533ca67043d2c4e19c833b037d2c462c88b0f91fe088a586c025004e08a2531ca630b211b5639686d509292c2e05583a8955720045554b098a2216f2582c579160a1a22583c1610ef90cc619883390a8d193e32787210e1a15bc2a8854f152e0882582c8b90b252c0e04b83ae96030fd44fd4aff84fe094a57ec43b086e254a57dc4f90a5d2be622c82e307352bde28c85bc95eb13e42994af391721642578c4ff092d2bbe2bc859095db171c337465d8cba016a2fec6f30bf92bae1f7825495d3157c3f54ae789e2151a572c4a90a261522571c9690fd524ce396893295c31444274854695bf00ac1834add835e094a56dc2210c76063256cc4dd11752b5e1fa88ba95ab0dbc1c04ad3869a0d242524ad1857a1a72563c2cf158d19462bc8650959f15242a5833909920c6a566c3ed074d28e62ad8a389597025c1cf4ac9866a0cc417f4ac7856e0bfa562c02700521292561c467089607fc2a3420b888e0e9a0fdc20b03f52b06148829300d92afe1b48476933f1a9c38548bb91761652213c313084d26461a683470a911a8e35189910b291a76387870d0e221c84391869d133d2af61b783a0957700940054ab986a614d255bc7230b212ad62a8854f15312ace328821e956315e42ad8aaf91761642556c5570a9e234a555c74900d927ee55588d3043e1534328c65113f61642555c55111762782554c28b0b7d2a9e04b8aa588520eaa551c37508560e6a550c5790b65171638c85c5000d19ce38486728bcf1c242f34a9f89da165a062c083018a011a54ec3bb07552a6e47486349533087c54bc91d07012a562b7870d0e421a7453388d2952715fc548c40d0b211a4e349830c951f248405b4a8d89921522545c4b315130f442bb4a8782d608a2527ca4f090d2a160b08192817329fc05c4a8384661fda30ac6150d8a1c542b74a81818229fe30a86c50caa087a53ec41b07e529ee1aa82ee93cf29bc4f3859094f309a41144a7786a6)) (q (ReplayFast.packedGroup 6 0x209c0b0812303d6088c32a8653118628bc2ef88fd0bba23543328a85031a2f3c14d803302de32c41ff80bb01f2307a658c0e501d603dc657c04f0bde17e2656c4b5096632ae3dd8ca9909e329e15e8ca582c216da300c497092a05bc3004b41945e1b0c5a046018c020b4a651c2cb0711328620e836308f1327e20b844508e5327601680c099370dd41bb88c688731a3421c85d29933027404d88e08ce30b1c33885e495cf08241b28ae6992f0a2c584494992921652492c9250d49325628d85bc992727f449fc93f0a61319626e81610446194c45988c30d22198c3918c64992313e424a4c8f91aa1c942c74c8d8ac610c42d74c8b8b1e24fc2974c8989ba05842c788ff0439290620285910e461a7c5204c8786ce0f4423c4c85824628f2641c3bb16713206067811501c931fe2098ab098fb135445e4c7b84d2170263cc84705b2220263bc5730e1a23d4209859498d3316c6344c7581de03ec22e40ed84da03b414f4c73838a1922638c1d103920632637c35b0a6503b6076824c98db07243454c6b8a2216ea634cc6712a6046c139829e98cf078c138829c98cb07ac2988c5b0b1e1654152829d0af615f4207811b18c7074c4a94c619316058e16281630915317e26d858e8c93016c0fac64903e90c3618686ea98bb1db441b895298b707a462cc12d0549315e27e85b098ab00e41774c53881e13842c64c51856a0ac41bf4c1f97462fbc4a9414b8296307c627cb250f45313614089d4989723943444c4989f61252623c1ef0cd514fe157853f03fd311609685d29887302c1514c41805a058c0c94c3f8aa6161c2c48be70d2530f616184e4987704c41524c39976a064261bc099146530d626f84d709061a4c2ea8c3386e60e0a529ca5306b530c6436831a985f2c944014c2d82c222d2615c26f185307ac14e4c278ce6174a612c8550635308e2b987170cae2dba610cb070439307e0a58c1d8ae6306e38b8c198cae305e0b08222982b2ebc2768822982700cc09080c0982313bc2798c0f90ca0c6a606c36708e9302e13485bc981307ac3e14c078e361a32602c15b090d300e0af8c02950f09a45434c038b9a2e52600c033025a03025ffc12908c52db629a8b6d06b217e25fec71711960a725fdc01d003602fa5fcc1e905492fde19f83450a652fd6190831f070d2fce0f281cf03a60634241853097e30cfc1a1846097cf0e041938382887b2f9c21e4bef856a0ac41c148e383d6238a5f6c11b04da0a7a5f5c1e304d60a725f4c11b01f602ea5f3c37107c60e025f2c71717c7195c0d94be186de0dcc4ffc9ff01492f7607880f30b652f661a283430b5d2f5e15a855884ef161421a827696db14d4298835116d92eae2c282750a0616c2249cbcf09160b0c357414b82961eec3dc84930f412bee3d6831a8927124c3d1462589be1a32249c7af0efa08bc3d281b30ca6235424987b715f61ea415e862509092bee0d988b30cc6195447e8a2f04261eac17084b30aee0efc1e887b10f660dbc0988a4907062504540829f013a004403c826b1231124e11787a50366195447e87a70e761eac24987a917561ecc57d847308522f643de844717ad2f660d988b30cc6195447e864d12721964109858504de2e6414e85b30b6a093408d812d03ce153c55a84fd07ce17e41c182b90d5d2bee5ec87a8892708bc3d281b30ca61a4432689390f5a1eac39e82e1092615dc25687b517ba1ecc23c834f06d22f7c3de8ac10b2e16f426a8afa97bf09bc5bd4bdd836622cc331865311aa084c098894115020a7c0f781e704da24640088bdb82ca122a5ecc3bb17af290c3d84bd5857a0e0a5d5c1b31166198c32a86c302620d4c5cc829f08c2253c3de44938366195447e83bf07a21ec45c587b282972eac3fa887d0f36203c452849302952b6e137850d9712068e395829e829708bc41381b30ca623540a58b65109d052e45084b30aee06cc32a88fd145e194c109886b10761dd41df83d11112224c1b7813107ee29245ad83811282030404e809b0806078c0168187031217e42e486af0346052a249c7f5101e1e6c435877510fa084c117882703d606cc4a0864d0ca622cc098811b025a1a9c2ee88d50d22198c14e826f04d6175c34b86f71152224c0b08a8516b22f3c56d80b5109e122c1e882c308e60d6c21484470a662224286849313e905ce317817297a7098c3eb4bd189fe15842d74bcf89ae121a5e6c09701750fde1b883f707012f2e27e84d70a6109de13b85b29793012c0464bc7807221325e2c47d12f52f0e13788f0978314c45dfc26909f216f25dec12312812eee33188b312111b4657682c68b6f122c36986d10cae23f42db82209773194c46a8b62976f22345c58882976b05ac04b8228976719cc2f84bb1845e1efa5d7c81906352eb640584b30ff92eae0b08b7704452ea6111892114792e660d9826f17312e9e2cb8ba589aa2e825d1c01d003602f25d0c161090d2e7e0b089a6973b18ec0c94941928206ca5cdc1b302622e664b6829e97032e041d64b41968202ea5cbc6790e360b4c11084950d06194a5cac27104e6174a5c9c35d0b8e1a525c8cb7d05d925ce4b986a0971f28fc203860f119229025c6c5650dbe12525c5c36f16fd2e262c2826f13a124b60f5892c970f132428f4b858fce0c6a5c1c6a70c19276e4ed8486970302b422a83a696ff) (ReplayFast.packedGroup 6 0x48c519829f012e29e26d5c7831b5308c43ee4d6182ca35826d3c16103e536960ae85cc9b47144c6cc4da187660e9a6cfc3670a9128265728d9714113676273859881c70364071453580f201ec29a4d9b854215cc4064d99888e16ea6cbc5130b7604442de4d9580f601dc2304d9386a624626c8c2030a85363e0a2821c8d9f1b3c4fe4d8d95421cac481472d83de13843964d8b85a20e8a6c4c3f908121aba6c3c6a70745361625381da9b0713744a44d819aea198a6bfc4dd0909011e1e88367060e011c0418085190e11dc1f6899083b7144c4d484a508fa076c0bf4d7d876a02ba6bdc98b090935e61fe89529aef09a414e42a185421f72648c57d154632442c84a5f857a101452f85949aeb23d469a4d7387f235c62be85909abb13842ca4a418b22163c19683f90d1927ae0b082bd13d62902691c1e91a45324647a86a8885710cc2158952975b1a0c35047c188523242150cd5d0f82203c11787f9046a1e0c5d682a1101535be1398d649adb058452d4d6b807235a60b08d66951f2a3c1114bad82c22eb440182350f06293c3fe8039045e1fe46b3c12314b7296c1114a4f87962732150c1eb05421ff401c8a4e9acb174c6b0c71b043d293e26e8161149e2a12150cbad1006358440382330f4608bc3fc87c1101e344c15088089ac308bc3fc82330f4607ac11a87830f82203c09882a50cc6262c677c4dd174119163228594991f101454b4bad975a202c64787c1101e137467787fd077e0f4440288071a9210143514d5d84661e8a5d6cc8f0f82203c5d68a97952e1ca439186570d3e299a54bc9e10b22087c2a98a96975b2eb43e0880f0e8e1fec3ff83fd081e35743fe82bd1ac21a9434f86570e46088c10f81650aaa1c6c2c78d6389b61a326b0c7c1101e26141c38805080a0eec4034d5f8e3615625d6c4b51759323e64785769abb1f0440784051512201a647c233175b1e8c3e0880f02c2088c32988d5090e2d9426e8bac891f058424789eb191d356e0b0818c9ab317e40af8159042e17226abc27104e6254a6aac2d10aca126a6a8c4d91aa1354e0f3872d12a635462bd858e9a9f07bc0f3809d1445353628184fd12a5352e1118b319662087a4f3c36f080a279a6a4c36f14dd25164a285909a8f195c10e4d45824a244a6a1c4af094935065a087269a13342435e4d3f89ba298238fc58d0e3e116269ec609014134be2b08d2e9a77158c69cc4ff14b10a8626e82a09a6f0c441f68ca2948b04c45224d3589ba27f2150c3d103d60a844ae8ba08543199439186fd0a6214d427c84ff069e20442ca83f508f216f408982a082fb05f41144cdf99be0e8a699c35308c102be1d680af074d34c6279859e821f339448140af821e02ba697c4ff092934b62958b2b0b0216c25b6c6650d7e1bf439882a30b6a274408f81330a0613f42c1895316da2cac1968458928f251c2304d2b85be0efc16e4d2983de0a9267cc58119f1349e1b7839a9a4b09c40f382a28c4b135c3124d2382660a92690c4ff16d616d42c08b5c99f3160c4a94ced88622d7416b82bb05d533a620d838c99cf160c2d74b45859e1252595c35916891f066738ce910161e8c59587fd09662d2c2bb88050796200c3e083f515aa30643524b2b8f4633e43fc8b2b100e33b43c181311a3f05845d44d1d8daa1b223e0c59709de1f02688c4b31a2129fe53f80ba9a07159452c4ce99a0633a268dc3530a6534660958d1799ca0a92681cd030fb9345620d859a9a270f2c52b4d1187ae15da687c3390b35343637d898b14d5342646483809a0734246814d0b82560a92684ccf90ff22cac4038d07826207ac5cf4d058cc622cc60b4d03846a1e0a680c13105451be637c849499ff0fd42cd49218446248451f4cfd8cae088a67dc4950dba1b6434c87310736154c646494386a60494203894299f308bc3ee4cf582c2122a679c36f07020e6c46486a896572cac3e088011372098c210841919e61662595cb2b19ea200c67bc3c70aed33d6595857707a21ff43ee8cef8466329c3d14ce592da087a4cac485132a0dfa595c7f9165633bc4014b2b8aea339459584b919ea0cdc1654cf5883e0e22679c4eb06352cae3d18161083e15d467284d50712088c15b8b2b0ca5339667288c5100533963fc8ce519df33a40b08cef101612cc3fe85b7857a16da677ccef19e30584656c223118632b2677c78319db08d43ee4ce599ca2a243fe4ceb82460e0448fc91f017533965a7880519d633943c14ceb857a261435285e1190a33a63d18ce784661f72672c3d50aed338e1cf8b830175338609280ba99bf1a6436e4cdd883e166a360c6290d81336e0f58b5892ab25541c64cd993560b2a648cc910b75335e3ee857f0fe9335608f829e99a704c45404cd1853e333e4b681b2999b0ed41d341dd83b607742de4ccb8a9e0dbc1b9849b0b92332633b82d2967b269c152800f1679330e0eb8cc2998f270c060860f116623241108017070533160b282209387003c00889c28de727943794cc382a206c20fec20f03f933062bb84a709660b7260fcc1f197f1eec65ec2330fe932ee1dd820a99730af42b282d114e6261434d86a111d218a424a852705d532de4598cb5919227c2659cc850c2232b6332892c9953043c0584c1f983e226c2568ca89387270c1104c1f995a22843fa8ca505860b144358775045e))) (q (q (ReplayFast.packedGroup 6 0xb6a72ac0f90175394e729889d0d122262729ca3509fe229a728c879191e223a727c6cf17412f467058e0c962f23a449c8d2f17a20b3c58b4e4d994e21420b9c1731729392e27f8de29c9305843db4e47913e13744524e458f761edc6ee87bc9c870c2418084ad05bd39063d981eb111d374642887bd1ba21e7271fc123134d343e68785989c7b15342c74a7b806e29ea71dc8b311ea278410f4e398836108c5c24e3780f203026dccdb90441120e6628483044138d62a483330a8538ce461872313f938c628885c09c5f076412b4e2d8b66074c2d74e2b80b61bd2714c0390fc5389e65387e29c330ed46be8a4f1c3129a64648a689c4b11fc37344cd899a094a711c5fd0c16029270fc9cd10f1387670e8161026220bc429875d0aaa15ec2be821d0caa230c2ef86650e4630ec62d81e31c3e254c710c4e30812165270fc0f7081a039270ecc1711861c8c54847098e12094a70dc3f912a517c6459822282b3057c0ac85cc82ff129423e89970be205fa4dec7f5046a15dc25a87bb0966213c653887d02c226f446a848b056e02541c74a4b82c2177446a8ba10916135415b854b061207845254e19959e0b7270bc4f109d230c270ac2330f75384e203836f153134b62bb84b5047d332e20d859697c30cfc696442780c2109a57cc2b5199527d615a8be0863f10142bc85910e3a24e464686a706de158c218839b0e461a7c1bf87270d862be44e881d313ea03e41a2801d08ba116403f85d30cf20b5418f85f70d2a13fc1ae4b6d88622db232ecbd90cb9354e0f78d529ba70cfc6e944278052109a3a4cbf10e9137d61588df49be7158c6f94d4d868a3532595c33f165510ae1a1842a9933007464c4439868610e257ec34315f924ae2b1892a96bb0d0c5ae4d9b8562366a64dc2b519352f8600e8be098bb218c62e475f8e761d7a023c4b3008d33060148cc085af008416b4a07940e30462758c109c231f2c18d4e0f90020c6a695c869063531260148d2a85bf00a416f42dd80520b72406c2a1101919ee1b883730baa19ec34982d3189138360f5818c99d7104c6754e0b8c7608725d6c36f05a20af424d8bad0705184e1778613017d382627585989c0f0b045ed4e0590e20c6a6e9c52d1ba5109e28f82dd06d2109c237408786da11dc237808713211b5616886d499db2f1444c42fd875e0bf41d54725962e118238fc71f0f76106c211847b15f51c7e1a9857909ba163438f87230e4a1c9c21a86810d221b0c297846309fa140c0978cec9c0713542974e01804a00a41d6448382ba120a6ffc6570d8d0b6e01482da9a6f333469b8b809bfb13fc67d4dfb86aa04cc2314df986aa11826fbcc5f148137d615d82c1118d37ce21889d10aa60e6a6f8c28b0b7937be1d285ba8df31be42974ded8b7a16ec088845292ab25541c74deb820e1c826f4c4cf0a3d379e2b082710a0e16c26f2c2cd066e152a684c12b080e34226f1c4dd1925378618183370599377626e86cf1bb9377e14188ae959710a45654ddd89ba121a6edc4350b653426684845c9bb315845784dd791922b526eac56109fe24cc38e4dd3965614ac3024dd1826228f2083c1070161373e01780c083431a340d085d292970ec44a54dcd92ba121a6e5c41315a9372663c88751b8f329c3d94dc5881a25126e1c57915211b6636c87310dba1a642b1839b0aa616ba67dc2d10ac610c467d4dc18762107c6514a0b90d2282a6dfc4b105b212924b0c3c512c136f60b082170441317e2bd8c5e9b7736e45134483890630d41b883829b73154445b4db787f610b422e4db586a611626d9c4d5090917962a8868e800f179400387f904561f722e5c3e90b9536c605583b70759172e2e580d893f710344fd4d71880235c26d5c4d5118936a6288899692a325442454d9b8b8a19bc1634a0d89ba274e34488b9917227f22f8c51d141917963d181610be1015e2038a94800f17c40b087a31b5617c40b087a300ae202400384b102ae0a8440681230ffe0a940f085e50aa22a043ee802b02f606723ffc6630cca22cc49a89d3043d17962f881610f46015c40482a1101a048c14f82a503c209a400384b102ae1f740bd8229033a025c0158615016d015e2f881610f4605940ae800705c20a8440687470ff61ffc2ae856d0e161c5c47488cb0cae17843138d9b1b521e0c091821f054a085c38d8dad0b92186c2f28057007e35946d7c0f9016d366e2ae856d0e2e232c6d7829c996b01e45114a4d8916121c19482c69467107c402c3890ffb0adc4e04749838e118c22e808101fa174a003c0070be3366c27dccfd0e2d001e150880d0ffa1d240b0815d1466124416e8cb51006001c150880d1346201c2ae87470ffe15c4385871711d2232c335829d022e048c093878307921f74526880505a2125424d81d302e218bc2e943e789de2312003c2a1101a15742b8870d054220342ae87470ff61ffc2b8870b0e2a23a43428dad131622cc310816502ba058410f82170e36001c2e485f10c36191c3188171092e36c415d80570bf2369c027811709f6038407583e70d19015e02b812700ea038407583e701b136c624285291b4e020403c82f0996b28d415e87170e1a195c65a4daf8aba15b4385871711d2232c32b829f022e049c6b28dad839229e60e28496946705843d18809054220346cd871711961f740bd8da90f06) (ReplayFast.packedGroup 6 0xefc1f08b8092fb2bbc2b1897d10621d8442b8885108a31a452783fd10e525f65a887cb88fa25f23c6c34d0ac615842ad85510f1a2294444889b0f9626f445081eb02c2088431d8653109e177446a82d9095a2de4542478d8f1a15444fbc16116ee088231dc551044218ec66d49d382c200e4653887903d61eb24b7c873194e2112438c9ab1b8121b623e86fe90d315842ad8cec90bb12a41b382fe90832a1c614478d869a158c2ad854f0aa20fd43c687cb1082224420f8a9910f521061a68563108222041da83bf10ea329c423484187ea153c2a883c707762a6443947cb914a224c1dd88888f1b156c3c687cb114a26f43ab88a0905b26f445047cb87ea108420c841f0ac2156c3e58899100311ec69547cb8f961d5c2bb880110922a2c44b4801959e12b442547cb8072200456787cb03d62066653887890032ad443b47cb959e1eb40c187571c911eb62a88e0b03251e361a685610ab622445ab87578aa2339449646358aa2241a1a6c161069916ae098854f07021a9434f88cb0d7e16aa1a6c131069a169a2d5c45d0b560a8a2d3c55112de0a922d0c54d0aa2322221bc9f704a90d361a681310aa2087432a88c30d86199448185ab064311741908460869b07a40f581e30262154410e8655118628bc361866517f62fc448182730b5617dc2308695147a0d721a5c60901490d2645287d70b42227a19ec47d07662aec4d2406980d20cf44348e590ac20d2219ece7300d1037e472857280d3037c0348634834704c40d18a00861f3434297406995a601a20a4c2610b3d037e21b87ad10321c54361871711961c2c06f886d105a1d5c1a5834d067a0524134878d10020c3c1fa841f10ba04ac15281e70f9609842e0887104e6094c231845d1b6e067c2d38dd2862f09842cc430f8f1a200406f886d061e21042cf430f8f1a200421b80df10da149418b830f09ea2156130859a8fcf18bc5ca478d829209a43d689d310310cf642a87ad103201a40a4826915e621c413882730fce08c43c684370e1a232438b8657119620b43ab833d043e088c2ab8383002e359459dc1ef18b105265f28801086e0d341a587e7167621c43d688190e2e232c14e870d1316195c3858939043e05242aa85b10a5212120a4c7ad103210dc38b865711961c2c49c882d0eae0cf41a5834d043e088c14e829f0fce15540a48217002e07bc0f38b3b0b9a174c5ee8870966704cc69449d384de2bcc438486586b22ffa430cbcd07511eb63f3822b00d1197e2bf8a208c6b15b4434434990c201a41a4834d1cce350a034c0690f590d1e168839a81bf10dc06f88010afe13742c7831597c61ca206fc8650fce21c421b80690f5a13744e9823310d101ae26e8e3c80d31f9c21b8069103207ac0358e6d0c6a21a418a8317068e0d2c187865f1c1e037c2b687170e1a232c47a82a50b22044c1fa84751cb9197e0358e6d1cfa10da034c0690c6a21a41a5834d0cbe28944008e610ab62cca730c635165221a232fc7cb0c6a21a412e865e9cbf0b0c2424d7589c210542ca4bfd8ada35d438640df86960d342ad8bfc80d30c5403480df1cbe3a140354e5f8c6a21a4035834b069a274c5fece6110e101ae3f3863510d201ac32fcb25100101ae5fe881910da01ac18b827d04be094c72f8bfd103221b413e825f0cbd3a1e0b08db897fb21b45fe8317062a0c3c1348af310e209bc7078e87062e0c54187826f1082383a5fec63510d210dc0f58bfd0ae53a1e32f87ca9d0b137421b4e7d84263222579c34b069a170a50fc3f515dd21961a5834d1cc1216630788c9148518d631a8819045e1f9a420c2610f9518f61308ba50b3118d60b084370fce07ac71f82350f1910de57984370f1a08d43f3443795e6287c432882d0eae0cf41a3834d0a82151c25a84a7096607843d68861108200e473e88590aca0b440b081930c6a18dc31e86a711d222cc4c58685093612546de8ba10916381c177816f02da17342618323193637d4378839b086e142a73ecaf30aea39f2741c12515013a061fa88049cff16b424a4e7d86920d2c1d34e758e2e15ba735c16b1ab52bce4348af31cd61f2a32fc9e50cbd39ae4368317062a0c3c739856b0e2e195c0d98e0f04c2287c2cc4d63807a179c2e94af39cea21a45798e730ada1c5c38688cb0cae358c0b282229aef0ec41d34d6391ea35dc43889fd065a20b43ab821f0e3635c4416833d1ac52bce735854d15e539ae2b6870d11ea39ac2c84d77943e21941a3834b069a151c2e081e11aed39ee38b88cb121539e62068ab095e72bcc2b94e7789f615c273ac81910ca0d1c50f834d0a8e081c3e54e738ab63962738c55d116d287e50f87ca9cdf054c0c04a1f943e219418a8c111c2e13547278e589cd309bc14f4a1f8f5a287c4348ad384661f9a50fc8650f960c546088e170f5a39a43f384d51cda2b4c50f88609cdb0c5418b834b061e0d342bf85791c1e2cec4384e6b8af23962734c7ad1cd615bc2ae8e689cd71c3447a88650f960c546088e1709aa39ac4fe88709cd71c3447a8315062e0d2c187834d0b1e15fc7308e0e9cd32184733c17b0fcd3996091866a9cc704c44734e6196761f9a569c4ab15a5397e0aa81b0917322e42b64e5d881a217246bc1611742235c46649e982c227a45d04a1f943e28d272dc15504a539661a6834b0b7621c272bc3d10776)) (q (ReplayFast.packedGroup 6 0x25364a68888956b04c431580b90aa2087c32a865311861b0c46a8665053e09a42df842908ba0fd42cb84d5156a38f6277866d090d2ad672484868eaf293c55a462b817218ac3ab82331c67309c2bb84af09720b743f687ef041637462b287ea984f0f1c3f647578aa21d5c10f494d8aca226a3abc62b0a4a0df405c86531186177446a8665129a1dd443587bb0eae07ac62d8c2902c231046ad811b19b629340e78c26929b048c4a64bc197820a724a6c525054a0a7c72081eb04d223143cf8b2309d613cc57d462b8aa218ac10f466d82c21e7a315c13106fa02e432686550ca6230c47486c311aa1a4433282a5053e07ac0f382691ba215dc315823309722532315c7bb0b7a16fc27c84291c6614bc242848706a20d4c00b815d15e60b1c3da866f0aca19b431582d302e21262719c4d50a5a165c705c3f508bd37461e58dd1046625364a687e29ba31ea44a6c94d1a65345e2a88b2d965a230c10f4b2d8a9a1c8c30b4a8395061eec64787ae950715440988a831ca207ac6728c3a950722840f58d168eaf382c45040b9859602e43ed463b95061ef205cc2cb150602e20fdc749053d02e616580b9045e1fda05cc2cb10521ef42a8863b1152048c10f88c30e462a4444a81fb113a159444583bb0eae2a2c660885100722cb405c475785961d5c4144a918a9a2a420fdc2cb03f60f1c1e88e4d10fd07ee2bb84a71ba101a603481fa91f701a447d4a0980d228220fec06903f914fe034853e83ef01a40fb431b80d20c6a4c7c069131d2b060348ac0851f01a414749c580d2271258ec069163907fe03481fe8e0b01a4382491180d22442036c06900d937462d088a28c770b2c41487bd10de20f43bc85690166154431d889d0aca222c7198261101a048c10f86550ca628bc2ef85dd11aa38f46e8889502c227a424584d50652165c46283f50842106443f80e51c0a321416280d101aa1304428869309661754451816d1c19374616587bd0166374425987578eae228a71ecb4f1696374444a463b8596048c71e8577159e12b4451885102c218ea71ec551043e195447e82cb0a9e2a0401c88511a260f4443f8b7f112938ce2a885991c1f13544f44e0b83d605842d34dd388fa1b8a6c9c7a10b421fc266ccb0d00152ffe62f815d0e0d2ad604a8954923b24745ea486984c21f5a165c2cb10d12a9e05d8aa71a652ace20d84231a550d3666c838885970d3416585630fd60ed43f483bf17fe1f8a1a6c233069916ae47e8bd4869b0b2c1a685630a9e15443d883b5077e2acc3d742cb869a158c2b08ab50fde1fac3d084af169e0b2c55a87e90fda15843f7834d0f421f9456782390fe21f7c20385aa956b158455a834d18e52ace55987a8956b158c1a68ab5169a0b2c11987af0f522ffe2a78551156724945ea45ab8a9e0e0434f86bf0d4a1784465834d0aa204c46928a490b56331c060846318ea07bc6c942cb8ac20b2c3f7871f88fa1b9a165c34d0ac231cc1a682cb04662b3c3db42cb85960d343d0856110e21fba165c561069a31cc16583f5069a15342a882330e3e107c55987ba8e3f08cc2b0834d0ac62ad45ff82cb07ea0d342b087ab0f4e1cec38f87b2859715841a682cb0fde1e84438c4af0aed0b2e2b0834d18e60b2c0598561069a158c55a8dd305c221c42a88577095e1eec26e8e33043d0b2e2b0834d18e615842b1834d156a0e242d180b31ba60b841658311170212742bb4dd397fe1fbc3f182d9015d2ffe5ff8c7384661ed25ffc233067a1ea2579c4af095a1ea255ac7b104661faa324c0bd018203bc03e8648869b156c1a6856119d9276e01c8551044219543298a2f0bba2d6c05e80c10326063c0778c72869b276c1a6856115e62ffc6e98abb0ac62ad41da822f159e1fc26e9c563103a05846e083f50ca31544328821c9b830ed463cc55107120adc4ba4bff8b422bce2b08563069a276c5ff8af305c237046e98c79045e1fd420f87ec98f3158c2b08bff15e60b846e98c79076a0e241658337045e1fd446287ec9ba72074413881f076a107c438c871071137064ed834d0ac22ffc5798d0d807215447414c798ac622240b0863518d3194c46a87cf090e316626a8a3a97ff1fbc117882095e7344c55bcb571029276e2b089db15e62aec57989db156e2dde11787e8956f2bcc4ed8563156e2dda5bcc16109ba236a5bbcaf313b6329c5abc22f0fc52d462a88b37843e153c32a88fd16fd2bce4ed834d0ac61584410881d1036329c5a6881495a705842a78551194e088442788470caa23f45374abb845e1fba40cc81910952ade5a68ab5845e1faa4edc55b0fae05842ad834d104a21ec59b88a504c6156c43d854f0aa2088432a88fd07020fd432988d5166e276c452434d869a02cc0c1878d85320912287c12315010d361a6850f078e1e3446186348f1b143c3c6872315de2a1e1fa816110090d36287878d069a158c2a6855111020ed4500c161043a20144bec8c307ea2ada287c97d069a143c65388748a1f28044be80390f1a15440b085a1194e087446c88530eba20bc43c87ad1186135426d84e3094e07843328c690a86152c1f0850f06c63092500c97d0ac2329c43b497d8f1a0d342b0897d111a212454585a1112d25f63c6834d0ac6168c2a881610b42087446186650e4627f462f84e312fa22043b2883310b61fb44238c7918d2) (ReplayFast.packedGroup 6 0x276c0168a9907ea087c32988d511861994515857501722a0c449888f0b2e13bc3e84a838aa2087c2a788c30cca194c46a8a9907ea04c45418e4d0a262ad417b8def05b52ad6289854903c2310a541c8a11c922dd2515c02d05ae14940f58c3b14560f443154a2b974e224a4edc22f005a15d416b80b90aa2206c0b0821d118619944ed85a110f2393472b88750262387414f49db8aa20b5c0b0821d11861994117881b005a15d405c80b313b621e47268513135200a472b85bb04d20a4443a83a502620f6c14d81e11411276e2a882d702c208744618665045e206c016852503d618ac61d83d110e925fe43b856510e512f61df83d11ccd00b601687a1016600b411f82990aee0b5c2a887e9043e329c0b08653156e235425984871c36135426e897e805b15dc16b854f0aa208bc016881b0f4a087c32a865311fa23546538161102a121c25984d51c3616844ed8826805b15dc16b80b90ad2153c2a8802d0f561ebc10f864d0caa230c32c88fd0cca2f5457987a91cda12cc3db84270f66111c105802905f211bc23b83f502260e141618e6d088e1cec3d387ab0a9a15444ea85bb04d20a2c1488ac1101a147c037824b049a130414d81c3019e03544a944278aa2087c46186650caa28bc2a7813119a62924663829f16660a9407c81c7123100b62bb82d701722cfc016858b0b4212f421382dd13a6082c56949d3994e3a32213c58b09663944741820b0052111c4ea85bb084e2b0225ec55110f212cc0b082dd043a12f4430c8c302623874332829e897b21dc43a8565041621ca016c54f0aa200b425e821f0caa194c47e88d510c226f44e9859709aa38f2430c551043e195447e854f114228ac4f444bd85ae15a42a8887d10a61d7470f884302c200e44f4821d0f5a135432a865303d2078c2cb85990bbe23543e683f504c2381c245880d0652048c0758c81195d00b62bb8b3f03d62ad42bb8525097a0b840f582d70ad200b42a8821f0ca6235432a8a2f0aee149425e82d70172153c54c83f5129a21845bc8a8311252de646186650ca61a440f58b7890c3111c641846f02260be44304a838a4a115c541494d82c2121c26a8597129900b601680330036154443e885310ee05844f4821d09aa195432985970b321f342ef85dd11aa0fd41308d5b149a20340b786731902174a287c5510a1d2de62cb84d517812cfe16b854d0aa2129c2568819191218aa55ac1610f5928ae26a89db8b2e274e1fa83808c57274c2a785511086213c10f81610ca62a6446a83f516e90b5e31582d7046608e43ef42d78c5602e42a889db0aea0ed41e582db156e18d4719803902c2087432985dd11aa063c243816b094a144c16b84dd1c350b5e31589db07962adc31a816105ae248461342d7817218ac4ed83b51c6615d41e582db156e18d401c81610aa2087432985dd031e05ac252851311aa12441178a2b05ae208a4edc62b0c6a18ac68b8e33017202cc55a8e1b149e0b7455b83a7015e111c1178a01102e1d2c0b089da95db089c1d64ab58aa22de40598551156a08fc0b0821d0ca6235459f497f8fea25fc3df4ab58aee149468b84bd05c218ac719837d0ad2154411788171026209c4f48161156a135426f84d7146637042cc86550ca61f0c50083f504c2177c46a880d0916049407580e5002a03545768a4c9d13108c5d74e339c6608bc6e8cdd10fdd38ce40e85651041345e2bb862b094e345c70dc8231a5b08bc3f84d178aee12b4248862b016615342a88ab70c6a32240b082d70aa2087432988d5145608fc59fc7f50f7e121c543c263125128ae1178a01167e209a500c81f128f08bc3f646358f4a0e6611787a085af154401c8635025e04740b0821d0f5a19540f28a2f0d0a28ac16b8399017918d601c855102c208743d6865503da079451786850d8602fc5158d33073203ec16b462b8172345c5008575076a0f2c16d862b046638cc3f88dd10fde26a428982691a8616ec0ca84290a920d3c4a3462b94020f2c1e383b50aea345c31580b90a9a154431a8e6d1d1a399c01c813102c208742d386550ca6230c46c81e903c628bc36188d50cca1c8c27184db17f602fc5f8848b053e164415880f91c3518d614c80b3047e0b6c2a68e4d0f6e223c442884b026200e472486350be2169c46188d90c1e07a40f1872309c6136c05f8591013a0fe462e4a019a2e0a640598a01046634b2500cd170c5602e45438e8b149e0b745008e6d075a0e9c7448097088e183c52487b294032804315497d8a9a15440b0897c940315342a88a009d1b21242b288449d1715342a88e491d0625f610e897d1b812a1e2bb8d170c5615342a884a70f6e392410e88c30e462a1c2c84d179a2e18aa744c551119d2efe32988c30d2219942998bbf05393a1620d834c9d07225c2b288849cfb00e46b34e73844e2a72736c7b50aca1ec2733c88d0aca220272ec41f0699396601c8a80956b154410f462b853202e4059862b156a08cc6968575076a1fc46e887ef1352144c6cb8269158a16ec0fe84290a920d3c61389478262251c14f4d2d9a5a1fc255ac62b053202e4059823f1cb22ad472e8575076a0f1c1e582db111e22042b28e4d111939762a8821f0166194c46a87571cb9398613488f09cbb223c7248b3f967e231272cc8a1149e26f42ba83b511120b6c2b2889b1c9b26a428982250949)))) (q (q (q (ReplayFast.packedGroup 6 0x230c47e872317aa01ac426889f096e2eca60acbd3005a2d7c3f98773041e0b2c54189d3088e16ac1be83b1166e0eac0568b7903fa12dc6cf4b79805a22942a88b7897a700b45af87f3104a1dcc3b8883910ce083c1658a8313a6111c059854f0a9a15444a589d510f609a41458ac1043e2034037864d0caa230c32c85df11fa1994126824b17aa21341dc836908ee11bc08983f50842106414d83851a56070c64080d5058613044a94bc9964634aa5d9c5c1117e2b025bccb2d113d2d7e2f2863496a313ac6954a839472229a1c8c86d1119083e2f2802d041e21ec5a88890841f083c1c88a830b561574595c22b0fdd2a0e016820f0b5608ac3f949d393a615742af888293a7221c2b288988723083c1c8871e932f1efc2758e38872308ac2d542f3871a0bcc1c8498d88460c6a42ec28b0451192617f844185920c6a107c5e5005a2244107855113a6087a107c02d1122229431586351132159444388250882227c3b987f30ace192416e85ab041e04c40598551043e2a0432a802b145e177c36180bb012e0ebc214844d1416165c1fa845b01d605041a78bc88c9316ac01684b706d626c43eb4441805a22642b28887112204c4220884d05ba154410f8655145e1b0c05d898d1a6511060168565110e04c416580b30aa20ecc10f86551186177c3618665054a2ccc14f81e7088202541c64441914a1dc441c886707ea108c20d80e51a5603dc2608a230bae035435c84411656117a31ac02d178918ae165802d114e374c51c45d9883638122d5c5ab005a2a0a2d5c62b0c6a265c2d58649160200b45d985d88c9318ac31a85ab132e1924140828310ba2ba43a28447122227144798d9290bb00b43f946498c5618d42d589970c9227542af855d1106058460a8b788c9318d42d5862b132e176601685d90c27275444345d9805a1fcc2b288990b422f4a2d5c9970c6a18ac14c802d059615443bc886f114e28e42af81611116176430984170b42088445186550ca616ac51785dd10a200e432445d9859600b4453855f1116058451c89970c6a21fc05c83b905b216842ec88a3056e2172309c2cb005a229c2af888b14720ec45af8c59088628641d582cf05b2025c428803908e611bc089834f0c2531661658e05059600b4453855f11160ec40b08a390aa2168411088a30caa32842d58a2f022628f44284c1589ba36ea5afc2cb005a229c23d8a38932f18d43158c59132e157c60a80b316be111c4a589d505020a1414187e90e8a329c488806d0fc60da4621c3b908ed2d7e2af8551188605842108c690441265e01688a5132e2f044434997805a159444c87f30502265c59185191a5610845af4c598c5618d401682cb0a9e154445388a90abe05844458c8310fe088432a865311fa23541c0848707ea31643ed4c83883e0ec463c4c438abe157457488830502265c5918c278a320c6a60ac7f5189a22225e0c9d517670a043f946498f5a063c0e2864896f3157c5748a1111092a1e01c821a949b144418d46358c6a00b44488b51005a224443d8b79149a34344264a4d8c560b2c01688a70fe621ec1d98e01150e2f0444f8161114a0b842a8856700de27a410e84e30caa194c2ef88d5091604944c38015009e2ecc5264a87805a15440b082210ca623542438a870fad2de6016862b110e2de401682cb114e221c3f9856511322f045e9ca11113d2f0601685a111492de6165802d114e18ac3f985651132265c28c8bd316eb166c687841b1a552cfe6d182dc8c6b154431a494b812a252a59bc87b11320b742b28ad3910e2ade2238d76956b108420c8d2a95071ee42ae8a2b8f6a11f437049f788fa380400549db8aa2058410e89d3918625fe3918a90929b208c2738c1490c313b41b085408c6b0584513462b816600b412245ab87720b6423d885d059238122b3cac10b7e16f4228850f8a2e01b227bc4f7109d02e605c885089ef329c43e44bd90a212e43de40b981721ef2213c84f13061f1a1cec4eb15f5062e0e38d648173329c43f402d805a08cc213818b0aa20e7405c418b8972062c2bb44278aa22cdc05c439d843e195447e854f17aa1f8a17bc5670ba50b5e25787ee817300b411982d6805b02cc05c823f053218d41ce82f7017200b40c58e26873b2d4417bc0b905af0b5c3f4418b87a21fb205cc02d0aea0b5c2a785510172062c3d78e6d043e2d2c32a85ab0f51062e05c822f005a15d416b818b103638cc5a58ca7156d062e05c802d0aea062c2c582f7191e12f44e98b4f15a50bde16b855112fe05845a7821d10c221d20c5c0b9005a062c17b83bb07a2274a17bc54f0316154410f865311aa2a641fa82f713ee2b4a17bc3bf1299062e2ba82d712fe2d2c42180390a1d02e6117802d0aea0b5c05c854f0aa2062c3d287ab0f5e087c32a88c311fa19945ea87a907a21ecc09884270f6e393428989a905ee09a42a481e10535062e117802d0a9e15444ed821f1532195432983f511fa23540c58ca702c220541e8881f14de2dd4413418b93b600b42a78551043e230c33286530bba19343538a990aea0b5c05c862b0b1610142d08a2b1c9a144c16780291cae37241ca816115a60bdc2a0854903c2310c2dd8429073a025c05a818b02d611ec114829308a62c7418884f6945739441e888188c5700b42ba82d7017228ac72b83d11c9a18aa515c54f0aa2) (ReplayFast.packedGroup 6 0x37124bec87b12eb0dbc68448418256101c5cc880d0f5a21a445247ad8af22cd42ab8a628eaf15e42028b108bcb0f2472e403b85da27cc01d402d8bca00b2382c98b16c91bae4f286e88d9f108c2f9c47b06350bde1fa845c806f0dac572402d805a0bdc3cc80370b4f08b43f9455194ea163a17bc2f7006d127e15e816114a22d8a17bc02d05ed126667784dd0d9d0bde11d8041845e1e0201bc03700821fca165c4ab1b21083e3eb84f109d234aa035c44d0b7500de01b804100d5082e3a9882b107e36942e9406b805a08f43c04037808201ac10582cb093200dc3f182dd0f420f0c0b08975056e0af43f483ad01860e3a01bc20f093201ac020803704160b2c1e182f7159e0f0c4258e49111e25d422382b7057a21e41c780c315390bde10582cb093e0f0c416820b05960f0c2a8897f118608745678e48806f01ac0208499093e154401b8b2d0f7500de03580410932127c2488161093201044e181eb00d60b2c1ca85a30aa208743d68653003600dc2ee818d0aa2087446186650ca61a442d38bf7053a03c40e782f6893f082c16583c3159e1f2c3d082cb0aa2127c0b0821d0ca6235424384d50b2e1fb422385bb08321084613449f8aa21f8c5af8906893301043d0806b0596082c1e187df02c2154410e86530d220b842bb84b312ea1fc424c81eb003e1eb400881eb02c22fdc24f44998aa205845e842cb84161e8416583d7079e1f8c5d987e885971e846e884990fc60b6c6c2847b0fe20b2c2a8816112ea087415e86530fd2235424384d50b43165c665898c8933295c6e842cb8b421fd2105c02d0f010106016820b0f3208c41058825005a1e6403582cb015625f43ab8041114a276c3dc4041805a1e6405587b90ee601044488447077a27541d4829115820b743828abe8083162c44c802d0f3202ac3b9877110ce15440b0897513d2087442082b709aa0ca432686550ca6227c32c88e90bbe23542b38a0916c60b1442683c106d6010418082cf0256101c3eb80eb00de13542a685510412013c2a385f309f21bac24c84e502d605bc262885d1962092c4064a09805a1e643b9887b076e332c63c84230016260623f8d2a9083154410e86531186177433288411c19022e2a0808b0a8525f61058bc48eaf260444845ab883a34aa24fc1eb0f5a25d42a8821d1186199432986910bba00b42d38c2900ee03c45f98d628597082c5e289d2841708cc03585ab0596127c1dd8447005a15445a7823513aa1df43c2820b04d2330416e82f90f2e11dc0f58b07022625c22f1c96d0535127e1dd8447169e16ec24f820a859700b459b806b0b5608d42f187570595178e11a802d160e178a3abc4a715160b6c72645e3805a154410e865311aa12b43c48b63090e36ac3c744ad895a2a222d5c02d0bc628245bc802d046a1df43c98b070b5625d44be879709661e2415e878f076a08d43ab497d83d625f25bcc02d166f08d43c885650f29178e0168a0900d6178c25384ad16f1178e2f185ab805a15445a58577046a0ed458385ab0f11178e59b85e3095a129c0358b79846a2de25d9c161057a25d62a8897496f300b42a8877d0f261e5c5838789043a2d7e0f58353177d178e2f18b37805a282611a87849407010403645e38bc601aa4e1c7a90b42213a49fc93f0b1d1c7e0f58d1a859700b43be82cb0f35178e01682350bc61e5c28989a91c9a365c562829105b601b450482090efd178e01682350f261df42bb855103d6178c3c48353177e30822f1c02d0efa07ac39b878b0a9e154417083cb0f1e2c1c10e85a70f5a194c461811f0266270c2ee8665007a356c61485e3039e17da035c06b0e3e1fdc2b087ee92fb04ac2d346518fee158c3f5406b805a01ac119862b84621e62257c4af09720b72035c02d0aa201ac45387990f7215842b18899110e18ac1de897d114a0584328821d07ea194c46a8a0318f221ea501c02d0f320ef45b18a0310992a0e2618c6c92fb00b43cc88a70ac6221c1de80ab0ac222642a88161043a194c46a897d10f62d8c4d2884c92fb229c2b18c83110d18ae03588a70f72224431588a502c21034328463582562e62315c06b114e158c443856111321ee401687990aa2058410e865311aa18ac4ad83b7109a2d8c43d462b910e280c426848b056e0af443d83890836108c40045a99042083e23e895e80d7083c0168551046a1df43ce806b0f36158c3c88b4d0f122c1c10e897d0b51083e107802d0aa208d43ce806b0ac61e445a68789160e320c2d5c21d0b532ee43c742cb8b421e5a107c02d0aa208d43ce806b0ac61e445a68789041e2b3c1da878f160e0b2a107c02d00d61e742b18791169a1e243c287930efa15443cb81eb160e087432988c30d22199410742cb857a25d2107cd1b0b5230a2035c79d0ac21e52016c02d041e01ac165855d0c562d7c4e98c4d0fdd0b2e035820f005a0b2c45386351782274a035c5510d1e01aa043c417132101ae10782cb005a2d7c54189d3088e16ac2a7854d0aa22f4c452808710f6087c32a88c311fa1c8c5ea806b109a227c1dc84b706ce11bc1fa859309aa152c10187d6810f2ecc5e9802d16be1fcc3b9820f05962a0c4e984470b560df41d88b3707562de40568517096e0d9c0368087082e11ba5d9c02d17a622945af87f30ee6083c1658a8313a6111c2d5854f0aa2305443d821f0caa)) (q (ReplayFast.packedGroup 6 0xdf450148418156124402b812b080e0f345cc8705114a2034331829f0fae09a43d6c26102a1186638286628c1725b4734411984620462094c5c90c5a05c2073c7150d8624ea026c12b08620b4402687350e66232c34c86c3053e2f4c1d1839b02523132026c12b08620b443d683a315460e6c6f9855306ee09cc1388c8d01421414303860b0c321abc2fe80d90816013419080e70c4e1b1a3d6c12b08621ac435388cb0d760a7c5e98db702520c84138895319f21414646434984e2020467c89e312a50c7e4cf856e83f7104c57741d784d223ba08cc11903ae0c7c41288290f4a207c41083c307ae0f3c40e881503f6206a18fc1d7063e0d221e6c4130f590d261a48890876f2c6446643498f660f5c42383c311020f3c5af431f83ae04641a4831f114e22a41e183cf111621fc709855513cd0c7e18f83b707860f3c1e68b3710f90ede43d88a5076e1aae59b8886863f0df442083c3122621041e183d70d560df418f8b2c8d571d8442b8831108a22244418579080a1aac577484190ce20e43b888990f7222942bc831f080a256c577884d0d571c7439487230e4e24e4465869f0d86379c5e98dfb0eae174c0ac837314dd0d260eb8349046a229a1ecc2131c250d260eb811906921ee43da83c307ae0f3c3d887a90f5e10c41b782d107361aa4355898b0e620af45358b890916135440683170cd90d260eb811907b22594095834907860f3c1e68877108637f443c87cd09de0c5c42043498256259443d884d076e221c218834910832b6c406472b8e5639a21a4c58b0fae09841a443d9846a04ac2038b99101a1c1433186bd053e117413487d707b210c44ad43d986fa0f64055884114e91c1645988c914cd0f3644383cf10e507ee1688bd10e0a1aa20ebc1d703f620a440f8e79104d07ee0eb811903f62254446885b10661d943d988930af215bc38587171272232c32b8de7185507ee0eb81190ade1c5c38a88cb0cae1b0c1e68779107a1ef4454812b081a268c52a8c1503f50f365df805718c60f342b7870b0d4e0edc55f8c6d16ca0d145e0885e96cb15bc38586a708622db438b88cb17a61c543618e7908622d944274c639cf221f2626c3771a7a2e525e0ccfb107d2afe15982b5106210c41cd41d7823202cc0eb88170e9620a440f88210ade1c2c38a86a712721b0c55f881d08622f0440d83cd102a0b4467d812907460e6c283855306ee274407c85fd0c1602825e0c40712d12afe40f83b700ae206a401c5850426156236dc2dd075d075e62681d70156025c08c86db0ef220f443787bd113a222c02b8a550ade268c43f870b0e2e07a40f183cd0d4e195c4288c1505a2174c21983a28db7075c055809702321b6c3da87b1157e10c41e686890f521c2c1688d868db7075c055880283af313408c86db0ef220f443787bd113a15bc38587170d4e232c32b812b00ae295460a866b053e21fc0f481e3076e0f342e9888b10a210cc07c8d8a82a305440eb46db8db604645e087b50f561e9c39d87b1157e04ac2188689079a1c5c38a87a911961b0c0948cfb17a60a7c45583210a0a318a5e0c6db100731b42b9870b0d4e10c45b6868b04e61c5436180b3025629544d18bf103d22e5462c8609056602841d1468b88621c2c49c86a7126a2f044e88df30b6a16042c18341100604ac3454c6d8ae61c5c32b88cb0ec2215c418812b14aa268c14f8c69982a309a5b6c01d00420e8a5b2c12918b129d64f281d69407015c439468b86821c54361871711960a8c1908a0303c60b443454a0385460c8423081e91725008e0118a02900707ac5b646db876e1b6c02b87ae8db715cc38b88cb076e1b6c4018a7504c2015c3e64a7582a209a44854151845205441294803921609bc02b88028db70f041db85730e1a1b9438286da83af08a412981d70301244e53a87ba823308c45b28913102e204c3a588290f4a207c2b7870b0e2e1c3438a86a71272195c4c586c314aa305402b881b076e0f3440e8815086204a462c81191b6e0c84230868d0b0232344e880f907460b8c4fc4c598ade1c5c32b8a55182a1c2c49c8c591c5a174a094c1291bf131662aa88d292272d944898c4d912a216c41987650f6615bc38b88cb0cae319c615ca55182a3084335829f184f07a45ca4c21822e049c2e94c1582b2088a52ac21711a5244e48983cd07820b845b28a5500ae21fa52ac56f0e2a1b0c38b88cb17a62afc633805710e6214c3ae8431025619ac471832108c207a452a4bf38d2e0d725e9c27319a92f462188d2696d30d045b44bc192721a9c1598df310612de600e8021157a1d82489cb6516f215bc38b870d0e2a232c47a86c317821de443787bd10a222a40958913081a268c14f80fd1bf6078c5498a22978315bc38b8657182e2efe73c87ba96f32de45b28bc1177e2c944084bbf8ade1c5c4658bbe978309842b787170cae2eca5dfc12b1cd2001a5bccb7916c92ee64648a4696f315bc38b865700ae2de42cd86cf88361b3a5d9c66d04452de660b87ae96cb08d45e24b5f90ea127e1b7849e966f10c459ac12b12fd2cb64448a9d10f92afe3d887af153b10c44ba4a758f620c7c3d74a639c5a1a2c2d74a51985625b64b688cc941322145dd8c2a93b709bc485872b17110d264e186690d86117469983f50691270e3eb88a5053e0a9413481eb15ba2acc1a4497f8af2) (ReplayFast.packedGroup 6 0x4245248435002e27fa641c2c3070d31e662c80cb18f209bc1508c83191309843bf4c838f0209bc15082690e6e1e1c3c58255019a04ac20380e50c461884461866312da08cc3be4c7998f2032c64182610c6a1e0a641cc7901961cdc3c3878b13061e5c09584071216198433189390c4222cc46480eb0446087c00985550aae085410b89ed0b620e142ea842d09fa0cac3494c7981961dfa634c2330f0129a64598a6898b33164448887b080e31a2636c661127227b2634c0cb18b21e64448887b02621dc438286630c1e1af45e98903054a292422e874908621824631c0a517a3085c5e84c59819631643c9885b10661d9443a856f0e2e1c3446586570bc2232446982230aae0e0c00b871b02460a7c33580c100f22e5262cc0cb0ade1c5c38688cb0cae1784464810918062f4c02b878f10a604c4481866b04e2313611180c100f2003c6b249f582ba27d2601c2b505620e0c4174109803a292439b40cb819604243fb461b8c360362492c92518652396465865711c92e2608b8c26878713b41e141099712032c3ef8109047a032c60187f51cf21fca601c109047a300a615c1ef184d300e06587f3180604ac4738bc114f5300e0658c02984f174c6b08222980704ac3f987e50e8615bc52a88e70cd61c5c38a8be504e609c431386c31b6e33fc2fec463010217f46014c19864a013a5e0c2610f7d2ece1d48872854704cc151808108c5173e1a283430b69042606581090fd90f0e273831a84b310c46da410981961e8412c80cb0211096606583c30f41037612980dd04b10f0e06583c30b9e05844028e251c71039e09580e685e704ac17945cf8b9e2eca499c4ff12650c3e26a830e8b9f032c2e787a0966b16d42d985831a99028e1b783730145173e5e080cb0fd22cd421684350b9e04263e487f481bb042406e45cf880e1f843a1812b17320a843df826113061fc40f58d19134e0a9410a821702be198c2e786211807187406c80e4966b032c6018b350fe9300e20387e50fc21d0c095897d17321b1c39a82a10f7e117c13089830fe207ac1ac8d19134e085410b8c0313d902a605483a8958f0d3c5634a0789ce281a60ac579080a164439488cb18ce195c6b24bf993061fc25e8c37315312f0606587f300ae1fa25dfce7b0d112ee6161830d861a1392494c929116d263620d898c8787032c3ef80cb0f42032c1e183cf0fe61d0c3f087e5133f267c2b943c39712032c3ef80cb17720f0c3f48a9d0fd523e647c8aee9773032c3f987e90d121c3438a86c3127610c43f583c117721f8a5d9c0cb0fbd2e2606587ec8e7f01f439f4b65858a122a53dc26f0fb9032e11880ca93c736242fc40cb846a032a215ca7b0855032e06587bd1052229c44a886f107a1de4095856f0cd6238c4f187170e2a078c45188cb0cae1b0c3ed829f1a961d242e983f5081a09b4454881109de05225afc57f076d032e11880ca96631f44596c31715b7098427984eb0b36106c18d4aa58fae098453ac31709d62dd250ac4b7142924c6498856a94df104c4be872915dd0ede10983b694cf155446d4205840a0b4466f4a2b853e19843318939116627b410e4a1586d60c1a065c23501962244344881f0f661d94419885b133d280e20d8e8893cf03e41cf411982fa257a065c119019616a24e1c97d0e51046608c80cb19d9046608c80cb1455128e44d89c30945278e0f481330cd5046606581190d11128e3948dc2823304ac08c870b0e2e1c5435388cb0cae1b0c251839508622db455f8bf112d9128e38b8657119604ac14f82691386128c42b8761106225b2251c0ab0452128c1d649c38cae232c3b4883510be25b2065c0cb103e22443d987651066216c4d1ca35133f1c5c4bec8cb0cae25b66a5891292cb085c10f491398ce308414f8c27054923be2068e3a8f5b0c84144c8ab12a5039e47c8dc28197032c3d28825183628d2065c0e702320a243d6880d0b0a09bc06580c31216198449c8b890b662a9444340cb89220464406826f10f6242c33089391712032c44347ad81ce0a2443d87b90ee220e4433812b0f5a22942bc8dc30e3a1ca449c88cb0cae379c5e988e5854a088c10f81e91ab11eb668287ac8f93370c60c87288f5b162c43489c285130a2422aca3506931c5c32b82f58366001a065c0ab075a0b741d5838d071e0fb417a8455020a032a179c8e514690a2614482f301861b840958153045228d413488e485e7039c14487af0e761e9c3d5849102320d243d880ab05e50d260958431135e19ac38587170e2a24e446586c317a60a7c230832111560d22179c3ad00520b7417983ab071e0b241f6800b08fe2bea39fc08108c10a2651a87170e1a232c32b88f50512030c4778491146a1c5c32b88cb02560a7c13487ad043e1f2415287c50e7e085c6344289851202ac04b8a350e2a1b0c38b86570e1624e43538c6d157e10c45b683a3073e0d042a9837506ee32342828c1502560c843464289946a1c3447a87170cae232c14488ef82560a7c15281e91b8621ac41d87750d17088c5988b948513046451a87171196195c14488ef0e161a9c2488c6d08622db43d682690d1523be3e7890b0e7e1f243e28431025609cc5fc8c58851312445d98261050e1eb41348289075a0b740118a150195039e073884180ae2092073c84108620df44be843101ce15ba420c841110e))) (q (q (ReplayFast.packedGroup 6 0x1d7e4658daa82e7249c0b9875f1279294e294829c927b1eac3d3873b0af21c444fe871d0e5224e446586570b620a7c1118503023604b40b28d648ebf09cc138871113fa1ca44658657043e088c10a821702ca2cec3af41738af207ac49e81728c833414614417382e619024efc2b1090905ce493815917f2115c24884dd03d615e42c787291196316c391895d0d3e18fc1398271180a29844ef8191003e05ca4efc01b17ea294a493c4e11b3d19060f58d810539138626e81a582c2364a0acc1a50f761dd441d886b1142226c3fa82350f3613fc0f58159053a249c672415989fe07ac134827104e613645ca8d4b0ca61a442988533064633e40ac44d9825a316c01986650c2218e461c80b682b32fe422b81eb09fe09c413984d902be05645ca44d9844622cc6da41a58af2138439d87a70f561edc3da84ff1b3e13645b587350e5e232c32b88f51c760a7414f81b318a60ff40f3811b0349136627f857904de09c413984d903de2e544ef8d59034b1cb40f785f90c82354c357871d0e52181432b81a5042a087a4efc3fd13be2c4226cc4d91ab3103c54b44d989b204b4649c2a50cc62cf46b044d984e609c46ac84ff0af22e544ef8d5709b2324a4efc3fd0b221ca439186570d3e087c4ef8dc1802e1c6a6cfc77d163308d43d044e19b3e1fc411a84e10f2d05660ac871b1aca0dcc58c4dab8cae316c3454d9f9b5608d46cf4a53806600e45294db58c6e1bec5ac81930a6600cc5294d9f9b3e36d249ecbd9127a2fda6dac7370f0e1e2c5374dab8fca1d0c3f08a6e857f2a5c2078cb7057e358252eca5d017535be3da87b709fe1eec2bc87ab0f4e1cec2d187111c8a324c4fe816503de079c38e87291272195c6b78b6a9ac323d46a88d6089c315e441b88630eda392411188c311b21384332872309b6138c138827318b616441fe8c5c9b3f15e449688f791ee246a3f3c7e702e1364e46c82229b23282c6958d8b8842165a6c4c421083220026c3c59b0b3210645054967896e259a585c3bd161535e615984949aef0dbc1a34d63857a15ac6bd870c9a330b4c24a4cdf8af232862b5870d11ea246a62cc3fd0b212fe62d1829906fa07ea589c71506771b0c5f84331803a388a0a6cb1306760cc40ec814c85730ac400881eb1a9a0ae401f4b4b919229b25a0cbf90f7d18563b8861517f5210625c8b4a86bb073c24b41fb968207ec1ae81fb1036210440f4b5389e62eba5a0c1fb16821e9431a8b52968307ec5a080cb103e206c3c28823080e29a4307870d147e205462c8b670446207432a88fd15a931662b78824968307ec40d881f080e2d025a9ce7710492d060fd881f0196206c3c2864f14d2209435e82230caa23f456a8b4110390d760b08a9c85d30e1c23180c100f62fd4174835d007e17ae2f58696968304942318b4106a62d4a54ec7a50c6b08cc3ef41fb8196316431a81fb0f1e21d443e8a9d0fd2305470e887c98cb085c2ac4c1584661eba54ec57910a620bc3ae89031b1a1984331842d127222cc47a85b113fa2bbc261832d04461a340b282a38e36043a0fdc63518b20a8c44987ed19be07ea47cc2330f6507ee11188c30e4607ea3abc123082623e2270c5790c9a230c49c86650e4616c414f8c6718b627f4577811b0bf20cb426183fd0d5d0a8e62c863509c20a8c0658c8f19421fd470a8273191e21ac3ba84070e0a198c3078913153a2922151c0cb0f261e6c15182730f0208cc2028aef0e52232c39b87870f161df469187568547101457787270d861ca4465871d127215e439b878b154216c421a8c1503060a7415181c9116130562028aef0e3a24e455084350e4e1b0c39488cb0e6e1e1c3c5877d05461d5a270c63518b2319413982711a32305444987ed04661d94419885b0a4a1ecc7208d5902be13844fe87291196195c62d8d6489c3138426c8d610cc6316c6b2895311860ff43918aee9ac322cc71d821f07fa301a6acc5790446269c461812d0e462bbc6298d511af1346662c863518ca09cc1388c15191e20ec3ba886b0fea385409881eb18762cf43318665116618445ad8d64982b032c3c587870e6e1e4c3cd8781080a2bbc39488cb04661df459987578eae057c60a4c658c6a31640658d591942032c6ac88931a321d94419885b18c935663c9879b080a2bbc39488cb185234f6634877c9a3734f44c187cc8c6b042443a8c591a3618d469ec2610f99346e084887518b2346c31ac6350541346e43a8d1b0e1309a438487cc9a37242c33188b304460584686c7af1a1308cc3f446d18b06122c24384df0da1042662c80cb02121e4c68687d104c2201c1378d089a1b0424686888f13061f42663c59b1a1e331a68cc7b31a2f08cc3f64d0d819604243c98c591a1a09a413787ed0542095412980cd033e048c29287651066216c2ff8663054a08cc72045ff8c4222cc38280e1043e088c1fa83ff0822004c2aa8215042e167c2e684d50bfd343606581090f263164684c123053e1fb433188b30446337e1198caf82c21eca63cc4eb035e06ea084c0cb18f204c4657827318c6198c30786bd054a042452480c117e201e45ca8a9d8c122a72631c4070e092a7654e840718c517fe2ff868c998f2bac21245ff89fa17fa657cc7901963286098829f021e198433186650aaa155c10a8217127222cc464861113a216cc1c182231806) (ReplayFast.packedGroup 6 0x1c5c3f087430fcd2fde2d6803d0fe519ee1b7867a96bf00b45af43c189620f022fec1c70bf919ee2a7867a972f00b45cb47ad97e21eb2171c2b105c52fd61fc8c9094a700b452943b7805a0eda54ac55f1cc929c60168a94926715844994a55805a2952102c5650409249610b892487830f045384bc384c231e25dcc5651aed28560218a1480af00b402b4bad805a15b25c4c4ef1c2d298672b8cc08b5b02842d6823114c12da626f8e5e94c300f4530856d0e161c5c49c88cb0c7e173c14e819103d61e9c3f34a618c821ee22d6c03d0f3215b438b88cb053a0a7c0f781e7022e16b2050c0a114c215b438b88cb0cae244c3a187e10fca09cc1388c2694c302845b4823114c12da62b6870b0e2e24e446586570c7e087c2aa8bd90322244c53941918036007c39d81eb032129ce32b822304e609c40b087a7184d29be066825494c329840f781270cd5298613982710b5b1cdc3c587870ada16b438b4015802a013a4b6c025015a01b2050c03d0f32028401e893d0f71244e0f78609824e0a922d6c657184d0b8e1118dc1043d028e32b86270446087c07080130e350286682803d0ee2219c3cc883912fa1a940f5827304e225b448982a50c9a1824093830f05c602840518c64861f154c53742e3807a1dc443381eb0fe60a94093883912da194c2ee897d04d20b8c44380ab1cd608a2171c03d10ce1dc413982710bee1a5438186b10d4a07ac1b78abd073e2f9c1c185ad061e2da41718532861f1c0c36f81eb17f2115c69c8c6e833300f40cc88a511420c3c529803d114a21ac41d877504e209cc469c56f0e2e178432b88cb024603044698223001e2982537cbe719f1294e2b7871713e3232c47849ef824602ea187c199061e259e3cd893784621fd20ccc03d0332259c49b803d12ce27c4433877110721f9c394496797fa09cc138830f007a259c3cc89ef13e3391c4fe49ef90ce1dc441c8b890e51259e01e893d84621fca49bc5790ada24dc2b687171196294c45e430f861e1eec01e88a50ada1c5c493c77510d620ec4be430f861e00f466f87b8861f15e4650803d05cf20e43b8886714dd0b5e27f8de303d605120cccc7f113d00f65fc8199007a0b5c25a8233169e0b9c187867f8fd6290c352865703660a843df850789de0c5a173cbf9007a0b5c25a8b4f04660b9c54587e285cf0af465b86d70d5219fc5bc82bd0fc21fac1688a731aee12544f982eb0a0a141c1918afc85af00f417382d704660c3e4938bf885af2fe401e823313de0c3c16b8b4e861f0af465b872f0cc61fc43f287eb14861a9432b821f1772155414e85b10a5229ca173c2e7061d247e25c87e2861f2fe401e8bf70fc612e454442e7833227bc5fb82bd196e1cbc30786d70fe22f7c15087f109fe34bc09187bf01820c5c173830e908b048c48f8a42833300f465e803d178612d45fc8199169e2fe401e8233108a249e3f183d114ae1fba422c2bd196e1aa45bc8a9707fa15e449387e10fd624f44c24199807a12d45fc8b4f17ee124401e84b517f20df416f884507a20662422c579124e21143f18a9707fa2eb4521801f0fc224f2422ca9707fa15e449388450ec220c415e89f083330d9c17f8967033237925c4c8cb0cae2e225e1cbc317e92fde119803c93e324f44f88c330ca6230c46a872314d6381c5ff848a97eb056401e4bc3807a32f44f7803d046613742bc89fd0e3a1ca439189391196195c4ae8bd9177216c414e829f0a0607bc08d89df044605943a18d64977309c413987430fc22e26111821f02ca298638d8d6509b234a24f7c03d047a31a23f3c8cb0cae0a7414f81ef03ce2e220a2c4ff09ba15e44fe8ddd1c96322c38e81ef03ce0cfc474893915e216c400f81450fcd056611987f0807b00f45fc815913de294446186650dda2f0c15046ed8dda1e7a528c1b304460a84376866c93df00f46cf46ed84c20c5c59d84eb0b3618f620c8afa807b2fe43768159007a02cc249858b0c7a0a842c2826f042606cc326865302c219645eb88d514a227bc43189e9098a0edc2458371177118f65fc8159007a1bb4059849319e23924111865311aa18f2064c1611c7d00f65fc86ed07a20df401e80c9092500f60ac86ed05c200f4150816114a2298201ec1610446194c46a803d0c7b18f43ea403d82c2088c46186650ca61a4446a85dd03d62a144d38bf718ce006c0938c210bce058c01e4a618f2e25c611a87f08ddb05645308ca702c2088c326865917ea0a842c2826f0426092c1268cad0ca623543a9883f0b16048c067897103c607a42eb86ed02c2235c24584c518792fd6653815914c2109e0b08cad1096162c21382610f8d2cee2108d30962313cc5c2485990b23212530ca61046a389a530c789160e16da0b9c419063505665fc815902e6124c1e68caa82e70f340b9493d8d4a1a7c32b8723043e088c4fe8c5f042a085c0b28706819333041b383d109660bfc18380c9059a2b24643492b8e3a1ca449c88cb1542316c633843b0ba5249e42b836f0f95176e2bc85910bb61c8a3e5c341068a0d0c495458386c60c6a249c3d11982011a0acc1590f762284249864089b3046c62244938f9605643dd88a10fea21ac41d877502c209cc138826903d6088c3af84d90c9a194c3698b950bf217742498c410b060dc46af47cb82b21e6c0b9c2350fe905660ac81730f95)) (q (ReplayFast.packedGroup 6 0x1f8c315816502ba23fc3f580210a5528a6278854a91ff15e413982710fca1f843a187eb02461ccc3f786f70fe213741ab89fd11fe309a399c2d114fe00d4306462b9bba14ae1e387a10baa1fc2102cb810a561a04026802d040a059419d8733054618ac47c42a382ca15e441887611102240c33188f5054637da399c04d005a0cec61c8c6514510cee2bc8bd910b61ccc098833a945309c41398579005a23e4098843116da251420483f91337266c62f84db0e521c9c51486570d861cfc6b2499b8d1a355c38d803515010816026820513691f2e44085f10cc6240a102c04d0af21f2c63282048f9700b45ec88570f961cd42ab8d46840b37740168c39040a23e4098843116da14241aac12d0be210c41aa899a840b30e4622876508620812622cc3911f22fd6168802d026217c42188cfb17ea1af419084610a0a0d546ab46d9806a22c2295cb81091e14ac340c2330f5114ae61c802d188a0594637802115fa0b4436c804d18ca314c281c15d02ca048c14f8663087722cc47a821f13fa317c6b882170e0d00862bc802d09ba0d5c4fe871d0e521c8c49c88cb0cae1a044ae85cf0b6216cc14e89df0a0614ac21d8d650042006c1774c6f82ba05940268c6718a62bf463282d10466048c30687ab006a29fa306c02d01822a0430685570d4e23a473f839a94ff09c464c8b950e3629fa633c27104e615e401684dd13fa1c7439487231272195c4ae8bd913be0d5c6298d6486af07bc1ab8d3e988b01344da8c450099319611987a6988b00b461c8ddd18a62bf41688c450db30d141a186d909292bf637a86f718e51bd611987b68a1309c41398579005a016c11186f50c9a230c49c872313fa317c271850915fa16ba629c2330e7531166b38c3d828a09c41398035116238fa61cc2330f61300e3f6862b805a18aa5b6cbfb17062db25c0c161009a270c4da8b479c9e136c2718753105620fc0b0804d166f38fc4be81e90e5235c46ab439d873a2012563c04d139f05844dac123136a0a7a4e1cd6b00991b0623086c105dd1c0e3f58b370fd91bde1e38ace8c670ed469b4205803a007c102462b88623632304caef0e52178405b448f805a00f42478d0c8bcb079c26c45ab805a00f4684448f809a00b401e8d6b10850c3615d84e3091d0b9e3eb84b7136103ce20b85aa809b01340798161061a1ee2079c04d0fe61824319804d0bca0b9c01685a305321e6406580f3083e0f24315889f06ce25842378113085228aa319c26f101a013401685a305321e6406580f30c56227c4348d868c5701342f287b905ce00b42d182990f32032c1e488670ee220e40f5897d12f611f438b87030dbe1b4c29285a31132394c25d8d2f0a662b1c24545e581e60134173802d0b460a643cc85e5019503ce02687f301e61826026862a81e701343dc88a50af2219c3b8883912fa1ca439a89fd0b2235c4196802d18be088c461866518ce18246ab8953154203cc14f460983d21822186c93d0f310b9e02687f3009a18ac026887b0f72058417382230c9a194c32c88d51742122c161804d09aa0284452886710721f5c18b880d04de1614109824d04960354262830c85cf0134173887a873b1db441b88630c650136026823d0ded0e4e674839313560e7446246f7939e01344e182350f420a6401685a301961bdc0b08a330fe9273e4e7823d0099276e11a87ee939f013411a87a102c201344e185a3053208d437b88050e861f843f286338af218ca061c0c30759270e026802d007a234e11a87e88def0f5401680ca8d732d3c25780ae8bab12d42bb404d9a7a175435c879b0f022d1c0c18b0711a61e4c016803d0f1e1e2c3c387370b461e5437b841b0256182c4928797149e1e2416e804d17021e42492c12b03d6269a37bc02d007a1bdc3c748d3805a00f43c7841f0ded1ae62ea802d007a1e3c35c86f783062c1c40246b98af21e2c3c387370c670fd44e185908bab00b401e878f078e0ed41e587930f221e242ea879b13b600b43c587870e6e1e0c02687950d9e17fe644859a8bab00b401e878f078e1f243c9443d8b36108c20d8d9d063505162b0814481eb008400f849a814718cc37b40a1814203d452980a301420c3e40682b982462e6207ac0a304e609c413780f5101906660bd822881eb02842ad856f0e2e17845d1837d0e1a232460186570e1624e410f819911a5028e05081230146156c2b7871711960ae414f408f81ea023c19842b98142028c2ad856f0e1a23245f781230e2e17845fd88cb1a4a1c2c49c827311a61a3c0ccc55517b1028e016803d0146198433189391166087c2aa819916d633b20ccc0a10146198c459821f042a15544b282230c42232c016803d10ce20e43b88123033209a43eb826104a609540cf80cd01c20394009841107fe175434984fd09ae180a051c0a102460a7c01680a102463494152803d0ee2219c05088390246066413487d704c209540668253033e17fc30781ef172a028409180a30e6a1a9413985d70d7217e42f785e717f2115c18780c10176273c21e83310b5e2f4449283ff0571273e1b7898517ce0b8c008804f139d1e36059878c980b00b401e4bff84a62ff6269815509012fde1fa8ad493270ee416e432b870e0cac075417d820e05f44c98228833314940168198814300b405045ad80460c02050cbf70b5a1f942d680a10d12) (q (ReplayFast.packedGroup 6 0x370c206871d0e5223a44658c3b0946158424d816b030e08a404b860888771d94419885b12fa058434a4437886e3332187c021073a2d34010804d016610ec249839d077e0c3a21dc39d005a00f43d78021077e00b401e882f0eba214c010804d0932393c43c84d506ce12cc525854b0cce194c0f08c5b0d160a721cec62b073a224c010860d005a344c3dd816111120134218813114561dd441d886b113609c413984310262359c71f897d0066061c36386df092e14143d6439d8c5601341ce87b30f6204c4218897e873b0084315860d07960584026865102c213947408aee861f35bc24c8e4907390ae638187f4810f0084187884100420ae41878299010e0efc2138a4f08760134319880d04de161428689030cc2198c49c88b317be00b42d98429074e0b6448487b48c67013413086750f3d10ee010830f077e18ca187c2b9010e013418787ed0fd610ec5e0880c81b30364070430f8466008418783cb0aee008418783cb0c660ae402684b30d721ec421d880d04c21e7a35cc04d0cea203421d8a088ceb09843368cad0fa918ce2bb80870f660584010804d0966390471f452b980a1eba15cc2b90a5632f217bc42905ed14ae15c804d010e08cc3f687e10e861f9428187e10e861f9435944e5805a15e438e893917b21ca432b87b311021d94419875f0c650ae615c808700420b84026830f005a14ac435883b0eea224c3dd81610d720e5419e889b136a25f471f827304e21b4c36f81e90bf22e8424586010cea0ca428284e48d73013409881610eea20ec435802105c222242188a2b04e609c46b4897d00661b1c2eb846106422fca295c087009a14ac3e487ab0e761e9c28187a70e761eac02686b382621aae13982711b86194439481651196195c3138d65187601d44c34695900a1ca450f4651961e370a295c04d0f66273c0b0885b10661d94151804c861f021c30642b9809a14ac11986510fe9021e01083d1061e0ae401083d1010e00b401e804d0166124c7248a3310f10ae601083d105720c3e25c85768573021c026830f04c21bb43368cac810f021c65e862a810f1a5401082b90c5608cc25c83d1009a02cc14c87f106ce29843df8a150406021c4d646958c5608cc340c04d0ca31f943a187e105ad18ce6a5892a8c57008402680b3092614ac45087b71c9226d441b876d10c60a8a295c04d0a5633c43dd452b809a12643d5873b0f4e0b5e2bc86170e52195c46581230a060a94692827318550ae6016803d1a1200b401e887d009a1ebc0b089b502c220bc429875d05471d7c39489fd18be138c59b41fb8f3e08cc3df402185720a8c01082d703f629d43eb41fb85ae0a8c01680210b460a6443d81fb0142361c44f42d785ae0ae221dc26f08750ae615c880c891f0dbc48e81b285730ae402642d7804221a4151c04d01660a8c247852b05ad0d561da82330d710b5e1518355009a0b5c11985db8fd6176c3f642d7891e0b5c010460d8532109e016860c8547109c010804d05460c3a213c3550042109c026460d8b4607ea305c161173a2422286c88f1c9204c4305443b82621432213c427139e1ec421d85db8862242c636810e884f00b401e87af084e210a2d5c651007a1fa21aac021009a09bc1aa880c893b0b746be435581660d5424e85ab0a570ed411980af0d660b7224ec355093a08cc3f1449d86aa16ac138827305ae127411987bf04c22d0224ec12304661f943f087430fd61fb4218852a86ab0d54151c2a30532168c05983b51cba15dc11f8633093a0b72151c02d007a1ebc0b082a31a362062213c161084d10ee16b87b2884f39f43d7435584e209cc1aa84270f510d560168355026210ec2188b6d1ad61eac3d3879f04c2260c3db852b9a661b1c46586571666309a21dcd6b0f610d566b586ed0f650b5e1e38e5c805f27f4577832d07c62a0a010c0210fe600840178891114a039c295804d004200bc4488131114a09a416b897f087610a404b83af03320b7216bc021114a00bc3558890805f00843f98021114a00bc02688390ee2219c281402f804233b4010804d10721dc443388a50a5600bc0c1884d09220b741e6887b07620eb404b802d05ae09c4139812306aa048c61e8a8e805f013401088a5109a219c3b88839005e140e28189b4805f013441c877110ce221c134802f1132066404b81230176183c459833b044500be02688390ee2219c0c182d1024618340178c3d02ba1cca295c0210f1a0132284c5f70d2a0d7a21dca5d1b850c3601681fa854702840f5892d10861b2c5ac4021804232fc01089c3109d00862478021076a380402680b305462d0c6be42a3891e008415183b50af200b418685b3085233344fb82dc861b01344f8873485470a8c026830d11f20ed4098840d1a82370a186c68118ca0c3411987aa861b0ed418681650876319c57e443b82460ed4186827104e612440a282dd18a60eb404b83558676198c30782a50db202da19dc15d02ca10ea186c80507ea2c3c57742a3958e0ed40268b4702c215e4016830d05462f6467e8734861b0ac474085da854700e418681610246088c32a88d9145e136c05b801d166d081639f88b080432e04247804d040a00843f1802d06760d5460182a30f950d56016833b0af209cc13887e10e861fac3f681310862251420483f906aa05944cd43559bba0d545fa85088043) (ReplayFast.packedGroup 6 0x1bcc3ec461b880e0392306c365041228a2304c7b5112e28f45458848821f15fc08745ef84d22034511885d00de2c340ee806c8bb70e545bc8b831745173e0cc82448a0703f428145b3857e1aa45dc45ab9c76198a295c7231aa5148e0788e548a1f104c54b450d8e521c8c32b869f043e02844c2450381e203e467144e5952e103c09681ef1925134e0fe84a3896a152a249c96f0f6111c62df85bd0896143a21bc26913a9109e05980b0863f157c18f8d268677224444f833b0c2603341b7825b19d6025c3f9885d192e330a1cec5bf06ab0fc44ab433b9122104c30980e5133a2b52187c9e519b21b9a173c5bd05c7134466142b9980228b462d420b8fa227543e741c9881e35720bec57d18b102866e08222807b05f40c180150ab615bc38688c90e2e178432b88cb0142048c14f82a517f60304138807903e600f4323417d802a156c2b787170bc2232c091829f054a2fec060807902fa1eac539417d802a156c2b787170bc2048c06088cb054a195c0c48222821f084c58d403d85c606ba010c10f004205f4187803c828b0cb424240218572008400a855b028a05f42b7870b0e2e24e4465865705ce0054050855b0446087c14e829f12ca0a8c0b28555024e045c19d85b10392082a19dc36707a60a7414f81e10226271c23b8419085216d427c8a070a8d0b9e0a280150ab6028415c856f0e1624e42e7871706760284173433b8eda20dc4be42b9804200542ad82b885af12dc2a44145828a043e08787e8828b05140be82d7061f02843f880150ab60a8c3f18e7506ce1f843a187e512fa1e8425b89b10f7d0b5e137800702fa051416b80150ab60284134830f046239dc0b0866d04c213bc56e8b3b0c7a1672187c0150ab620dc3b688630ada1c5c4be82e784621eda16bc0150ab6051415cc17d1cea02843cb80150ab60a8c3c483670f161e1c39b897d0efa12dc4d8877e85470af42b6870d119206be556838282fb00542ad85a30532032c5fc878e807b00f43fa4145828a1fa41e687f4828b0084087c78f10a61d74417810f04621eba087c99f0029008601080150ab615b438b803d124e042611887ba809b1e9c1588cf4807b31fc00a4021879a1e6a00ac04d02462e64406803d0042005455240e788fe25ea064c59b1c122aca010c04d002a21ec01682990b4600f408480a1113e00841b380e70446230c332864d11d20324091829b178a22646b381e1005a1f5c277854b0a8e12dc27c8497030e1ee2064c015007a21ec050889f04d209bc406802d0532168c064810881ff0b3c18040e782c20b9c3dc40c98fae019e277826115ba2cec2ce8aeb1a5500f600a803d112222940738015009a20e43b88867114a00f43598890807b00543f98015009a20e43b88867114a140c00a804d10721dc443388a5004200f41e2826904de09cc13881230192019c1528e3f0676198a033c0150f72013441c877110ce1f5c16b889f0406008425b83670246203401685790166168c14c88b100de01d408787290e6a2bbc4fe83f509aa151427c85af085211c409f810101fe019c0cc8523035e096a087c6570c4e088c10f80eb01c2059410b84010e36186a064c01510ce1dc441c804d02c20a8a043c98112f500f600a887b114a01343ab80151072219c3b8804d0af209cc13881231236104c39488cb0cae189c1528499184d005602680210166005401e83bf019208cc1aa8a4f1afa0b3c16c8e01010e1f943a187e10fde1fb43f881311a5e1efc36f88cb1cd2203459787e68193005401e802109720a645a78426807b00840648145149e021c66e803d009a1fac3f287430fc21fb43f8843102fa043a0a2c03d0fea0ae40a280c9007a1bdc34087f0828b00f402680870192051466e85db02fb00f43df8745010e09a448b8a7a82a326342cd4145807a0ae401e814500422a2c3f84145807a1fbc01e8015030605143fa40c98b4616ac01ec233002b0c3c0a88021002a2d9c1e5803d010e013419e80c90f661ed43db8131009a02cc0be839d101a1cac5bd40c9809a00f4010801502a22d9c18783cb010e02cc0be80c9073a203428681eb177634021cec1a30902055404a8ce901b9068e18c84d301b905f6134826f17fe20320a8c04d01660a6411f817d02a200f43d987b108620134010830f149e1bd43d3873b0f56043e3f3810f0e6a27b20a8c17d00420c3c527804d02a204c421b81511a0e01320a8c151007a21b20bec04d02a202cc134826f101a021c0be825482a300f4010830f149e01340438151073a1ecc3d887b503461eda1cec04d06fa0324098839d086f2214724843114550e76016802105c201340f58d010cc2198c33286670d4e24e44c586390d22173c1ce89d1157e05842c08c410da10e762e7883111062dac0b08c4117961b42064c04d1c8203220a8c04d016609a4137880d04aa041c0a8430f8c1a00f600a808700420134059849319ba14ac6028cf110f100561878021073a18ac016803d10fa013444981310f761dd441d886b077e058460b897d100a38fc4da86550da60fd40f181e904e6177c5d0848b0bf203ac19485ef00290c3e010839d061e183419e804d061e048c21b87ab0e761e9c3d986ab0a05126603a80ea887702cc04a4437809a0c3c091829901660e7411f860d00420efc043804d0b4610ec073826904de203421b82cf0876)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x219c3b8812300b20d2c14d86e709aa164c38e87290deb196403d81c304951b9e0f0854b044e1b9a1a5c57f0826048c331834b0c4223d4075832f0b251bce22388ec8ddb155c10c83810d4a178431380c101d6003446e46e7875e0bf416e434b8afe104c02c81a18cc2198c33286590c4218441258c8113de23241c08b5506e20d2c0d042e582460b9236dc51109ce151c286c1e11219094623d8445063504364ea84470b76077c6d182510cb60a54286810d0db5094631e844718d6275418d841907e609442cd46d993260eaa368c05911cd052e1b18513095638d42e08541131e052a365c8f7053d1a2e145868a8d73371c42341cb8516072a201c40319051ad610987dc8d57016414f8cd10ffe203234ac4cb0635196e08182948c670c6c22785be8c2b087c46f86748c070a8414585b38b7e2b2c33a44938466298465d8a8b06fa124a28dc4a71c9914361b38447188513963b982bf958211c208dcacf094e144c6f784a480cf016414c80b302f212843f087430fca1f8c3f887eb057e1394331829f053a046c0f380670a1a174a250c3bb10e208fa0bcca611b0a12d42898ac51352350c45f8179051e365c14a443f87a215dc25c823e863f0b7402c803d08ae32ec3f087430fca1f8c3f787f10fd60afc2d98a970cc6183c5f483fd081e0a7421f8d530a1a1ad2172c05901be1fca0e4cc0d07ba11ca0a5c33908e9019e0e4817d1aa501660a5803d00b20b9426a87f700ce06cc32988d504662e843de406780ce00f402c850f1152204413087da80cf016401e806706de143c45482690b360fd41c08a990d4a084c313881114de082a172c03d00ce0dbc28780591152165c1fa8a990426204418b87da8573084c54c427b87ea25a2105c12301c9019e01e80590a1e22a4033814b0466082c2cd85970fb6135401e80590f7a143c454826111ae2042105c3f5007a0164033888b029608cc3de802d10de2f4438286d70c1e148c4f78c85180221441988b4d03a6073c24b889c8297016401e88a710de1de409182b880f7178406081230bc2189c4f780e501d601c40474067807a1fdc02cc07b04d201642df842912e9016603d836f072a019c13485690a1e0df405980590226082c0e5880d04262a641fa82330295072e2df8ca90395016603d806704d201642df842906de00b41ca856919c6025c10581cb101a06cc109864d0caa194c54c8a810d4e23f446a83f500560e6c4c28597056e0b9426a827b04662e843d9427b8b7a1324591827b086e0c6a13dce110f8e0ccc1e88e42839716f442e82330395082e03d802d00ce09a402c85bf053202cc3f68b2304162e1421b87be841710a42de8af709921fbc2cb83f508ca33cc2bb82d1123e08fa03dc12300ce15a413d880d036619543618a2f042609b4135826900b216fc214820b19a629242038bd108b60cfc03d8330841715a440681b30caa28bc2de85bf04162204591844b0ec6215c05d831f06361f3c21bc42106e713cc2cb420b8b7a27542df844d0ece216c2288569101a06cc32a85df145e02ec060831f0636082c279859707ea2f44075807106610c7e264851b0b2e01b41fa806f17a20cc213dc269024616fc214827b080e1c14173c6bd08b909ee13480590d160984105406782460dcc13d806685c713b418d427b805a176c15c834106860c7a085c229032e0912050c3550e41019e41c8373005a0dbc28185db007a019c307861111662324332821f0366261415280a1038e196c13d40679072219c1b9802d06de140c2ed80c100ce203413581b304262504326865500f223f42eb8c3f0ab1019e1b980bb012e1fcc1ca805904d221a414c80b3048a21740bb85cf0e32019c1738add0a3e16f2033c2550e3216fc2de83f102160b8c033845286e7048c1b9888710ae1d8415c4373886e00b430a83730ade2c4c15c43738db220e4433802d0c2a00f429180bb018212840e380790bae0cc45118965042e0dcc5e8864d16e2161c2ac44a1967a0a9433188b312ca1b4410f443784d22754448885b0eca0ae20cac229048a065c0ca854a857300b401e86b88397128433a405982460164134850f086e00b41b785030fea20ec43587750572228436586330d2a074c0e381cb134e2cf41528663119622cc4648965043e0fdc5f38555042a231c61a86028d2b143c41d886b0eea00f4511827b166607bc32d8663167a1c6c4674633886e09a428785690fea00f402c836f05722284365802d0a0621ac3ba88930b7e10a42258ce3012e17bc11981c7173e1eea15cc02d0b7e16f421485130d2a338a02cc2690a1e10dc319813111121fd435588a10d96016415c86d998c6183a02cc50f10761dd402c81c7167a0a943318665116618444b2821f01761b4610a89fe8d97143c4a081eb1c290ae628787f5007a21ac3ba852314460ae470a46ab8eee26f42b385bf0b7a11342888c310aea18343ec44378a1e229421b802d06de140c091850f10d61dd401e856f0d1e2a5438b8213038e178435544378a1e21ac3ba802d007a10dc44981310d7315bc347866b0e2e1ace10981c70bc2148c355ccb5018110de287843711110bde2cd82f70b7d1a5604b82330ceb19d4114468b8b7a166c58a8d0f0b32132418d46819a1e16642648d2a8ceb0774737412d825a311a31ec4ed1b1518e61b883808c6722244ea88928c57) (ReplayFast.packedGroup 6 0x170203dc07b011f101c0918059021501ee03d80670246016404787b31c82341414d408f837205d203dc17500ce037c091805904662d9c35c840700f6186414d407b880e1c145b383950246183c4f780c100f201ec3d4883f0312078c111808f0caa177c30d407b8c1e1b5c2038395024632143d587b5005a01ea0bac067024601640ba87ec82f3211c3d98cb3111d01ee5238dad00f61a92086c5ab053d019e06f8569024601640598067032e08cc25681a102f20e540e5880d021a123c0e487a88343298428d419780ce037c2b4812300b202cc0bc839506de09ec1058197039620340d081b1039307ac0e441b186de0e5409180590e761eac3d38e6d14a20c7c15c41a185ca1eda0cbc1b1041609ec0bc80df032e307c5444197824601640d0832b032e213a195ccb3190a228430788c91b950c7e10983ff0822193432a88c30ab228bc332858713de0a6c357809d03de079c2fc427b82f20dbc1ca806701be15a40598233151609ec0e5880d091e1ea4172c8d713660ae213dc0df1516019c119837d04f613dc3dd427b81be2a2c03382330a4a05e41b7812319d6372c04b86a50cae1784304856504f6321430a427b86de1eec209870505721aa43014179824601640bc820b04f61ec44428c1703d6178a13dc0df00ce08662238e7313a9082e03381b98466037a0bcc0670926037a086c84b10b21eda033c0df053202cc033843f021a12843f5812300b21f843a187e50fc61fc44228a43013a1a9446586570536079c615410d81660a6406f843f00ce0b7465d87eb0fde1f8c65c87f080cf019c06f82991516043433f87e280cf05e43fa80b30532037c21f8067063d05e6059829901be10fc0bc8a6119761fd46e8812308261fac1b785db0fde2b5467587e10fc61a9404e809b05722a6416885e10c4e08546798dcf0b96082a0d8c0590246065a0d0c7bb032f104c14f86cb1696198a06fc05914a6037c0918059112205d6203810b8c320a7a06fc12300b2037c0cb82e502ea362402c812305ca042c0ba81970342221c2cd8597036216fc145880d03720726667829a83732034091829903c207ac13287b904262a040dc817b0056067424784b1109906c60cb8445039220020d0c4470b76146455a84470b7614644ea828b052606c44768d2a832f0b940cb888706de0684145880d043209461fa82b884330b940d08291021605d42928597039208645c385ba843311140eec4cb1a5507261728175036310dc3eb41a1832e221c1b789d305ca042c0ba81230b7a16fc2148ce3012e133c2de8b230d02149414c851f1a56077421b885d04c9065e172810b0a4a06c20bac05914a6048c02c88a508260a7c36586630afe23244068ad50516184a085c1a105ca065c0858251039209ec145880b043205d4442427b96462bdc60741c9821606840e4426780da2b0428e85bc84a30864442825104f6165a128c2510b7e16ec1488b8684a3111460887d48433111c4ea85bb05260a2c0d885190392303c20c88ec839310dc3ea41b193aa0a442238de90b750686085863d0342144c12885ba83430b9408581a10c7a065c091805906fa02cc4e982df03620db436d831b083211142cb846f11e616ec29b83dd01060d2a0d8c1a10c7a0a6415f8063027e06c463581c908321b120d8c63d088a1b1427386db08ce165a0d0c63d088e31ac18d89d505160a4c10c410b832e0cbc3bb88a105ca048c02c81a11112157c15f850d021600dc42789791485042e09182e5032e0cbc45081a11112157c1b782990216203c19788a1034222240bac55f1651042e4448777114202cc64b828b164616f42df84711862145c2148ce3012e217433a810b02ea18340d882670e310686197883b10d61ddc3ba8395088e27546cc8da30ace31ac149828b09f2226c40783af18621bcc1fa855d0246016427281a1065629b2272c55d024601642ab838106571a6c35288e9119601ec6d6829a8343048c02c81a109ca0a6c331862111920caa1d7c31d065e226c2ae806f072a20ec4358775024601641d783f50b260684536869b0d4a23a4465807b14f20a6a2c9c32f10761dd409186ec834301bc091805909ca068414d44e5824601642b8870b0dea1c5a1d7c89b088e2c7c16e8a350e2e178458189ee865f048c02c86d10a9a1b2a0cbc2e5113e065c1978445141e0eba197c2e5065e221c09180591416364427285970a220db41fa854703c20a6c6eb8662875f0cbc16f877306fa02cc20c84451646165c0e485bb158214dc29c808308de0f741a5c9c906050cbe31e833b088e275463582931b22086620c86f2832f016409188a50826227c1a5888715aa1a94465829b03c20dbc3b982e5032e144c2de828b158220341b6857f0a8e1354532419782462294209889f0696221c56a86a50c4e03ac2f080c1001a0164465829b00f20dbc34d88390ee20b944e98197067620342bf8a65065e086219dcc9705162f220cbc89f0696274c09188a50826221c56a86a50c4e03ac2f080c1001a0164465829b00f20dbc34d88390ee20c740cb880d0afe08662ac821911b9065e44f834b13a62294209888715aa1a6c353836f19d6025c3b982e508ae048c145885d067611c42d981970c190d2e3b982e50ace0db44ea828b1b46111c452834b0aae33ac04b86d9075d0d2e452880d0afe01bc1ca84131072)) (q (ReplayFast.packedGroup 6 0x135427984eb06360f843f087430fca087c4a08a810caa230c0f381ef0bbe1b0c33288ad12062fb413489530b7a16fc2c380e189f210a42638d330492246400680e0820f0f1c21f8e5c81b3004c0fd806b0466013c3f884ef096a080c2cb8ccb0a86108c52640c984c20c5c2cd841b1821028614587e8809f00f46844013820e1eec009880d0246013c3d8873b0f4e1eac087404f820e1eec009880d0afe1cec3d387ab009e1edc30b87291196195c5f6812311e20a941358c2a809f041c3dd817501b201ac009880d16ce042c16e8ab702861eca009c1070f761cec3d387ab01b201ac2d1824702ea004c3d8802d021a1edc388812301421ca430b8d510b2a35c42aa8415043e1a4c32a88c30bea28bc2ef8665053e0a94064804f016d04361458a4f0b7e16f43d4842909f2144c28b87b505a2125436e86990746025c737885c8143048c46580a1053d004e0ba828b020e1eec39d87a70f5601ac06c81fb076a27543d98131029e1c44206810d0b2a25240098728829f0a2c39e8567021615dc2df85bd04121134288853715f612040a78051035a06f20bac7a1020f01ac1198106828704c42bf8213005a25040d9813f1502193432a88c308120fe400d8bd70d8619943918bf117da0a7c6a9820a820f050c083880d02ea1f843a187e50fea1fb43f58131021d050e14c8107101a05d403580d901660f1c21f88710baa1ad401687e10e861f943fa87f119ae1fac3f187ef09ba236c1ab861705a205940ae871d0e5223a42ac88cb092a0ddc5f6850111c1041e06c806b02860f1c09187f50fda1034083894f0219050e123817500d603642d185d5087605e409181430fd905e614c80b3087e25520a1c7430fca1fd43f887eb081a1374083810d129210cc0a1417580d6036405981b881b303640bc410f99a2043c10540d9807a3054035407589e62d42009c1c70cae189c111898713ae004c03a80f71ac90326064809b013a050c1528e3f0cc618844598e3b043e105410a80d88143032446580a11a9e0a920a1c1e703de288a064c1b304da04fc4a088c3082a1004295404f83ce07bc51180f701c2003402740a19196195c2f08627054a088c10f80b703ce07bc10a8217001e288c2e280f70bda03940708415009d01ae01e887b03f601ac0648261101a050c4488b9b03f601ac01e887b0286224409182690b7a16fc21480a109d613442cb83f508ba1b1c46586570c4e0a9411180eb03c2055c02581bc814307ec01e887b00d6050c3dc826902ea0324130880d04da09ac050889f0426048c43380b31566165c26a819705c206cc4a08a810ca607bc48c88d502ca004424441758b7e16f422684cf15660dcc69541438192098421b88c509d634ac2228b23028629f2050c03d10f60324130880d024613bc1018597118a0fd4559889115c231ac1a7842908b637fc0d9406b824607ec3dc87f300d60284452889f1072219c3b882990166334414f880d0cc619941458621116623d430885bd0b7e354413d8175136a35c410f810d042a085c20a8225118e13440098721019a038213dc4471122103408640a1824602820cac3b1167102860ca888704d2229444f883910ce1dc42df8429020e2244050810f84da043a083c40d1c760b9a050c0b3101a05d413485bd0b7e227c14c844b020e03dc13d84d1014109ee591889f1072219c3b88d2b044a0c743078621116623d4070821f044635446b88013180d05d60d58deb02e9041e41c88670ee202cc08381c7054a38fc3318621116623d471d821f1aa235c410a8415042e03662e888c70c3a004c06c42258b7a02cc28f8bcd0b9d041e40688670ee61dc42d18a230bde01bc083806d03561c82087c57f005a06cc4a088c30e46163c3968375021d0656452889f04d2219c3b885a30b7e27542148891081a38ec09f86630d7a2ccc152845f03ce14b4511859501ee1ca431389d680d7229411280b3007a07ec3dc87f3024601ac668810d101a10341458195112108964528269016600f40fd87b90fe6048c03585bf044a10a440681951122103471d86bd1a8906562df8773053202cc15f844b06760db42788427032901ae1018773053201ac4488141081a043413485bd0b7e159c288844d1a5601441b2860d03360232105c26d04d6084c105422584da09ac109852510ce1dc4105c941116201e454041fb83f61f5a0d0c233076a293c08582dd069a0eb4211841b044e2c2457d413f862a2682079c089027d01ae1ca887b034203cc03582dc83930ed4567849c83730ed42bb84af1af906c66ce8b74829721d41da888080d7144c3b9844700d631ac0a58d2a81e7111c58f8c6b01e50686569887a832f0f7c1a64179807a1fa20bbc1651b4905d60bb82910451019e29e846e80b300b4151403d807a019c02c877b02461b445098a38817305e43fb405980ce00f405c88a300b205d432087bc82f308cc45340b980ce00f445380b9112a05e4445836f191e22a43ed84ef062e165c128881082f300f403388a702ea1ef401e8067017222545b38b8f10a105d601e8067114e08cc0ba40b980ce00f40ba837d04662a2c05c4175807a019c3fb411b8eb60afa06fc1c50539023e036828f115d01ee2aa861680cf037c059817500ce072c09186aa80cf05d403380df00f608cc085808f169a05e2085c51b159e046c28983a5044a) (ReplayFast.packedGroup 6 0x1e54410803d10ee03841fa812305ee225c527832e81c3046c0898205111a1e54410803d10ee15a400a889d0306038416f831d112e011c197cd1f10910c76678879482371e54410803d10ee08144468569002a060c11f83c7113a1dac23c834f0236225c0f58123125a250433388090d222bd46f8430d8ad21e54102888d1576208401e8327002a21dc0c1889d04ea0f1c20f823f109205843ca8039040a22343b5822314b6194c08985dd0236336c44b417382e6166a102c20511320c3418e4205861a1e543f7822d1042081444b802d061a1e542b6871711960cbc685407780ee0bba186c02d061a0f7c44c856f0e2e1fbc32b822b0696088a1efcabb06190c7e1318e08861b081444b8821061a226400a832703d60c7c71f43dd85021fba1d7c23511310e9620289a0863f058418f439f8ba60e7c4a943a384da09ac4f189a0835f07ac6854017835e005c111439f82ee2f3a1c9c1770d19097e12f859a86ab09f412942f790420c9c71d86631259081617b87b502c200b41aa880904260874459870d0ada08144108abb11310e36461872315250d56102882106aa09743e94355872622741aa838c87270bdc3da8161040a2084328889b0b36343c2cc84e706360fbc51287ee871b21241c68795024a0e4a1c6c205071a20821c9c2f71a3e1ed21aac355149e22644fd843d11350e3611687ee86ab0bdc3da816108ae21dc1c6889b164e088c44c8655096615dc47e8354871b0814410827f08ae331a17bc2f70fdd0cae38b870d0cae23d44b282e71bed0bde102822b10410bc6109824e840b081444c8015113a0bc443b82f70f6a293c424812b02c22ea418ec9db0f290bc601e8795040a226442f88350ed20bc42038a470e0a1a9433186bd0cae342c485893b1bf6071c07e8c2685ef060c18e42f19a222122102c29908ae00b43ff82050b46032c3ca82f1120508165d687170bc2195c3ff885f106a1da444e820503161e52102cbad0e2a1b0c38b87ff0a4a217c41a87691a1604ac4858269038e0bdc404826d11ca16fc214820485ef1ffc685890b04d204ac5d687150d861c5c32b88350ed20cac3da8d4b0e921f4c206889b04c20bda0c5c223005a04c405d80c1053e19ac07c8079001e062a1bacb0906350dce203899883871a7c0e14357807a00821aac3bf176d0d2e0b087b4867704ac471432f904207ac3da832b84621fba193c015009e227218fc89d0f6a0c7611e8569009e1e52188c02d1ced0c36016885f106a1da409182730ade1c5c529868f0d6619aa139c123005a1a24529866b0e2e09cc13886570bc23132178c27104e61a2438b86570bc2217c41a876905db00b40918c2713960302173c17704450b965ca829f0bca0a72164c12514b50aee0d08824818f00b41d38a19089a032a061c0c701850a8e016880282ff129c289817e85133554475848684f705841054275878a107c1c6827504f5089611287c284f7107c46283c507120b2434a4275883e0f1418c831104ea23142cd84d509ea098413d8445193e29f404a813501b509ee408802d04f62ca4453427b85c233dc46b84bc84eb231431e84e706360f1446284ef083e0d9c23784450fb5082e5338550834318d43d2816103421f7c11a87850446082c32a8653102a28bc46a8a3f103e329c40d83c712a1082e41184b3041509662898df08493355454d818e844b13ac5a9420b8aee0f2c1e883bf1036207440f82230caa23f45c541fb8b4a15620dac255036a096a0e6c02d1a3a2e820e1c6bf125d06f632686a71a4d06e64b98a42834302540cbc2350fbd0276168803902c200b452d82230c9a195432988e9145e1a142ee8495017a0bb4177809d057601fc6388508832b0c344144179824a25fa0bac40d0b2905562bd84db0b1900be2bc80150ab61c2c38b870d1272232c47a8aa10b620a744fe8529005d053e131877e828b2efc00a4143809e1e6208ec01510fe00f43ce411984ea092c0e685b0821f0ed416d40b58862158c36386b1102a0964699811d025e043c05a839e821f1cd4369874b1026154c1f285af1a9a0c9c0a240b588621b1c40a8d331bfa2084097811d04b20d4c2b187350d0e1d2c4098097016a1f7c08c8269166a0c9c178410d881a2aba083ca910add03b62bf856d0e161c5c32c88cb049603b414e81c3116103c60788dae82030d14715850a81e705541aa825a81c30ec422383ab032a11bc08080f280d7111c55b8c6b11f62c7c59f404f807a02cc0fd806b0026013c3d787ab0f4e1cec09181070f6e0434130880d0426043c3d881430f66087c4a08a810caa230c0f381ef0bbe1b0c33288ab115a240c5f6895304d2161c26b85bd01c216fa0a1c3c7012a0e4a087c04f03f6004c035803d0f5e0434130880d0426048c01680b3020e1edc39d87ab072a0ed44a585770f66087c4a0864d0caa230c0f381ef11d228bc3618665154e240c5f68af304d2174c3da85bd0cf213e468c410d9a1e16642cd84eb08362bea083c4ef0b2e2314665842315f6144463585bd0222114c0d08e18809f01ac119804e81b30984345404f83f601ac00980d9009e0a6405981b9165a203435a810702461fb4086859719960fd4211831b09821fac3f087430fca087c4a0865503ce07bc2ef86c3190222b4144410d81b201ac00981fb009e02cc14c8b2d020e1fb409186b5101a))) (q (q (ReplayFast.packedGroup 6 0x60c1728491062e1f42248c02d0ada1c5c32b81b3100d12061368117053d0b9644884d5005a223c2b687130d221c5c32b88cb0e1624e447482990eca216c5928807043e155410a87ed0902225406584ff1bce1e4c24b853102e207bc31782e4890303643e8429590ea120440f803d0f260a543d9848f84621fb2244c07b048e022a14ac16108f60c44448408b8b7a16ec2a1808b02220a3c0ea843d0529120623d8891005a15ac27d8caf04561fb223ec4370b7d11ee23d8875140200f423e879288f7224c23d8569002a207c240898d13721f42240c569002a207c18f87d088f7224c2b4889508fa1e4c59882a10fa211ec0a8881f0902013a0a8c263063e0542240c123150e211a23dcb31054211f43c982130eca216c1e5847b149e0bdc2bb84b90f6627a40b0821f09aa137c32a86531186165c2cc85df0bba19941fa8263103e048c7208e0d01d60a6c0c98c4102de01c4658447d846a1fb223dca4f111d05e626a88b8811f10c40bc40098012023a133c00904cd11c600484d2872f00241cb445b8012159a034c00900d107f600481fc83ef00240fb443f8012263a21ec00915810a3e004828e886f00244e2442780122c720ffc00903fd10560048a1c80db0024036401d803a27fa200c43517ba1172005c00900150f9e28b82830b810f962aa855714c90f7e2ad801484b312445fe404984b201221eec5f300910cf619e804882ff05fc024426784ce0122085c10b009106660cc80488783295c02443af8d9e01221cbca13009100de01b804885970b2c024434b9422012219bce4d00910cbe1e080488657276402443279b7e012218ec4911891076e0ed804885ef344c02442ed9352012216fcd9700910b76567804885b32d3402442bf95ca0122156c9a500910aae16c8048852f145402442758a3a0122125c47d009105ee0bd8048848f12ac0244205892212fa0c0c4a9009105ce24881808237124428f40e1894a012203dc513009101ae248848080cf11ec024406589220b7a031c4910975017624882dc8053129c0244027866e0ce41c4402589ce165a00cc2af04020902004c06b01c201ac123874500ca018c01380250012168c0b9400982360022009c6571211002600980090dc6257c035874500ca018c02e8773046a08cc374873d007a258c00c86ff026224244618665053e0a9413481eb0e8216f43b784ef0a22165c66584230d89006602e806500c600f44b180090dc609d467b80190eaa1dbc01c81eb0c15006620f8597078e18f403384e70d89004e035801301c21d32009c07b0ec61d140138009004a081437480130ee6157c2b78717119639841144013801215a400a86e3040a1ba43bb806b00f61d8c3a282330026084c672806b0afe00243748be30e52163c2c8832d0d0e092c02e806500c600f44b18bed18b62fac496876700121ba4014875900321dbc28480470dee1d5402482d118a9092e0358745049609a4586424b842615fc3a887590032240c33086630cb222cc47a824b1a96163c2628a40840b1d1408d82350ee505ce14b822882372c94035407b80d61ddc2bf874500520024016807b0dca046c4af803d0e72008411a86e30ee61c3c3b384471615046e03580e184261d14347822f0ee501ee035802d0afe00a43a887590032002401283ad07620ed437f8773065615ba035c74500ca018c02e8aab004a009c42e877b001208a413e895f002a1d443ac801900d608c44cf873c80d70094013885d0ef60024114827d12be09a400a80090dd2048c62540498fde01240358c1d075e0122033c417142e1114033406b84621ed2024c0491136046c0b988768093046c43b8769106a217c3ca80e11132012441082ab11060814446807b112e01ac139889c855700b454a868f0ade294c0e385570e2e140c32b85e105d901ee17b870d11ea1c5c32b807b043d012608d88770092225c18e8b2b0f6901263f78205111a0124155876b12220ab41a581b310120a1c3e940498092227408d887701c22264102888d07ea107c558889a85572cac155888301c222643ca8205111a046c43b89611092012444e802d0f6a0c9c2b8803911361c2c38687150af22ac449c88f50d0a163c15f842908ea0d3c177839714610afe1968049113a15e4292802d106a16bc261840114c50aae3ca8205111a046c43b896110920b741d882f70e2e17843f7822b0f6a0eb401c8097017901261ee8205111a1dac1558049027a0afc3f742ab840a223408d88770ed6107420b831b0a2238c41ef8ac280930814446804905561114197831b07bf13a43e9432f89e21f4a155c9230b810126102888d0ed614fc155832f07be112c1ba8205111a046c43b89610ed60d8c2a585470a2e01b402480510fa50126046819b00910f7e102888d1c62160c23a432f840a2c8c446411b81c22264016856f0236226c197870c82371e5401e882102361f4a1a5c0e1113200b4487432f88261c12193c7b5040a223418e889707ce1f4a18ec31d02e6226a18ec0e11132217c41a8769175a1c5c386865711ea35446b88d751a961a32186c4db09c600b44b2821f044608540b288c70ada100471d870c85ef03845d6889882e7038444c8205111a107c5d687170cae1f4c0d988551011046e102888d04c60c7c59d817281c31e542b480e10f6a0c9c11c882081c32aec186889b0ad2) (ReplayFast.packedGroup 6 0x360068c188acf0eec18d4047849615da007c047001d0e4e0238392861b011c1864273808e09ca1cfc047073d0e8e02383a28317011c0c54563808e18922a8c047172503b602380ec8a7f011c463452b808e1f9a26cc04709b1147e0238c268a3b011c4584331808e0cc228dc04719f11466023897c84f3011c13c4515808e3082289c0470cf5120e023848283e3011c0f8450d808e37da284c0471be9140e0238d208a03011c6b244f7808e326a27ac04719311396023860089a7011c5ca44d1808e254a267c0470b8d133602385d0898f011c35744bf808e1a4a25ec0470bad12ee02385f880b7011c02d44b9808e17da258c0470d1912be02385d2895b011c38344ab808e288a254c3630841129e01e8780894b11343c8449d8efe00f43e1449186d204f404e4415882a110a17fc2ab07720bfa247c345084111ee1b38219083e0aac033864888f3105c18d447786c60d14221447586da10da239c2ab1b4102262228089088511be1c88c6a88db0d0c232446b86861672234c3670a95119e2cd8d0f08cb106418d4457868610641ee4453867a166a14bc06d03fe0a5c2a4444b87a604ec21041198b0a0462094c01f02510d1e2b28346884b115c21243db88ae0f6a0a0c4570281112622b8452813b11dc04e444788ea0272222c4730139110e237809c884311e404e41398272027209ec13d013904d609a809c826f04dc04e441f8886027220cc4190139105e20b809c827704ec04e43b1876202721dec3bd01390ee61dc809c87a70f4c04e441d88da02721b6c36d01390f56235809c86d30da404e436786ce02721e8c46901390f26233809c878f112404e43c5889602721ddc44501390e46223809c86c70d8c04e4345883a02721a1c42101390d06232809c867f0f2404e433d883e0272190c3d501390bbe1dd809c84970f1c04e4219878a02720cac02d0ada1c344c58ba6808f011c12586b6816b0f4404e4047808e065423d8866808f0c840ca88670f16011c04e8391102e02d401e8131009e214c177883f04320f2c2bb42ef86860d0419f80390d8108660ca8867068a0d04259886309ba0732023c19510ce0cf43c58321032a219c0168817002a21bc0278493047e0864032804705de20fa023c04709c2218a190c32110a606544338391102e00f43c5847b846a1f921c8c19510ce0cf611787e485df0d0419f803905de0cf433e4321832a219c435834506820cfc0168321013a0f1c20f859709aa073437c87ab0baa218a190c3910d7623a41904391832a21ac1a1833f08b22fc41fa8391043e084c406825f0256205a1c8c02d067a19320cac02d1262065219ec8e903290c860168194852b1f5c3ea87cd149e1f1a0cac341068a12520bcc80f12121eea087c2f7021e15da065c4e1114502e6687859b09d6176205ac179016a005406580b90f79032e0bc80b5002a00b4065811d0f3a06540edcd6b10a1065600a88a705c2293c1e588a30aee33c425e40dd89c222a205ac0b502f220940d0882709c205e454e8824816b02740bc8825005a032c0ca80dd101a06844148785024a076c1e583b5102a20743ef80b50466178451e87a483b71e14092821310261d2c0d08829043e193432a8a2f0d860a540ed881c852b00b4109821f0c9a24e413b86550d8604942c28431191a2a046db83211b2a35320edc785105216140d08b17154e0cf440a40dd81ba06543e1847b044903763e18261032a052420d870101b905e601680cb013a05e43c2882910261d2c40b800f8d121c5c32b89650e2a1b0c2f0870b127200b467081b3024a1a3c06082230aaa085400781db003a10c44e88d951c5a09e20edc5231bb505e6016809d02f204c42b787170e2a232c32b85e10d862fec5f881db107a062a0edc09d02f204c4016856f0e2a1b0c5f887170bc2195c465870b0d4e2f4c481866b12ca071c0ed8abf19c20e5406080790661076e04e802d02f215bc38b81310bc22fec38a86c317e209ca0bcc02d0196027439b878b0f3a15bc5f287830e2a1b0c38b8627119605e43cd812b1b6e29544858d0b17a617f41fa85fe82f327ec04e4167866e076a04ec09d0721052e2b886d50e150276247805d108e059c3d9829502f20df442d8765005a058411187ed0caa22cc517870d0ada224411a8793128e00e404e881f1102052c1d68097024602da247c4a5052a223c5278178852b059c3d984e1052906ee568857282f321d414a8413152e0a520b3c1671a2e22420b3c4910fa2123c40f820104ba1bfc1258167035a2bfc0dd88951a2e22442b081790529123e24e848f0f25127624e84a591220a543b2883310b600b42b6868f0e2e155432b830d117912860e9850a893b15a400a88950927060c027447b8836215222dc5110b410ebe03d85ba81c3091c07040af855602ba14ac2950fa10b96266898c852b0a5444982e5075e26344dc881e875f0c7c40f42e5852a11ec44982e511221ecc1d7888f005a15b438b88cb0cae1f44386898b185209a44838213100e098456e898d174a05221d7c891075e1354277866d1b750ebe44887b308b60ebc2cb445b8eca20cc42d89a30fa222542cb831719962634403851104261fb46f6845b0412151c1b5884700ba36c43c981231cb10b9623d8891052a224c17287d109de080c2488149131a2f0c0b386fe85cb11ec44983971122)) (q (ReplayFast.packedGroup 6 0xaf4317870b0e2e1c343c888e9119623244c583910b9630cc2458e070b7609a40ae816109f2125c06f812885cb0a046d482e506362c54178cb6100390b961318d0e84cf0c6c1a18a9e823f01243c182e50f3615fc0a2834b05be099c63e878505da09a416f857f00f61cdc3c386d10efa22f42b688e709c6136c38b870d003a232c47a85e317d616441b6811f07f2131a172c0490f061b543688c2284e32b9c00e426f872217020a2c55d16910436086878304de051417f410d821a1e6c17f80150042168c34487171196242c13482f10b360b942cc410d802a15e417f83df021900be38589390af2379c138802e85ff1e1c39b83890f360054344870d11ea0bfc4fe438996920054010837d07be15ac385870d11d224e44c583fb0f2e2f7c3c1801d034e0e2410c84bb1a761e221fdc02107d31b543124389867a1a1c69884d509d60c6c24282b707110bc63ce801502561a2438b88cb053e09bc3c181a784c200720a3c4dd129207ac69e40d580b6134432183fb01aa1624072861f0c46196446182f10446051c0d34325824a28bc2ef86c3018203ac072845d08c601c4006832507d217aa1acc55d09290d461b386ec80ff13fc1a9835906a21a9c47489390266097449985b50b5e05bc2a985810a361254263807f1991097627f835306b210c421a84e4840f081c12e82ae8897112c1f6809c815f0ecc057444b86ce112a37bc419068634aa23ec3bb08f91bd617085690d1a0f2c379c791007a21ca377c04f0ef910ce71487a080ff10cc4f3407780fe01da376c68b013907ee21889390d4e323409985b50aaa154c0fd839a8dd305b457846e78aca0b4435388e90f822ee20fbc1f700391b96103801c8dc70eec20b80890db710f42df46118a22184430546d99376007236ac4ef00391ade21185970c1313cc00e431f863e00722c6c9b9003914be12e801c86f715e439186fd0e62163429785af07ea1822048c09106f5182e274860a8c63165c2fac4eb003917ae2fa84be812b025467445e989aa142e18b801c8923183400e41d58a2e15240ea85bc88fb124423e426384c600721afc25d04c6203a01dc35f0bd600ea25dc78f07621e42216c7a70fc208c43c34133885a339a08fc11f026612ea1aec1d306b910be0e7817083a31adc01d85e90c61040607a849b092a07445ae850b02021bbc21784c68d8b14443628c6a8da30b7c03d8247091201a42a146cf93d21ea2365c6a90fe51b1e2418d6286d3176c2228421078a0da231ec63d0ad91b162de811108911b0621483468b8701ec2e146bf82ba14fa2bdc57b0afa12c200ec01d0f7d18f631e870c8d770d9c1e9809c8d730db422341f18a6214bc0e3808103e10f9e6ba8d711a963544258429587ce176c223401d852a0074016856d183608ac3cf46b18846165a280cc5b0a01007600e8c1d0529007635887c30efe1ae414a802d0ade1c5c2f086570f8a048c52a8a530d1e088c05d80c10a4619ac10a8165003a01e427a46b9805a1ae414a81c714a51ae6732829485a70b4c35bc495093607440b846b392ca04a410a8d8e8d6308c43cf426b84d6147a336c98b1b6512761b38442852b1acc05986b90f861274358879f0d6e0a54604866d1c7d1ade35986b90f861ac43cf80390d6d043e014810f02cd1ae65d887d68d6f19b46b346b38efe1f5c11a87be8713106c1c446b1802a124c3ed43c1816a0f021d3c3b1074d1aae6ea8d348d531aa411587b88d53209435486ab0f311abe32988d509091aae00a804f114d1aa611887b88d4b0eec20c84468d3b01940bd469383a2142a346c95b120a2132343c33d0b3d1a06016856d0e2e195c34081b310151a063ea868110f21a1c06488a086530ca419182ea8d1704e409a806c8d0f20dc3b6830d805a0c32340c681114220dc3b6841302f91a0601686870ade1c5c32b86808d0f166c1fa8a7086d30da403646818366202c13087d48cb716ec2df843d051e077c32d467f82720da404e4103820601b233dc21905ab0d9c21041fb927207ec16a8c8d0cee16042634679858614fa33ac8a9146e19d411c87bc8ceb22a42cc84d5034902e605c85988ce700b445e86718aaa1a3a330c02d107a1de4186c56d0e2e195c10f8555061a22f2324c2310fed19061b389908c7b262c6bf462f85a20af4385870d0e2a1a9c474898b0d0a2ee455e8d55092a29ac4f982eb01f607444fc852702010e4e2b588a6861312dc1b3830882fb00b42b787170cae259438688f502fa2abc34e859513c215ec19483930439189619e85968c430e4417783a68c2b1e3c11887e88c2700b40bb84d9188e12ba308c5bd06da10f2305c51118d60f142f1460988520d3c221460387760eba300c137078e02722ffc1d5192905ce1a1859682a7054c0b945fd831a2a6c6aa40d181a2035429f45f984da33522fbc20311a117ce1558acc8bdf0ee422145e587be2a822f1c4270a8d176e09b813d00d9176617785768baf195c5c645d38afe24022e8c4f109d230922e7c5390b7511a625b84688b970e442df45c7878a16e40fe85488b8b02d417782da85ff1c5c32b830c859b0d9c0c083b905560a5c17f842115920b3214bc13d026e0a5a23dc2ab1b42060423d45b3914600f441489bb0fb516ae163867309611696338803e8b270784213829d078a31ea2c3c4eb1621160e1a284171709) (q (ReplayFast.packedGroup 6 0x1b7c36e81e903c6138c26d80310cae1a6410e85570e3610e41cd41c1816a273203bc077042210dc0ff85bf03820f120bfc2390f4101de03b8ddf02fe070611782990ad2149415d86d90fe905fe25980b506d211f4320407796ae08ec11782e106320b6c0e0818302fe1fac3c082d102c200e45c882c1049205bc0b687e10446296c32a8a2f0d0a02f403b84f4863308e4117823b1c322ddc65387a0838308e41cc408381062d8a0b4c16903810b2618c86c485770aec11782bb04720aec21782c916ed10ce11d8780885f1e840b08ca704461f8c32a88fd1a922d9c3f542c98f42058415d823b149e1e0421982c8853b05543db411f84561ef203ec16102ba0594016856d0e1623a407a87171196085c38d85c90c8e1bc4316811f053a239c6d6807d1b4d047e250842f092d03b6016856d0e2e232c28883e7061e151c1b685250b7a047c134828f053a239c35a807d01da1f72080c5650201070e0e18ad4898f1f7c25387e8828f04ac0a344bb8bea0c6a15cc9970b35081e0f58d8283730dbc15e82b8835b0af40dc400b835a002a00ec20700390d7e1af801c829b053400e44a58b0e007224dc5e3003912262e8801c88c734c400e445b8c160072213c5f7003902e605c801c87f7141c00e43e78b2600721efcadb003906d60da801c87bb215400e42cb8596007200cc019003901d603a801c8193032400e4149829200721d7cbc300390d6e5c4801c86b3109c00e433795ba0072191ca3b00390a1e143801c862f26c400e41a9835200720dbc1b7003907e60fc801c835b06b400e4201840200720dfc1bf003907060e0801c861f13a400e42ff89e20072101c20300390bf6256867285e70ef422242e5858a14fa08dc1df023505560ac8681113d0406168836f080a0af41bf869b0d421a7c35388e90c5223543918bb913e60bac53581550646040215cc37f0dce1a6a14bce49044506ae0d5801c84db1f7c11887a484d7160462b426582a21e6a0fac2b30935016e02d81f484c30d1461841cb91ea0f9a0dec35b097a1a5a0a7c14f0f0105463c08037829e1e641178036821b054400e4037829e1e6401b82610efa1e14086879d03961e5c087810b00520cdc02483af0f1e1e441678783085200b40de890883971e1402882610efa072c3c781af080e18620e5c14f0f3204343ce803704c21df402882f70f120d4c0f5812b035e199c33486910d861c7c55c84f909aa16ec2cb84291c1503660868784806f00dc3c286d901b100de086879d01b209843be814f0f322c1c01b828b1be216fc27c85110396293c4c687890b2e135427681cd06360b4425241cb821a1e743c781cb16e6088a01bc261160e1df414c80d9029e1e643c188d71212135432985990b2e23542458265021a1e7401b85bd0a2226343c782bd04d61e245b3879081b300740a78799045e1e14086879d0f2e09843be81eb00a203643c1890911861994685426b87b20142130c14f04661e620a7c2610f0a09ac583814f028a24a2135c26104561e12130c26b0f060074086879d05160984375426b80a209ac02b878e84d704343ce8051028a04ac2b6866b11ce1c5c13481c704da195c00e826b0f2e13bc22d85bc84d71cdc3c381ef0a3d040e187801c80a30144131859b00a20c7c236405182061e6402883f5067a29c43c740518c621e14028879702061e6401687370f0e11b42cd856f0e2e232c32b801d04c21e0c489852b04a312041354089888a022432d410380821e14086879d003a094414b859709d613cc18d83bb0b7e16ec222808903be040a14bc04104a215dc104878307ea0cf43c78785021a1e740d9865511fa0ae41c3836f057a1e443c488410722172c17e8227047d0946125878f05de1e441b780b50f120af4104878304a2165c26a86af0365082600e8261062e166c275846c833718843c8414186ce060414b405180a21e7417f86d90f0901460a0805108da286c1e48c6a80a3165c27684e706360eec1d784d50282066c22180510f3202d42ec824b0f121e443c781d794d6020e37386c880a3165c27684e706360eec0cd84430d4a0ebc0a0878100a216fc3c4843d04320ee404180651bc1066e27684e706360eec2e741418282165c27684e70a6e0c6c1dd85ba828311b43c0811f8c22007206fc46d0b2d023617683af048e171c1dd848906660f7201bc43d041213bc01b86250f1e10f41b6854b05161e0c046818308d2128c35480510f110236109877d160e242432988d516c61e242598a270f3100de21e820905021e14134808d0f3201443c482f3006d0236277843d04120a0414587830b2e08cc3be8b071212195432988fd11aa023425980290f120174523878f131a332c36283b515d902362a5808b06d614442458789131a0af43c74051811a01443cd80df023e0b943c2801d09de05142b587150d861c2c47485bf0b7a10a427c851106b20b443c8844d06361ac449d878e811b01443cd80df05ca1e140a281d680a3037c0a2856b0e1a23d4028828b0119014606f81450ad61c3447a801d00a20236549878280a3037c0a2811f05c215ac38588e90ad237c42df84f90a2e144424b835902d60b441148791015a25b4226842706360d943068051040a08ac0cd81410119037e06f83898f360d2e39b87870619037e08f85a3028a1cdc3c382e50f0a1b54312878f0ad6) (ReplayFast.packedGroup 6 0x15a429281a1002a04743de8a4f03b5010e12582dc8083004c00485690a4a12d411c81a1008e047201bc0130a4a15a4004879d002a01040d040238a1a38842bd401f80562a1200dc2ff15f5004e00485690a4a08ec0d08015046a1fda004c043002605842db802301060022009c009046a008c3f1803700120f3c16e802300ba08d400987eb01862552009c037001208d411e87a100120f3c16e80131aaa1b5c4c586df0cae08d429280770342058412489090916006c15082b107f607fc3fa401380260e541648009079e0b7411a801f0086024426a84db0fea38e42cb409182c20b4424389e9039a1b242ab84f90d4e1b042dd4043801208d411e87a0803f002411e8235003e05843d0401f801208f411a87a10a4a168c0098009079e0b74016823d046a01243f082d10062010c1bb8217003e05bc4f4821d0c9a19543538685068e0ca42154043803e0b442e680430de2121c36488e9012100c61608b9100621e82021c01f05a2173402186f115461ab434180918d261252024c16d0f41010e29f850916fa0ca201bc7e9046a002629280770342004c021803700121ebc3c78131004603cc5d48043006e00240b087ae806f149403b81a1006e010c0308009007a1df4011801313d603ca004c0770086002402485bf01170a2c2634049808615a429280770342124c3c7803700260184202813f101900262b4852500ee06842498049006e010c03080130f1e10142148451001207f440683a50e4e1b0c22c834f0122128a024c0430f1e1e1c024852500ee0684009803700c2008c07981010de50026045851101221134228831b00120d942384091806e15a429280770342124c021878f00260184011809101e5022e2928077034200dc0218061002615a4249878f004603cc25a808b0123135452f4049808601dc011801305ba0f6c08584c68087010c119810f0ad20124406852500ee068401b837d0046004c37780b10e6e1e243c3879b16de15fc109802d0c9a230c32c88e90cca1c8c2fc8beb1a46268446084af097a10241fc84bf0986131452c85590122093a058c0370026149403b81a1046615a43778049101a043c01180c7016213e4009852500ee06842b48049101a08cc3778c0b1776240a063c13104260ed44168e5902a502c62b4880d0162031c0a9c13104261d4c41586cf02c2242426d85f11186198c3918c5b07460a7a063c131150d02c6427888902f20b442eb404980860a2c0248b09018e16fa021c7810a4a01dc0d08013004615a424986ef0262347c3f140378046149403b81a1008608cc01b803d016203cc6b587ae8163010c05880230466043c02e83b5075a3a141a6822708460dd2058c0b10025010e00980431c3202c6164898d00771b542cb4023949e344403b802306d60d8401d843d098d00ee58485bd0b7e0c6c28b844f00d9008e01180b1061e0bfc01d828f0c66002201dcd110ad2203403b803b0162135452785250342018418a88c0816312cc2a58427149e00ec01180130a4a01dc68881e10342018411f843d01621e3c0a982a1073a06d20a9c405027d02c661d808d91de198a01dc0230966004c2928077034215a450d857703aa0f5c03682df063a0fec36a8317101a165c377823f087a00dc58a8131063626ac181802b0435008e259805f00460d6436a854a8047293c4e683d700ee008c29281a1077e1bd402f84b3002615a40308359057e152c18e84d5060609ec15b804f007501863cd803d10f900ee3cd878f080a0dbc351837e804727342598085057e15242a584d5077e0f5c02f80130a4a01dc0d08569007611242dc83f10046235c150825904b5010e03b84c68077293c2928077034215a401184c711ae2aa4150402989aa235c406402380be018401180430ddd004e0e0852500ee068401d808d005202c40c1823f044e0a4c2b4828b101a10f41b6801302a6235c26a845b093616e437184770635054e484865311aa193447488d709aa058402e802d01e62d8c24d84f90b7229645d9401380ee00ec0c1808d047e00a405885690516203429281a10aea092c17786f302a6004c36f415381e600b446b8a5909aa13e404540298076060c01482dd0b8a059a079c789007a210a058c077011a00ec2df85bd0a2e0f142e58183047e02c40a98228818f03cc035408d807608d41908083018e2c242e585bd0b7e145c1e2868b00da0db40468420818f00ec03b823506420b74041856900ba031c0cd816118d611bc22d836d07920a3c40688050359031e06383bb0b76145c3458445013a105c1b6828f101a06b6484864d0fd21b9c3f5419b83360d8c18d419b81060c8411a803b03361a2c21f81df051a151c35a8e0e8337108404e8391011b05843f58583035a1fa2041c2350fc500ee2928077034215a4027803b0f5208f43c4403b8106149403b81a10ad2013c01d808d047a0c843d7857703362c242de85bf0372145c1dd868b091e2bea0cdc19b0372075c2dd809d0a2e1a2a0ebc3bb0b722bec1a28027084210fc2a341b98a7a0d8c2dd83bb15f5066e23f86e0811b1e3c3be824b0ba9020e2928077034215a402782dd064202343be403b8a4a01dc0d08569009e017401d819b047a18843d8403b8a4a01dc0d080830ad2013c0b282bd05a206e437381d7065a19f44f9803b05d507fe1688161005a35542fe82890492))))) (q (q (q (ReplayFast.packedGroup 6 0x28c0b8407d856200b41d9807d122a35e40fa848519ea055c27c816b09aa1e9c25b8545033a0d3c17d872480fb0ecc0c0847305560ab4214809708c202fc1a78ade804700bc01681310ade1c5c38685e117f6008a017c02d0ade1c5c46586570bc200bc3a782b10c7a088c0b0812314a60a940608523038e01e428e402f8d1e00b42b787170cae088c016856f0e1a23d42aa858f13c2085462f87170cae25942f0870b127205945d182e7095a0f841f1807d002600bc2f284d309b238dc042407d8e1a23d42aa858f02c2135430b868118be1c5c46585a300fa01ec36880ed07ce151c1b18afa83730e4400941ad9716291c34640e78772107c04e40df99c21e62053c025109d00660d585db00310226030882680bf00240af80130112050c02f846f077a0e446958363013a110c34583390a2e151c21f826e80bf037c004815f00261fcc35481830112039c6958363110e050c01288a5104a1dc441c805f109a08140ff816b014e13e46f880290a81029e16881cd09aa152c2488359087a029c114405f80ca022400480e71a560d8c0a1815f00260f4c02f85170d160d4425483c5066a16b202fc00902be004c3f986a902c202240738d2b06c6221c01288a51be2203446b8b5f09aa0dbc2a3887b03f20d1402f40e78012039a0a1c009104a057c00981ad028506d63fe8300835b00240c18244811300240af8013104a0eec04481ad0f3200f443d8417043212720d6c00902be004c1dd83d30cfe1b6c3f940898012057c00983bb033221ec20b81ad067e02220d6c00902be004c426819910f6105c1dd88250f32050c01c816114b61fcc08986b90db5066e20f82f2833300244268009194e1b2a0c4c41f0bdd04e645a800681bf002467640a18332091201dc55b06ae358c40a4025804a106401d402587860092042c55b0cd5017e1b184150951009602f80a10c4a166401881a7004a004c004815f010a0d5c3fc8c2d0f49028602f8267004a004c00484e70c4a02840af881b0eba20bc13980208143009400984e70c4a0d5c40a8025002600240af82bd09ce156c2cb83f512ed022e106846880bf0c7c1334025804a022c27685670142017c14a84750b7d028604584ed004a1192045c02501bd017e045817300bd022e276805f80be009418d83bb0832022202fc02500be0eec171805f0682165a02fc05f083a16ec29c859680bf16fc012819b01420624223813900be0fa440d405f86fa022c012818900be14942cb88ed129902860cd8025014200f4028813908da111a050c02500121b542d080a10109066e012846d0cb6111a0c4c41906862eba012c511004a16ea042cc2f10f5009627386250a2211bc00483c50312286c2a385ff03fa01b404280250682019c0328205136e0c020c4c4e70792165a0bcc36f07ca2a620b3cb01104d057e00a882482a723d430b829c82831ee4099c009053904be1768012825b180c009411f865e1faa08ec59b083208942cc410f84c60c7c233410b845a1fa207cc7bb01bb08ac3fa40cb89c21e9205cc22b0fd102960978535018101de11986a8802702e43fb801311661c345d680dd0d51004e00980cb0f39004e11180dd114e05940ae8bad0e2e178441e877912ca172430380b900260a743de802d00ee20a4091812d14a619ac05d8523038e13d405240dd817218ea065c0b90c921ef205cc7f701f202e406588a901ba098c41440dd914e002445181eb02c238fc11a879c819703e44538009019502e64538009114602e406e41019166072a05cc0b9114e04044148235023904062c5867481f300b42b6870d13161c5c32b866111520584078c0c30bd2121a063c21902820b52061c909000d02c629782548137176c00e4091919a057c5f58bed0a01023e2c486790915020e20781770af501fe49c88e90aba13fc6ec807f026605bc29989dd03da061c26b84df0a0603c426840138012229c0098c1d0f79004e0098077024620a201bc09b0175004e0098009114e00b441e8779006e20a42b787ff0e2e195c2f0818a806f00dc3de807784561fda01bc009183a229a009c009114e1494009887f0b662c8445440138012229c016856b0e2e195c01b8013105100de01b8009114e00b4428856b0e2e232c335829f0012229c016856b0e2e17843bc8525008f071c51e80c10a4600d428e40378012229c016883d0ef20b840238037072a11ec2b8870b0e2e23a432b8965044605840ae81650b9219dc31682d2808f0024453802d096e15c460d87bc806f08641b3802d006e1c5c2f086570fee088c060815702c200ac3de8203060e1a740ce403780120e4a018c20308d1004e11187f702c2047a004c0090ad2149401b81a1002a18ec00485690a4a00dc0d080150062004c3ce8131008e347c4284047802600dc00485690a4a0684527811c808703e407b80b713ae062436640239166259445988f505ce008a01bc037002608bc70c803100121e043fb87eb011e1fd41788041863e38e201bc031045e2ddc36c8c8f0fe900c60e08047045e01043d08047045e00c47138b768063011c11780410f42011c11787e30026011c117804100861b640e487f5005a00dc01c81610106088c3a187e10fd6160c326865511b2092416884c10d4e28bc271816f02da00c427b807681070584125880480ef0e8460984f4808f010401b80130012) (ReplayFast.packedGroup 6 0x21ec2e98179101a221c29783b901ce289430085db0552090471781fc8333002420b819910f5079e1e881e70bb50966124831a849f132c127425580f6157426a8ad68497036401e824a849f0ce423c424b960a209a124c3ed002508fe0ed81d700d908a625b836712b1079e0d881e683db06f40fc41d586721a520dacb05034325a444441878fc601643f4416d931215ba088c823004a209a070c07b01c103c61d881b9075501be12f806e8197306c34440b7831607d205ac1a100de209c31a80ca804f009c651406f816a026431a806f102a1f7c11a87850f4a0584490862504963a14112406f8c6a1e9405a809905ee058403788b3131603c2037c63702c2068405a809910261d2c05b84f909fe004c0fa81110fbe08d40c581d50f0a1fe4061806d0426195403789e90bbe135426f85290c4a165c0c68c41024a0fd40b688dc816f1bec31b86d702c200b40d080b50132125416787df046a1e1405b8533150a2d641a7802b102a0f2c0da40b78dae1f7c11a8785034200b424b822909be135c26a816f0a5a07b40c386bd0c1e02d404c88130e9618942cb850b024a0fd43fc80b708be03ec06a4229816a02643ef81a10df61cbc0b0802d0e962e843698657018623340d382210aaa19740c5859b066e280a10ec4f9032f09a40fa40b5816a065c3c240b58c6a1e940b081a1005a204c3a580b3194e205410e84d509ba137c41385e9137e1fe410982210c9a195447488fd045202d41e0823f02c6093c124859717ee2072127c8e9054604c42894249837207e4009822709f22d141d442298c6a1e940b0821d0342137441385e90ff2084c11086550d8623f44df8ca710261d2c1fb8b650ac608a41ec8b970a4e0dca114c81505b20f6440e421d8c6a1e940b084870c6a1e940b089be8237004c08d81f884231c3447a8c5f09f629540ae82fc83fb07f416b420f861e126a0a5c4f9029601ea082c3670cf612dc221810501a607f4546844083ff168c29040138b76004a0fcc5bf002507d62de801283cf170400941e1878a004a0edc2850025075e141801283ab0a4400941cd8526004a0e5c4510025072613a8012838309fc00941bd8502004a0d8c51700250676288801280f701ec00941938b72004a0c5c28b002505ce01686c682e303d4272416b8ac209720acc5650c5d0536189814c801f008c007414b8aca052a0a7c47b0599050e15885aa827f0f4c1a841318ac21ba2008c0110b49048e2c6809881db0f4c33f40e9801206c2038c009041d0036038800c81af2ddc04c402186ae0082050c00902b10266010881a8123156c4988d3a811b2e14252817280f30b0c0de404f87ea174a011c0a1004500be42680091095008e04c80ed005e008c109843b00f20054009804f007a0084091813f07ea0e2c1258219178e2a02017c023152601e400a8013009e1c74394802f1196195c522809100871dc4004876c804701e421d803d00420a6402180e910721dc401180b30286227a021c04300f200243b880d68087010c03c80150026013c0468a44808701e400a8013009e060c44f829700f20054009804f0012230c33287231876316c6b981e318be38840218c5c81af01e400a8013009e23bc3318c3b1206316c0f184ab008723bc33189031876183c0988079002a004c021804e804701e400a8013009e008c496409980f20054009804f007a008445287751076002445081eb02c2088c32a86530bba23546ad8cdb032631045e7884f00660bdc243816f02da122c26f82c71b3616ac337821706f212e404c80d70bf503b615b8079002a004c0278161138103a6125838e81a70eec00940ad815a0f1c1d54079824600b403c866a814300f401080b3017d01e60918569016600b414c8a530d1e15bc13481c704261c2c38b88e90cae178411180c10a4602ec5d1816100f2147c04b84ab0a3a0acc3f08d2f014102fe0a880e9017e048c20d80d30daa1a0426a802d175a1c5c38688cb0cae17844c58965090e277c3358bfb03ce184c5f683df000d034e0a480d30c4903a605f8ccb017e106c07483dd101903a60a8821309aa005400989e9009d02fe05f86b7063502fe05f80e901da2032083c79900121e5a076c1510bea189400a8013009e04ac2608bbd036607ac0f481e30caa230c332848101da040641c8009106d03b65178bfb064a102c06a40e98bea02fc312814f01a700b42b787ff0d1e1c5c10986570bc21fec3a3818a817f069c051831b0bea142a051c42308c501ce074807301c9027e1e983670276112a049c0570041008e08086628043008c0108c1d0f5d021638b8729020d0086010861480fb027c268402390f60084469878e80430084009882f0eba02cc011887b0012124c43c86ef03d6058468381230446193432988c30bba23543328c41150a356c66d8bcf053600cc0e7884304d20f042e58ba102da21cc24584df09ea13dc6cd85ab042e034c0494023804621f403e83fb185d01f643e8681185e15cc38b882f0eba14ac0d387088043008400a882f0eba09ca023c55b0ada146438b402f805a15fc1098bd6804700b401e80230e9e0ac4417863d106e00bc73181310cd615bc0f081c70e161c5c38687150d4e23a42f0898b0d86021403e8047105502161348837056a0acc0168831157e0e6c00984290b860c2c1588005005a35e40fa8cf50942)) (q (ReplayFast.packedGroup 6 0x10841a284171a550176426820500ba150c04f84f91a06221a03ac1a50f71014607280cd04ad00c600988a5006221ea022c5db055d00c63dc800302c2138444f8ca70446213432a836711fa372c44381b90772110c0eb809c8027000c0098017845e1fd2009c003073200240b082230ca623546778d2c800701d400b800301b602fa001c075004601441c48013005a24dc00b80510026060c03c8155008a000c078842d000b1d0c18640038406060c16d8003009200c40708333061e05ec0968b84800715b4385871511d21a1407a830d0566000c00282b103a220aa03cc6711441011619f804480a301d40098051004631a43cc405180ee004a01ec1830d95005e009801700ea026401e80510462004c00b802502aa01d404c807900fa06e40fc8269005a15b438b87430fc214aa03ec01300ea026400b8079004a0554574856d0e2e1d0c3f587e10a5625a4592826907ea1f740d381f90b3a034c2524079807a014403bc23d127900c603d82470a91005e03a8099007a004c01881e700ee051400b4077813200f43cc823300f100c6009807504621fd40188231047a1fcc11883bd0372026403b8155040601f420981bb0fc501f61b3810508d101de04c84dd18ed00c604c803d0062079c379807900ee157c00bc03d0e6e1e1c0be856f07fa103c38b870d0cae232447a8965002e317c35f822280ef060c03b4079894e0262018c099046201e43fa841315d22b64574856d02aa1d0c03e84d5006201243f581590fc501f62b687170cae2594386898b13be121c45d8083117901e611e87f280eb01cc413802d033615c438b865705ea069c08e4073833601c63a58813061901b626e867280cb060c136404980f60b2a009c013009201943dd87b9164a08243d14065802601243dc80638e761e9c1864049802601243d2405f8bea2bea024c0231b3d004e0fe80130092008c0f3404983ba00ae2b48244802700ac0fe8229002600b40248681004a05843fa80f11112017c012819d0362052c345884f02ce19ea02fc0b7027101262b687170c7e0644024833d032901262b687170c7e195c0f5883b0a56352c6ad866b039e1452015c02b03fa004c11481eb02c2017c11a80491149017e0f581610fea012631284d51b9a199437e8c29043a14c2015c05f03a9004e0fe8099007a004c0f3802b020e01240fe8099007a004c0158797020e079c20981bb01e60d9c0dc83b9013a044c0a2818511cd012620989690de500ae01e81e700a2022420981bb03d6137410388bb0b2a191409381170a9a1ca4391893f119618fc4ae8c29032212140e98078802702640098c1d005601241de81b9140901260dc80ed077a01c40fc81df0d1601b404e80a905f215dc3f9402b877a06e45028e26802702641148c1d00260c841e9824a802707f40b082230caa23f402f86530bba23541278a43009206fc11a88a5113e07ac542802b002601940318304802701cc00981f901da07240e6806c80e7034c03a84570b2d012602f87f102c2088c32a88fd049e290c3f187f302c2088c32988d500920fd45d387f48093058411186530bba07ac0c688d5179e1d0c1b7865511fa177c0b18b69070a0ac43fa83c1174201240b785e9000e1ad41db80d10b12023c039807d0bf5093e44382350fd5092e443849f109908a660e822884930b3c2d6422980be13840ea420d8316396a0fec1610622066a0f3c0510f35077601181d88113066c1be803d01120766270810683ab25c444f41bf846a21320cdc0b5104904160278442808b00c4022804f020a0c22078c0ab01e105e6106824702f104d60c5833681b70cf419f84530c4a069c2fa86090636034c1f98445026a036a005c00b06a904ee20c813b033506d6223804f0a8d05e603d854906da05e20c2c26903f1014e02981be82f308fc09740a9877a07840544167882e098209fc1bd03e90426016890f0185037602380dd104d011e09f87751076008c3cd87f50212011c00a40278762009a09fc021002a156c2b683490147069c051850b1a2a12ea073c4ff072d018601280dc809f0754030804f09aa0fd458280e700c2105c01083ed004a209c09f813b0d7504fe030804f09aa0fd45828417009e13541fa802502f1039e20b804f00c213541fa802501ce2c140bc40e7882e018402784d507ea00940738b0510f9039e030804f09aa0fd4012824b01ce2c143cd40e786ce018402784d507ea04fc11480e70dca1522073cb05004a1eec3ba836705c2156c0c08571036a1c2c38b870d1ce2039c47485e1119231840ad811301820e040c28af8827f013c03084d507ea2c141f7855b004a04fc0ef81d91cea195c0d9825b101d04fe027806109aa0fd401283670bb6039c0da4061809e00940ee81e7036207f41f68417027e059c12a806082cf07f41f6804f004a059c0f68b010fe907f60f3853b0a6e19040ee41e7849207520ebc5db03ae079a0eec30f0672096412781dd0ea620ac01283f509aa013c0bc8339099201ec18d855d1ce20f842b8816504210776127804f005a15c4386866d057a0264244819987da07b43f44179909e21f415e8d7b0e1a15c42a78994813f06e41d340718372004a027c33900120774004804f02be01c40cc404f87da009400488a509aa1fcc0fc818b009e2032038c025001222941b384d507ea01c41f78417013e) (ReplayFast.packedGroup 6 0x18600180dd0047098c229401b803601b4002c061000a1cec3d3830d0281001601181330006018c0af800500c1008e118806100c604cc001815f00060364011807080c704cc3658061045600163f0800480c30a740128003008e044403087ba80af015c022809880af000c033802100d6018c00180570ef9018e03187a480d7000c010806700d6015c132406b846e0192033c0030042066c033806980ba1ee2033c0030042006e00d819a80c708b43d0405f823e1e8202ec03d02fd015e2ad856b0e2e1c3438a85e111921b0c4b582c5024a101c17440558eea20ec007879a8053204c3a5800f01b1006644f80e910f5000e01480550032000c02b84e100520154001840d024a006402b8161044619542ef80e5019a27ec02e81bd00c6000c02a8161071a088a02ec00300ba015202bc9fb024a103402f84dd0b2a1ca431380e5019a015a031c0b11019015e2e9805680bf27ec09986a900bb27ec0094057901a0704058403d845e1aa2014c03d0052000c02e8054805300f402a802903b100f602a803d00320d2c11b8062807b006401e877d04721e6202ac01900aa015c02f806702120704297862a80cf015402b806680bf015402f8057821a006202ac00300aa21f402f805700cf03e400c405f8032005e00b88a480af0584034405580aa307400c804500ae000a02ac0550032098c02f80670b3218242fa812303323092033c3970006101c0b0802d0032098c03387990fe604940de813f14d213e436b860f092e2ed405d40678012166430485f500ce166a02fc39704c601ac115805e80cf019c212405f84c6017c2928599063e166c03384a480d71ee400485990bea00ac2cd806787da046a02fc1330fe501560148055003208b4001816100d21fa202ac019046e000c02b87ae8053006411680290fe501265cb84b0808b02e43d7403d846e08ec3dc40298476006600c8183000600a4022805502aa1b54024812b007a024c2ae8a3501921c2c38b8597000e23a446583f511ce19ac07a8481038e1474040816c80ab0114014801900aa000a008c0a50022121202ac05500be02fc049405f825600b45d6866b11ce1c5c0f788cb0cae017c0d3800704621d0c3f0825080bf00b409588e7164a09a4081800680ab008c03b8150808b066c01485a9146a1c5c32b87df05ea069c106813500d500c61628bda805300c4011801912ce00c400c8003005200f41a5803d008a138c26d812b010a232c152890b038e060c016856d0e1a23d46b9805504621f8202ac4bf061a192c02a81f2808b15cc38688f502e900f6050803c8053000c014840d005a2b62014c003003200c42068077028e1e6200cc0290f4a008c01487a50006011400c805f053a1b540498ccb0b2e108c0958afb033a00b40cb88e680bf00a43d280450032000c095873b0f4e00b42b688e70cd61e8438b81ef1196195c12887a3034e01ca022c029008900ae304805e8053019c01480b30055019e0148023033500a600c8067013201d405f802900f2032408440798676000a014c0190132000c03c80291996165c21181d50012021a014c0c9005101e60b0892480cf0df403a80190006024c01681610256305c32686550ca6230c47485df11fa2354332861b148e2e2c0d78107035a004c017812b06fa08d444f888707f61b54055880d0b2e033c033848b056e01e41b0842507da0eaa03cc07903ea07e427c81b10396092424a407984d2073414d849b03d213e40b8406780f6019c0c085f310c234aa03ac0190336000c0b0806901321f7c03c84d500ea066c2cf8a03026a042203cc161005a22dc0cd4075834e0422034c4070c9d006603480190046209a034c019004601a2039c18b020501a600c80b3000602d40cd85730e1a1c5447a86c3152635143fc84290486062c0fc401980321eec39d87a7061a0064022c77d16321ee200cc045005a058473b87f500321e6a022c0310006011402ec02d0ada1c5c386865711ea241c20689e0808b13840218101000610340b0820b09b6138c022871d0e52232c32b8d231216342c4838d4b03c615542ab84af096203dc07e83ea808b058410584e309b635cc11186551186177c3328d231216342c0f184d101ee275a018c073104d004e00987f2803308d4452401380121fc2001c013021e000a009c003002608ac3fa8013000608ac018801300ba055402280030032000c22a817880bb011401880130006017400cc569046e0062022c045000608fc09e801303b601a40de81c1006201d41b681b5088e0674027808b054e053418d8417030d01d600181c10062004c0aa805d800e00b432f40458062000c0de81b915d207042b887170cae1ad410f40198a5e006412940318006004c0c1801b84721b2a009c003006207b400d8003006200b40de801303c207dc2b887170cae06cc17a835f008900c63fa801b80ba02cc0098569000600c400d81ed0481006e0018075053a06e43d8855f00f2006c00e8b29000d006e06981e10bb60f540d8849b041e006a03cc0d303c208fc0c9836d04e2083c57d4075800601d40f687a080eb149439d87a703721ec44d787170e1a195c0a985550afa33141084045850e011202ec00300621e84116877c80633074009c0130f7200c400187f3037a0584111864d11d201d426a8e470dca04bc02e821906ce151c0d8819d0bb6))) (q (q (ReplayFast.packedGroup 6 0x24e420387150d861c344648a6d08020e1c15b84031716291c1fb886518a22d544c588e90e8635341cf85b106ba1e0402f87e2802f3074004c00306fa00840cd8017001234b4002837d00ce005c0b080030042066c203801d024a29a40e1860f0d7a1cbc5ad8ce118ea008c00f822f0035008e0168bab17a20cc200fc00306fa0084002801d00ce3294161812502c2101c53486bd1b6e0ac43078b5b1746338463a8d4d06e61cbc37d802d101a17a429881e504f22f8200ec01d002e0df40018021045e066a00ec00306fa00840cd8433002d006e28787f4802f005c0028125080e02cc41c837d00ce000c0e1801b072e15840b08ca7194a29a416186d70c1e1af406f8b5b06e636dc22e80fb0aa214140b8401b800a005c4a1884d06fa019c09284070006070c44380b30ee2058453486d70c1e1af406f837308ba025c214816b0655005e1be8799003a000a002c005002e006c06b887a803b00842d3819a802f000c00280210036066c00f8017001208e411787a109c21fc200bc01f0826000c00280210036066c00b852f0d961fcc13e816109c2227c111809b003a19540d581130bbe014200fc003000a008400d819b002e007c11787f500de0c7c20c808c803f14bc45287f3050e09f41aa85db055e0cdc0db86f70b39005e00180050042006c0cd880d003e005c20984e10186174c32686550ca6135426d84e3194e23f446a8dcb002608bc00d802f00060014010819b008604040b0889f110e1b940a783670a8e058c15184f906e2012200bc01b101a007c0b080c30c9a195432985df11fa2354243801b00060014010819b005a084c2c28bd711d21964653818309aa005c13180250b3a11ac1fa841902c62b540118031113e137c26b802a806308bc18f8b848057000c2c280050042006c0cd8771109a221c3f983b9015a07dc1578269044e0934156813101a1008e00180050042006c0cd8113026e176c09e80eb03ee014c02581a902d1005e00d8003000a008400b819a803f000c00280210036066c02e86ca8037000c065801f000a011428780030ab6006c2b5870d0046058453440238006156c00d856b0e2e195c00f83f500463a1c59282f509aa0d7c2ce88a100561fd2011c03903ce000c2ad801b0ad61c344648bef0e2e17845d186570045006e00d805900620a7401283670f76109c027835b03120682018c059003e00e40f380030d1200ec38587170e1a098c32b85e11192262c5d18b5517de29b431c8b6900b608ac627864f02ee00c41aa80610961016e00186890e2e195c00f82630b361e8420c83430c9e0bd41008b8502ae0eba02cc01f0076098c67f403b81f2007a00dc0030ab6016401d801b057a25da01dc059003e000c344803b0e2e1c3432b88c9070e0af43d4884f14d20bd410084190686055c11583af170901661fa803b00b2006a01dc03903ce000c34487170e1a195c2f088c917de00ec5ea8557174605ca01dc01f0b1a213a01ccb210072000c2ad856d0e1a262c01d801f02c20424297822d15c61fd424384d5027611ac0d18b84807700e420883ff0006156c2b6870d13161c5c32b801f02c208841168743042a085c3fa87e102c6121c29f802509ae1fc201cc01f045a009e11b87a0803f007c60e8003000a0084136401f80060014010874b1026026406c83cd0222209c2928689164a1c2c38b870d0ff224e432b85e11192262c0d380230f4a00c401d8db9090a05940ae82c30fbe0a1c013817b00b60ffc00f803880b71d2c4098b5515aa18e429f881d098207fc1934039800a026416180030d121c4c34887170cae1c2c49c80210e96204c2ad89650a7e13f40f8826a804f001404c80030042204c3a583cd004e0442018c4df09ae120c2ab8215042e0e041c183ff05c9009e00186890e1a1c5c32b802313161c2c49c88e91bb200c43478555042a085c5b581cf0251008e4648c611d0e05846de84df09ae120c327821507fe14fa00fc55b022a148c61b826b0a7d0016001800500ca0052002c005045a018a002c06500c6008c002822f113d0016032803900c6008c013880d000a041c0b082230ca623542ee86550bbe19344748043005a086414c86e506ce01ac1fa8417009e26442a3818109f2125424b848b059e05bc15b830100b6007a035c36702c200b410c8183018e19ec5d0848b09aa0adc2a3838b09f2031407f8494804f14bc13e822f004d018e0328023002500e6002816100ca0a640118043020e00bc01c82230ca61774542818f038a018a02dcc8100b6048424c406382c2088c32a8a2f182635b405e80ef00b5009e013889e804700142708065004608bc031406985720c8a032cc1d000900ae13e8027850e026a00dc0a7109500160018005003600ac01387a48057006c034801b000a000c0158a0d0f7501860cf84fd0c0900ae131833d1a2a00ac2ce401b800a000c00d823d046e057c5068003046e019200dc00300c2006c00ac0150335006e00d800500d6000c26e855b04321a2449a80e706f501ae00d80610006011c4138bad0e2e195c17a833d0432052404a822480c308e4030402380462292032c04700c90186365800500da018200dc0050006006c013c047141a005200dc01b004e066c01e806380461fd2013c01b00c2209c001855b0ad61c5c32b82f5067a205400180050292009c40e8091072d) (ReplayFast.packedGroup 4 0x4409800f00061a24386898b04560132007c00d0fc20002006c003008e39e4002400180120004006810b01310036000800d0e96003c051810904d9003e186801a801b00341168000801b1f7c60e802700030024002800300021d74007878e80030014001800100520034001855b0ade1c5c32b826300160bd2006c003000a39e402a4001800a000c0148781003e098c00280030d121c2c38b87130cae1784348874305ea0fec0008a3f0fe201fc00e40018006001434487170cae0bd41fd81250bc2030405d81b30e861c4c34887150d861c344c5862700120a74456800d00020042006c005024a000c4568db706a634cc53b8035086a0fd46a68e03029100060028003115a36dc2ad84d509ae158c2cf84cd099e179c1fa861d0bda21940b68c75007e003400080e2803f00144fd87f4803b0014001855b0ada1c5436181251b6e1c5c2f08bfb193a1c344c5870b00121fc43f188ad015e1fac21881fb006e118427e853f0a4e050c0ad848c8037000c0238826802f1aac725872902ca071432b86b2801300141be850f0012005c02b4009800a0024001855b0ad61c5c38687150bc22324361801b080e2dfc4b58ce10c9e0b1463a89f48037000c1be8021002e006c00e826d01b10076116822b0ef9006e0048017000a000c2ad856b0e16)) (q (ReplayFast.packedGroup 2 0x4001822d002900160b080050ca2000a003c00d001e000c002812502c200b406180070c9a195432982130436196449c86c311aa00cc08c8277115a2f3c06a400f8002000c01e8014801b00243f48001072e004c00787f509c20032007c00100060054131804100d1003600280031b86005c3284001801a) (q (ReplayFast.packedGroup 1 0x143f04007801a001c0008003045e0052003c00d000200443cc800d0006000400a800f114a098c00480190ee2002c003400f801a0016002800e8023) (ReplayFast.packedGroup 0 0x600240008015000e20bc08680071076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h10 h14 h22 h26 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h92 h113 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4055,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1219,(R u14 Z2339 14),Z3390⟩,⟨⟨(R u7 Z344 7),Z4140,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1586,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3654⟩,⟨(R u71 Z736 71),Z1866,Z2813,Z3830⟩,⟨Z966,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u57 Z3116 57),(R Z3943 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4074,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),Z2369,Z3452⟩,⟨⟨(R Z514 u27 27),Z4163,(R Z514 u27 27),(R Z514 u27 27)⟩,(R (R Z1630 u30 30) u64 64),(R u113 Z2633 113),Z3712⟩,⟨(R u14 Z769 14),(R u37 Z1907 37),Z2856,Z3875⟩,⟨Z1038,(R Z2194 u44 44),(R (R Z3210 u122 122) u128 128),(R Z3982 u27 27)⟩⟩,⟨⟨⟨Z185,Z4104,Z185,Z185⟩,(R u92 (R Z1444 u90 90) 92),Z2408,Z3519⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u50 Z1728 50),Z2700,Z3761⟩,⟨(R Z807 u78 78),(R u37 (R u7 Z1971 7) 37),(R Z2906 u128 128),(R Z3902 u22 22)⟩,⟨Z1128,Z2258,(R (R Z3262 u123 123) u128 128),(R Z4001 u22 22)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4123,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1535,(R (R Z2460 u44 44) u64 64),Z3614⟩,⟨(R (R u14 (R Z673 u10 10) 14) u30 30),Z1818,Z2767,Z3801⟩,⟨(R u50 (R u26 Z879 26) 50),Z2049,(R u57 Z3010 57),Z3923⟩,⟨Z1182,Z2276,Z3339,(R Z4036 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1224,Z2343,Z3425⟩,⟨⟨(R u71 Z369 71),Z4145,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1591,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3661⟩,⟨(R u71 Z745 71),Z1870,Z2829,Z3854⟩,⟨Z982,(R (R Z2164 u105 105) u122 122),(R u57 Z3124 57),Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4078,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1393 u89 89) u123 123),Z2382,Z3483⟩,⟨⟨Z526,Z4167,Z526,Z526⟩,(R u92 Z1638 92),Z2679,Z3718⟩,⟨(R u14 Z773 14),(R u37 Z1911 37),Z2863,Z3879⟩,⟨Z1050,(R Z2218 u105 105),Z3229,Z3987⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4109,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1461,Z2415,Z3550⟩,⟨(R u92 Z589 92),Z1749,(R u101 Z2729 101),Z3775⟩,⟨(R u1 Z819 1),(R u101 (R u71 Z1997 71) 101),(R Z2910 u128 128),Z3908⟩,⟨(R u7 Z1139 7),Z2262,Z3319,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4127,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1553,Z2465,Z3618⟩,⟨(R (R u14 (R Z677 u10 10) 14) u30 30),Z1831,Z2783,Z3811⟩,⟨(R (R (R Z914 u66 66) u90 90) u114 114),Z2055,Z3052,Z3929⟩,⟨Z1199,(R u37 Z2291 37),Z3357,(R Z4041 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4064,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1228,(R u14 Z2347 14),Z3434⟩,⟨⟨(R u1 Z405 1),Z4150,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1597,Z2594,Z3668⟩,⟨(R u71 Z751 71),(R u101 Z1891 101),Z2834,Z3861⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2168 u105 105) u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3952⟩⟩,⟨⟨⟨Z157,Z4087,Z157,Z157⟩,(R u92 Z1428 92),Z2388,Z3505⟩,⟨(R Z541 u73 73),(R u37 (R u1 Z1666 1) 37),Z2683,Z3724⟩,⟨Z777,(R u101 Z1933 101),(R (R Z2881 u52 52) u64 64),Z3883⟩,⟨(R Z1072 u69 69),Z2250,(R Z3233 u64 64),Z3991⟩⟩,⟨⟨⟨Z289,Z4113,Z289,Z289⟩,Z1476,Z2427,Z3566⟩,⟨(R u14 Z605 14),Z1773,(R u101 Z2742 101),Z3782⟩,⟨(R u65 Z849 65),Z2025,(R u57 Z2922 57),Z3913⟩,⟨(R u7 Z1148 7),Z2266,Z3324,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4131,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1562,Z2483,Z3633⟩,⟨(R u7 Z713 7),(R (R Z1844 u44 44) u52 52),Z2795,Z3821⟩,⟨(R Z938 u27 27),(R u57 Z2070 57),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3933⟩,⟨(R Z1203 u22 22),(R u101 Z2317 101),Z3375,(R Z4046 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4069,Z88,Z88⟩,(R u57 Z1253 57),Z2358,Z3443⟩,⟨⟨Z494,Z4159,Z494,Z494⟩,Z1606,(R (R Z2617 u49 49) u52 52),Z3701⟩,⟨(R u14 Z762 14),(R u101 Z1901 101),Z2843,Z3866⟩,⟨(R u92 Z1013 92),Z2190,(R (R (R Z3206 u122 122) u125 125) u128 128),Z3957⟩⟩,⟨⟨⟨Z161,Z4097,Z161,Z161⟩,(R u92 Z1438 92),Z2395,Z3510⟩,⟨(R (R Z568 u10 10) u44 44),Z1723,Z2693,Z3757⟩,⟨Z802,(R u101 Z1939 101),Z2888,Z3896⟩,⟨Z1120,Z2254,Z3257,Z3996⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4117,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1498 u89 89) u125 125),(R (R Z2456 u44 44) u64 64),Z3589⟩,⟨(R Z625 u5 5),Z1799,Z2755,Z3787⟩,⟨(R u26 Z866 26),Z2031,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3919⟩,⟨(R u71 Z1171 71),Z2270,Z3331,(R Z4015 u22 22)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4136,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1574 u27 27),(R Z2487 u128 128),Z3645⟩,⟨(R u7 Z722 7),Z1850,Z2806,Z3826⟩,⟨Z950,(R u57 Z2083 57),(R u57 Z3106 57),Z3937⟩,⟨Z1212,Z2332,Z3384,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4056,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1221,Z2340,Z3401⟩,⟨⟨(R u71 Z365 71),Z4142,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1588,(R u50 Z2560 50),Z3656⟩,⟨(R u71 Z739 71),Z1867,Z2815,Z3832⟩,⟨Z970,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z3117 57),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4075,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),Z2372,Z3454⟩,⟨⟨Z515,Z4164,Z515,Z515⟩,(R (R Z1631 u28 28) u64 64),(R u113 Z2636 113),Z3713⟩,⟨(R u14 Z770 14),(R u37 Z1908 37),Z2858,Z3876⟩,⟨Z1041,(R Z2195 u44 44),Z3211,Z3983⟩⟩,⟨⟨⟨Z186,Z4105,Z186,Z186⟩,(R u92 Z1445 92),Z2409,Z3524⟩,⟨(R u92 Z575 92),(R u50 Z1729 50),(R u37 Z2703 37),Z3762⟩,⟨(R Z810 u78 78),(R u37 (R u7 Z1973 7) 37),(R Z2907 u128 128),(R Z3905 u27 27)⟩,⟨(R u7 Z1132 7),Z2259,(R (R Z3263 u123 123) u125 125),(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4124,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1541,(R (R Z2461 u44 44) u64 64),Z3615⟩,⟨(R u14 (R Z674 u10 10) 14),Z1819,(R u50 Z2770 50),Z3803⟩,⟨(R u50 Z880 50),Z2051,(R u57 Z3011 57),Z3924⟩,⟨Z1187,(R u37 Z2278 37),Z3351,(R Z4038 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4061,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1225,(R u14 Z2344 14),Z3427⟩,⟨⟨(R u71 Z370 71),Z4146,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1592,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3663⟩,⟨(R u71 Z746 71),(R u37 Z1883 37),Z2830,Z3858⟩,⟨(R Z991 u28 28),(R Z2165 u105 105),Z3158,Z3949⟩⟩,⟨⟨⟨Z141,Z4079,Z141,Z141⟩,(R u92 Z1425 92),Z2383,Z3498⟩,⟨Z529,(R u92 Z1643 92),Z2680,Z3719⟩,⟨(R u14 Z774 14),(R u37 Z1912 37),Z2869,Z3880⟩,⟨Z1051,(R (R Z2219 u105 105) u123 123),Z3230,Z3988⟩⟩,⟨⟨⟨Z247,Z4110,Z247,Z247⟩,(R Z1469 u30 30),Z2418,Z3551⟩,⟨Z594,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u113 (R u101 Z2732 101) 113),Z3776⟩,⟨(R Z833 u49 49),(R u101 (R u71 Z1999 71) 101),(R Z2911 u128 128),Z3909⟩,⟨(R u7 Z1143 7),Z2263,Z3321,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4128,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1555,Z2470,Z3619⟩,⟨(R (R u14 (R Z678 u10 10) 14) u30 30),(R (R Z1839 u44 44) u52 52),Z2788,Z3816⟩,⟨Z917,Z2056,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3930⟩,⟨Z1200,Z2299,Z3359,(R Z4042 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4065,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 (R u26 Z1242 26) 57),(R u14 Z2348 14),Z3436⟩,⟨⟨(R Z410 u10 10),Z4151,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1598,Z2612,Z3670⟩,⟨Z758,(R u101 Z1892 101),Z2837,Z3862⟩,⟨(R (R Z996 u28 28) u52 52),(R Z2169 u122 122),(R (R Z3183 u30 30) u58 58),Z3953⟩⟩,⟨⟨⟨Z158,Z4089,Z158,Z158⟩,(R u92 Z1429 92),Z2389,Z3506⟩,⟨Z546,(R u37 (R u1 Z1672 1) 37),Z2690,Z3733⟩,⟨Z778,(R u101 Z1934 101),(R (R Z2884 u52 52) u64 64),Z3885⟩,⟨(R Z1075 u69 69),Z2251,(R Z3234 u64 64),Z3992⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4114,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,(R (R Z1495 u89 89) u125 125),Z2430,Z3568⟩,⟨(R u14 Z606 14),Z1787,(R u113 (R u101 Z2745 101) 113),Z3783⟩,⟨(R u113 (R u65 Z853 65) 113),Z2028,(R u57 Z2924 57),Z3915⟩,⟨(R u7 Z1149 7),Z2267,Z3325,(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4132,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1563,(R Z2484 u128 128),Z3635⟩,⟨(R u7 Z714 7),Z1846,Z2799,Z3823⟩,⟨(R Z943 u27 27),(R u57 Z2074 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3934⟩,⟨(R Z1205 u22 22),(R (R Z2325 u105 105) u125 125),Z3378,(R Z4047 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4070,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R u26 (R Z1309 u10 10) 26) u28 28) u30 30),Z2361,Z3445⟩,⟨⟨Z497,Z4160,Z497,Z497⟩,(R (R Z1627 u28 28) u30 30),(R (R Z2618 u49 49) u52 52),Z3707⟩,⟨Z764,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2847,Z3868⟩,⟨(R u92 Z1016 92),(R Z2191 u44 44),(R (R (R Z3207 u122 122) u125 125) u128 128),Z3958⟩⟩,⟨⟨⟨Z162,Z4099,Z162,Z162⟩,(R u92 Z1439 92),Z2401,Z3512⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u50 Z1724 50),(R Z2695 u114 114),Z3758⟩,⟨Z803,(R u101 Z1940 101),Z2889,Z3899⟩,⟨Z1124,Z2255,(R (R (R Z3258 u123 123) u125 125) u128 128),Z3997⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4118,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1499 u89 89) u125 125),(R Z2457 u44 44),Z3609⟩,⟨(R (R (R Z646 u69 69) u73 73) u78 78),(R Z1813 u97 97),(R u50 Z2758 50),Z3789⟩,⟨(R u50 Z868 50),Z2033,(R u57 Z3000 57),Z3920⟩,⟨(R u71 Z1172 71),Z2271,Z3333,(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4137,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1579 u27 27),(R u121 (R u113 Z2525 113) 121),Z3651⟩,⟨(R u7 Z723 7),Z1851,Z2807,Z3827⟩,⟨Z952,Z2086,(R u57 Z3110 57),Z3938⟩,⟨Z1213,(R u14 Z2333 14),Z3385,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4057,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1222,Z2341,Z3408⟩,⟨⟨(R u71 Z366 71),Z4143,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1589,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3658⟩,⟨(R u71 Z740 71),Z1868,Z2817,Z3833⟩,⟨Z973,(R (R Z2142 u10 10) u58 58),(R u57 Z3118 57),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4076,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 Z1372 92),(R Z2377 u78 78),Z3456⟩,⟨⟨(R Z519 u27 27),Z4165,(R Z519 u27 27),(R Z519 u27 27)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2645 u123 123),Z3715⟩,⟨(R u14 Z771 14),(R u37 Z1909 37),Z2859,Z3877⟩,⟨(R (R Z1044 u5 5) u22 22),Z2201,Z3226,Z3984⟩⟩,⟨⟨⟨Z187,Z4106,Z187,Z187⟩,(R u92 (R Z1446 u90 90) 92),Z2411,Z3545⟩,⟨Z583,(R u50 Z1732 50),(R u37 Z2710 37),Z3763⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1974 7) 37),Z2908,(R Z3906 u27 27)⟩,⟨(R u7 Z1135 7),Z2260,Z3317,(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4125,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1547 u78 78) u90 90),Z2462,Z3616⟩,⟨(R (R u14 (R Z675 u10 10) 14) u30 30),Z1822,(R Z2777 u22 22),Z3805⟩,⟨(R u50 (R u26 Z884 26) 50),Z2053,(R u57 Z3013 57),Z3925⟩,⟨Z1189,(R u37 Z2281 37),Z3352,(R Z4039 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4062,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1226,(R u14 Z2345 14),Z3432⟩,⟨⟨Z386,Z4148,Z386,Z386⟩,Z1594,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3665⟩,⟨(R u71 Z748 71),(R u37 (R Z1888 u5 5) 37),Z2832,Z3859⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z2166 u105 105) u122 122),(R (R Z3179 u58 58) u64 64),Z3950⟩⟩,⟨⟨⟨Z155,Z4082,Z155,Z155⟩,(R u92 Z1426 92),Z2385,Z3500⟩,⟨Z538,(R u92 Z1644 92),Z2681,Z3721⟩,⟨Z775,(R u37 Z1913 37),Z2875,Z3881⟩,⟨Z1054,(R (R Z2220 u105 105) u123 123),Z3231,Z3989⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4111,(R u14 Z262 14),(R u14 Z262 14)⟩,(R Z1470 u30 30),Z2420,Z3563⟩,⟨Z599,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u101 Z2736 101),Z3778⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z2000 71) 101),(R u57 Z2919 57),Z3910⟩,⟨(R u7 Z1145 7),Z2264,Z3322,(R Z4008 u22 22)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4129,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1556,Z2472,Z3620⟩,⟨(R u7 Z707 7),(R (R Z1842 u44 44) u52 52),Z2793,Z3817⟩,⟨Z921,Z2057,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3931⟩,⟨Z1201,(R u101 Z2304 101),Z3372,(R Z4043 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4067,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 (R u26 Z1244 26) 57),(R u14 Z2349 14),Z3437⟩,⟨⟨(R (R (R (R Z487 u66 66) u73 73) u78 78) u90 90),Z4152,(R (R (R (R Z487 u66 66) u73 73) u78 78) u90 90),(R (R (R (R Z487 u66 66) u73 73) u78 78) u90 90)⟩,Z1600,(R (R Z2615 u49 49) u52 52),Z3689⟩,⟨(R u14 Z759 14),(R u101 Z1895 101),Z2839,Z3863⟩,⟨(R u92 Z1001 92),Z2170,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3955⟩⟩,⟨⟨⟨Z159,Z4093,Z159,Z159⟩,(R u92 Z1430 92),Z2392,Z3508⟩,⟨Z551,(R u37 (R u1 Z1677 1) 37),Z2691,Z3753⟩,⟨Z791,(R u101 Z1936 101),(R (R Z2885 u52 52) u64 64),Z3886⟩,⟨Z1104,Z2252,(R Z3235 u64 64),Z3994⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4115,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R Z1496 u89 89) u125 125),Z2432,Z3569⟩,⟨(R u14 Z609 14),Z1788,Z2753,Z3784⟩,⟨(R u113 (R u65 Z856 65) 113),Z2029,(R u57 Z2925 57),Z3916⟩,⟨(R u71 Z1163 71),Z2268,Z3327,(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4133,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1568,(R Z2485 u128 128),Z3642⟩,⟨(R u7 Z716 7),Z1848,(R Z2802 u114 114),Z3824⟩,⟨Z945,(R u57 Z2076 57),(R u92 Z3098 92),Z3935⟩,⟨(R Z1206 u22 22),Z2329,Z3380,(R Z4048 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4071,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2366,Z3446⟩,⟨⟨Z500,Z4161,Z500,Z500⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u113 Z2623 113),Z3708⟩,⟨Z765,Z1905,Z2850,Z3873⟩,⟨Z1019,(R Z2192 u44 44),(R (R Z3208 u125 125) u128 128),Z3959⟩⟩,⟨⟨⟨Z163,Z4101,Z163,Z163⟩,(R u92 Z1440 92),Z2404,Z3514⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u50 Z1726 50),(R Z2696 u114 114),Z3759⟩,⟨Z804,Z1958,Z2891,Z3900⟩,⟨Z1125,Z2256,(R (R (R Z3259 u123 123) u125 125) u128 128),Z3998⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4119,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1528,(R (R Z2458 u44 44) u64 64),Z3610⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),(R Z1814 u97 97),(R u50 Z2764 50),Z3791⟩,⟨(R u50 (R u26 Z873 26) 50),Z2034,(R u57 Z3001 57),Z3921⟩,⟨(R u71 Z1174 71),Z2273,Z3335,(R Z4034 u27 27)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4138,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1580,(R u121 (R u113 Z2529 113) 121),Z3652⟩,⟨(R u7 Z725 7),Z1852,Z2808,Z3828⟩,⟨Z958,Z2117,(R u57 Z3111 57),Z3940⟩,⟨Z1215,Z2335,Z3386,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1223,(R u14 Z2342 14),Z3424⟩,⟨⟨(R u71 Z368 71),Z4144,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1590,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3660⟩,⟨(R u71 Z742 71),Z1869,Z2824,Z3853⟩,⟨Z976,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u57 Z3123 57),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4077,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 Z1373 92),(R Z2380 u78 78),Z3458⟩,⟨⟨Z525,Z4166,Z525,Z525⟩,(R u92 Z1633 92),Z2678,Z3716⟩,⟨(R u14 Z772 14),(R u37 Z1910 37),Z2862,Z3878⟩,⟨(R (R Z1046 u5 5) u22 22),(R (R Z2217 u105 105) u123 123),Z3227,Z3985⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4107,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1447,Z2414,Z3547⟩,⟨(R u92 Z588 92),Z1734,(R Z2722 u49 49),Z3764⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z1988 71) 101),(R Z2909 u128 128),Z3907⟩,⟨(R u7 Z1137 7),Z2261,Z3318,(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4126,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1552 u78 78) u90 90),Z2463,Z3617⟩,⟨(R (R u14 Z676 14) u30 30),Z1825,Z2781,Z3809⟩,⟨Z891,Z2054,(R Z3024 u27 27),Z3926⟩,⟨Z1191,(R u37 Z2285 37),Z3353,(R Z4040 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4063,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1227,Z2346,Z3433⟩,⟨⟨(R u1 Z398 1),Z4149,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1595,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3666⟩,⟨(R u71 Z749 71),(R u101 Z1889 101),Z2833,Z3860⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z2167 u105 105) u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3951⟩⟩,⟨⟨⟨Z156,Z4085,Z156,Z156⟩,(R u92 Z1427 92),Z2386,Z3501⟩,⟨(R Z540 u73 73),(R Z1656 u128 128),Z2682,Z3722⟩,⟨Z776,(R u37 Z1915 37),(R (R Z2880 u52 52) u64 64),Z3882⟩,⟨Z1058,(R (R Z2222 u105 105) u123 123),(R Z3232 u64 64),Z3990⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4112,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z1472 u30 30),Z2424,Z3564⟩,⟨(R u14 Z602 14),Z1765,(R u113 (R u101 Z2738 101) 113),Z3780⟩,⟨(R u113 (R u65 Z847 65) 113),Z2011,(R u57 Z2921 57),Z3911⟩,⟨(R u7 Z1146 7),Z2265,Z3323,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z334,Z4130,Z334,Z334⟩,Z1557,(R Z2482 u128 128),Z3632⟩,⟨(R u7 Z710 7),(R (R Z1843 u44 44) u52 52),Z2794,Z3820⟩,⟨Z924,(R u57 Z2067 57),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3932⟩,⟨Z1202,(R u101 Z2311 101),Z3373,(R Z4045 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4068,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 (R u26 Z1245 26) 57),Z2356,Z3439⟩,⟨⟨Z493,Z4158,Z493,Z493⟩,Z1603,(R (R Z2616 u49 49) u52 52),Z3696⟩,⟨(R u14 Z761 14),(R u101 Z1896 101),Z2841,Z3864⟩,⟨(R u92 Z1005 92),Z2188,(R (R (R Z3205 u122 122) u125 125) u128 128),Z3956⟩⟩,⟨⟨⟨Z160,Z4095,Z160,Z160⟩,(R u92 Z1437 92),Z2394,Z3509⟩,⟨(R (R Z567 u10 10) u28 28),Z1712,Z2692,Z3756⟩,⟨Z794,(R u101 Z1937 101),Z2886,Z3895⟩,⟨Z1106,Z2253,(R Z3236 u64 64),Z3995⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4116,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1497 u125 125),Z2435,Z3570⟩,⟨Z612,Z1791,(R u50 Z2754 50),Z3786⟩,⟨Z864,Z2030,(R u57 Z2928 57),Z3918⟩,⟨(R u71 Z1167 71),Z2269,Z3328,(R Z4014 u22 22)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4135,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1569,(R Z2486 u128 128),Z3644⟩,⟨(R u7 Z719 7),Z1849,(R Z2804 u114 114),Z3825⟩,⟨Z948,(R u57 Z2080 57),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3936⟩,⟨Z1210,Z2330,Z3382,(R Z4049 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4072,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z2367,Z3451⟩,⟨⟨Z506,Z4162,Z506,Z506⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2626,Z3710⟩,⟨Z768,(R u37 Z1906 37),Z2855,Z3874⟩,⟨Z1023,(R Z2193 u44 44),(R (R Z3209 u122 122) u125 125),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z164,Z4103,Z164,Z164⟩,(R u92 (R Z1441 u90 90) 92),Z2406,Z3515⟩,⟨(R (R Z571 u28 28) u44 44),Z1727,(R Z2697 u114 114),Z3760⟩,⟨(R Z805 u78 78),(R u37 (R u7 Z1962 7) 37),Z2895,(R Z3901 u22 22)⟩,⟨Z1126,Z2257,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4000 u22 22) u27 27)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4122,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1530,(R Z2459 u64 64),Z3613⟩,⟨(R (R Z651 u69 69) u73 73),(R Z1817 u97 97),(R u50 Z2765 50),Z3792⟩,⟨(R u26 Z878 26),Z2035,(R u57 Z3002 57),Z3922⟩,⟨(R u71 Z1175 71),Z2274,Z3337,(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4139,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1583,(R u121 (R u113 Z2532 113) 121),Z3653⟩,⟨(R u71 Z733 71),Z1865,Z2811,Z3829⟩,⟨Z964,(R (R Z2138 u44 44) u58 58),(R u57 Z3112 57),(R Z3941 u22 22)⟩,⟨Z1217,(R u14 Z2336 14),Z3388,Z4054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
