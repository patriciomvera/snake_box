import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (lf 53330676293661) (lf 105015642742935) (lf 123710025212113)) (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (lf 125905692565667) (lf 1153027620231053472) (lf 1908841)) (node (node (lf 99516071190661) (lf 3506557) (lf 99516071190661) (lf 99516071190661)) (lf 1044931881915941000) (lf 8707854109071898083468) (lf 16040960209)) (node (lf 120407194837147) (lf 35737416622121) (lf 14967087323) (lf 1711436586065690716))) (node (node (node (lf 11074117765) (lf 3375401) (lf 11074117765) (lf 11074117765)) (lf 106113677893785) (lf 138001528610987) (lf 9445746396616225063072)) (node (node (lf 14026940553) (lf 3539285) (lf 14026940553) (lf 14026940553)) (lf 8412526040113556504708) (lf 125908377182341) (lf 7181459499)) (node (node (lf 1252030385236402194) (lf 102266124582956) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 129205167022243) (lf 1794259) (lf 974947)) (node (lf 10478164982626875818004) (lf 106114751766673) (lf 68725718605853) (lf 14093861976347205419070))) (node (node (node (lf 84122371432581) (lf 3391797) (lf 84122371432581) (lf 84122371432581)) (lf 6644097059) (lf 4362592303) (lf 59930162520101)) (node (node (lf 10403094675) (lf 3539297) (lf 10403094675) (lf 10403094675)) (lf 100617059377319) (lf 7047094281) (lf 59930162339885)) (node (node (lf 48930482233367) (lf 125357211287616) (lf 48930482233367) (lf 48930482233367)) (lf 97318390292621) (lf 121510599237829) (lf 2056371)) (node (lf 2214846487) (lf 3959840787) (lf 139103053766869) (lf 3449251))) (node (node (node (lf 9887797121270329483268) (lf 3375425) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 55528894275619) (lf 864796144299262110) (lf 61029942616103)) (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (lf 26940786647049) (lf 7315529805) (lf 139104127590605)) (node (lf 119307817394313) (lf 7449468967) (lf 1777753) (lf 8389615675)) (node (lf 14966579355) (lf 169328347742228) (lf 1826911) (lf 3490065)))) (node (node (node (node (lf 1335443) (lf 3490077) (lf 1335443) (lf 1335443)) (lf 53330676293649) (lf 1107989974220161190) (lf 123709890961617)) (node (node (lf 3288473613) (lf 3293515) (lf 3288473613) (lf 3288473613)) (lf 125905692598437) (lf 5704884293) (lf 7047258153)) (node (node (lf 117108525670533) (lf 3408255) (lf 117108525670533) (lf 117108525670533)) (lf 58827831877675) (lf 6510223377) (lf 15906709713)) (node (lf 102815008776339) (lf 35737416572945) (lf 14967070931) (lf 1153060609606910172))) (node (node (node (lf 13221798021) (lf 3506473) (lf 13221798021) (lf 13221798021)) (lf 123708011454621) (lf 1126004372998078634) (lf 6778806307)) (node (node (lf 7674638256168252833928) (lf 3277149) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 56627600613411) (lf 1630279) (lf 15906726059)) (node (node (lf 100615985504407) (lf 105565196386356) (lf 100615985504407) (lf 100615985504407)) (lf 1417261) (lf 51132995625029) (lf 1007699)) (node (lf 121506840682651) (lf 12953460905) (lf 68725987057741) (lf 17248821441))) (node (node (node (lf 83572548509828) (lf 3522869) (lf 83572548509828) (lf 83572548509828)) (lf 12013838499) (lf 4228341815) (lf 13134568226422340206628)) (node (node (lf 1220629) (lf 3457381) (lf 1220629) (lf 1220629)) (lf 127005338427555) (lf 12101532535097922191368) (lf 15906726117)) (node (node (lf 10330573011789929414664) (lf 125359358771296) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8707655931444491223180) (lf 990910679573217428) (lf 1126035161941164210)) (node (lf 4228112411) (lf 12148170899) (lf 139103322218709) (lf 3514795))) (node (node (node (lf 112710479126669) (lf 3522881) (lf 112710479126669) (lf 112710479126669)) (lf 29139809902597) (lf 35738356162593) (lf 108203214782563847118798886)) (node (node (lf 46732801122309) (lf 3391859) (lf 46732801122309) (lf 46732801122309)) (lf 10920940888539839889416) (lf 7315628109) (lf 9298226494919463764140)) (node (lf 972861642219094152) (lf 12819243183) (lf 6510288921) (lf 8255266875)) (node (lf 8191210140627843104918) (lf 99517749035156) (lf 15101321435) (lf 3211543)))) (node (node (node (node (lf 4630618117) (lf 3178785) (lf 4630618117) (lf 4630618117)) (lf 87046201075363972919787536) (lf 9076653868811560468630) (lf 123709890896033)) (node (node (lf 5436088337) (lf 3227987) (lf 5436088337) (lf 5436088337)) (lf 99517413499013) (lf 5704818693) (lf 15638241449)) (node (node (lf 7822122132367603810436) (lf 3539327) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 96218878664867) (lf 123159329734800) (lf 17248886961)) (node (lf 981886983952629915) (lf 106114751783085) (lf 16846119067) (lf 140754468831452))) (node (node (node (lf 1140924421) (lf 3375405) (lf 1140924421) (lf 1140924421)) (lf 123708011454609) (lf 9224227823600260169882) (lf 15772459235)) (node (node (lf 3422724115) (lf 3277151) (lf 3422724115) (lf 3422724115)) (lf 30239724199971) (lf 4765294601) (lf 16846250155)) (node (node (lf 10671546515) (lf 126455917625396) (lf 10671546515) (lf 10671546515)) (lf 59926672416805) (lf 51132995510293) (lf 679987)) (node (lf 720662262378037388) (lf 3691421747) (lf 51132995575837) (lf 3227907))) (node (node (node (lf 15944059559941) (lf 3473719) (lf 15944059559941) (lf 15944059559941)) (lf 15235113123) (lf 4228309023) (lf 128108474179749)) (node (node (lf 29139004465171) (lf 3408231) (lf 29139004465171) (lf 29139004465171)) (lf 1035923583082487970) (lf 181426532859980) (lf 130307900350637)) (node (node (lf 84122774184073) (lf 2064508) (lf 84122774184073) (lf 84122774184073)) (lf 1433647) (lf 14564352199) (lf 7986798647)) (node (lf 6375858207) (lf 12550824099) (lf 139103322218653) (lf 3178765))) (node (node (node (lf 918820095555379332) (lf 3260743) (lf 918820095555379332) (lf 918820095555379332)) (lf 55528894341157) (lf 1441187619047604256) (lf 127008828350631)) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (lf 92919941079177) (lf 14832771277) (lf 7449927727)) (node (lf 17044376608787) (lf 16040452267) (lf 123709622493337) (lf 16980598971)) (node (lf 35736342749209) (lf 11437260579116744491030) (lf 1843297) (lf 3375385)))) (node (node (node (node (lf 10000343173) (lf 3211559) (lf 10000343173) (lf 10000343173)) (lf 106113677910169) (lf 11585104749883086422042) (lf 8302034753247350751392)) (node (node (lf 10805715085) (lf 3391829) (lf 10805715085) (lf 10805715085)) (lf 6641602578041397330052) (lf 55531042021381) (lf 7315742819)) (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (lf 129204227498147) (lf 1522266157712302098) (lf 1153052362329948336)) (node (lf 15944730714125) (lf 12953460911) (lf 68725987057755) (lf 1720442135784570942))) (node (node (node (lf 22541666230281) (lf 3522861) (lf 22541666230281) (lf 22541666230281)) (lf 1335331) (lf 35738356244511) (lf 15772442787)) (node (node (lf 5570224147) (lf 3408225) (lf 5570224147) (lf 5570224147)) (lf 10847144912193109418018) (lf 7047094341) (lf 59930565189677)) (node (node (lf 1253401) (lf 123157516910646) (lf 1253401) (lf 1253401)) (lf 90673421184014633310388236) (lf 12544200348022960848916) (lf 2023635)) (node (lf 990878240020267148) (lf 3959873587) (lf 105181121517887267174711324) (lf 3293443))) (node (node (node (lf 24740957888517) (lf 3391803) (lf 24740957888517) (lf 24740957888517)) (lf 29139809902627) (lf 106115691372719) (lf 1044961022799544484)) (node (node (lf 29139004497941) (lf 3211631) (lf 29139004497941) (lf 29139004497941)) (lf 57727112241189) (lf 15705260236) (lf 15906676909)) (node (lf 119307280507017) (lf 7449485359) (lf 1108007568621060246) (lf 2056315)) (node (lf 12819112095) (lf 169328347856932) (lf 139103053652125) (lf 3244303))) (node (node (node (lf 385055) (lf 3424585) (lf 385055) (lf 385055)) (lf 95119098552483) (lf 141300197744801) (lf 8781695141208057757862)) (node (node (lf 117110136283283) (lf 3391869) (lf 117110136283283) (lf 117110136283283)) (lf 1044931881915957412) (lf 13758931085) (lf 16040911023)) (node (lf 10404368998033204142098) (lf 8781505959783715651750) (lf 6241869907) (lf 2072701)) (node (lf 35736342732825) (lf 11437512784544503480342) (lf 12986944728738600517712) (lf 3522841))))) (node (node (node (node (node (lf 141839281831940) (lf 3326235) (lf 141839281831940) (lf 141839281831940)) (lf 35736342700049) (lf 135802505322663) (lf 123710025212065)) (node (node (lf 11678236816) (lf 3195211) (lf 11678236816) (lf 11678236816)) (lf 125906229436579) (lf 1153027620231053472) (lf 7047274597)) (node (node (lf 117108257235077) (lf 3539325) (lf 117108257235077) (lf 117108257235077)) (lf 1400875) (lf 1712209) (lf 16040960177)) (node (lf 102814874558611) (lf 35737416605737) (lf 14832853203) (lf 208915598770268))) (node (node (node (lf 13221601413) (lf 3408169) (lf 13221601413) (lf 13221601413)) (lf 123705863938201) (lf 138001528610971) (lf 1859683)) (node (node (lf 11879587985) (lf 3359067) (lf 11879587985) (lf 11879587985)) (lf 8412526040113757855876) (lf 125358554316997) (lf 16040960235)) (node (node (lf 87421443301523) (lf 125355869110316) (lf 87421443301523) (lf 87421443301523)) (lf 1053937981860438178) (lf 1728659) (lf 974931)) (node (lf 10478164982626875768844) (lf 12953460909) (lf 53332555767885) (lf 17249050849))) (node (node (node (lf 92918464454789) (lf 3424565) (lf 92918464454789) (lf 92918464454789)) (lf 87650737709102135901454371) (lf 4362592287) (lf 59930430971941)) (node (node (lf 14161191059) (lf 3375461) (lf 14161191059) (lf 14161191059)) (lf 127005338443943) (lf 12101532535098593296452) (lf 68726792233005)) (node (node (lf 10330320810210796666888) (lf 126456722931776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 130303739076749) (lf 119311307415701) (lf 1859795)) (node (lf 4228128799) (lf 12282405043) (lf 121510733455517) (lf 3457285))) (node (node (node (lf 86321394720901) (lf 3408193) (lf 86321394720901) (lf 86321394720901)) (lf 29140078370853) (lf 864796144030826654) (lf 61029808365607)) (node (node (lf 29139004465157) (lf 3342703) (lf 29139004465157) (lf 29139004465157)) (lf 10920688686960707141640) (lf 5436448781) (lf 139104127590573)) (node (lf 720660063086346376) (lf 7449600047) (lf 6510288981) (lf 1007723)) (node (lf 12819095703) (lf 12148162724) (lf 6510338139) (lf 3358995)))) (node (node (node (node (lf 10872832132) (lf 3522845) (lf 10872832132) (lf 10872832132)) (lf 87045020344130017658339344) (lf 1107989974220161174) (lf 141302345474265)) (node (node (lf 2214731785) (lf 3342667) (lf 2214731785) (lf 2214731785)) (lf 99517145063557) (lf 6778626117) (lf 15638257893)) (node (node (lf 117110136348821) (lf 3441023) (lf 117110136348821) (lf 117110136348821)) (lf 32438747488291) (lf 15101206733) (lf 15906709681)) (node (lf 120407194820755) (lf 11215841098488869093392) (lf 16846151899) (lf 140754468946156))) (node (node (node (lf 7231862348606289805445) (lf 3522857) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 106113677861009) (lf 1126004372998078618) (lf 7181492323)) (node (node (lf 1204243) (lf 3342685) (lf 1204243) (lf 1204243)) (lf 30239724216359) (lf 21878325319) (lf 16846282987)) (node (node (lf 10671562903) (lf 116560312827956) (lf 10671562903) (lf 10671562903)) (lf 26941055131685) (lf 51132995624981) (lf 1007667)) (node (lf 86322065875085) (lf 11879653521) (lf 53332555702301) (lf 3162371))) (node (node (node (lf 92368641532036) (lf 3359031) (lf 92368641532036) (lf 92368641532036)) (lf 15235063971) (lf 4228341807) (lf 13134550210374361710628)) (node (node (lf 15944596496403) (lf 3506533) (lf 15944596496403) (lf 15944596496403)) (lf 127005875298467) (lf 12101532535098593296392) (lf 16980484331)) (node (node (lf 10330573015638421454856) (lf 1835104) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1062946280693907596) (lf 972894631594852500) (lf 2023543)) (node (lf 6375596059) (lf 12550856883) (lf 123709890928797) (lf 3522821))) (node (node (node (lf 95118293049477) (lf 3547567) (lf 95118293049477) (lf 95118293049477)) (lf 55528894308389) (lf 1441187619047604256) (lf 108203214755541699262988326)) (node (node (lf 83417800140907063963435012) (lf 3424627) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 10920940892388331929608) (lf 7315496973) (lf 1957999)) (node (lf 972865490711134344) (lf 16040468655) (lf 15101272277) (lf 8255135803)) (node (lf 1318945) (lf 12148048020) (lf 123710025195679) (lf 3227927)))) (node (node (node (node (lf 2483200005) (lf 3277089) (lf 2483200005) (lf 2483200005)) (lf 88521357631641) (lf 1531963) (lf 141302345474209)) (node (node (lf 5436219409) (lf 3277139) (lf 5436219409) (lf 5436219409)) (lf 125906229502117) (lf 6778560517) (lf 128108541542568)) (node (node (lf 7822230220957885309074) (lf 1245208) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 102816082665643) (lf 1728595) (lf 1153052362330144976)) (node (lf 981886983952621714) (lf 11879702701) (lf 9224371956933029675162) (lf 8255299679))) (node (node (node (lf 22541666164741) (lf 3391789) (lf 22541666164741) (lf 22541666164741)) (lf 8264866511433774596240) (lf 1564735) (lf 15369789603)) (node (node (lf 5570207763) (lf 3318163) (lf 5570207763) (lf 5570207763)) (lf 56628540137507) (lf 7047094343) (lf 9224444023324234498218)) (node (node (lf 12282159251) (lf 1474612) (lf 12282159251) (lf 12282159251)) (lf 59926403915789) (lf 12544200349672429731908) (lf 13651140118577370775602)) (node (lf 8117288054694580748428) (lf 3959857203) (lf 68725718556701) (lf 3252619))) (node (node (node (lf 24740152582149) (lf 3506487) (lf 24740152582149) (lf 24740152582149)) (lf 8338730055520019054755) (lf 106115691405495) (lf 130307497435301)) (node (node (lf 46731190509587) (lf 3424615) (lf 46731190509587) (lf 46731190509587)) (lf 1035927981531652258) (lf 1794253) (lf 139104127639725)) (node (lf 119307280507029) (lf 3288719403) (lf 14564253847) (lf 2023655)) (node (lf 86441664369572614550798358) (lf 12550824083) (lf 139103053717709) (lf 3195149))) (node (node (node (lf 918828891648401540) (lf 3342663) (lf 918828891648401540) (lf 918828891648401540)) (lf 55528357404677) (lf 1441187619047604256) (lf 131407143297191)) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (lf 128104447402149) (lf 15906513101) (lf 1648378493627318318)) (node (lf 32437673631771) (lf 12819226791) (lf 123159866671256) (lf 16846250171)) (node (lf 53328528793625) (lf 11437512784544503578662) (lf 53332690051153) (lf 3408153)))) (node (node (node (node (lf 11074084997) (lf 3227943) (lf 11074084997) (lf 11074084997)) (lf 123705863954585) (lf 94905178124557991190806554) (lf 9445746397716005191840)) (node (node (lf 14026940557) (lf 3424597) (lf 14026940557) (lf 14026940557)) (lf 8412526040113757855906) (lf 125908377247941) (lf 7315742763)) (node (node (lf 30238247673875) (lf 105564391079976) (lf 30238247673875) (lf 30238247673875)) (lf 129205167038635) (lf 1745107) (lf 1153052362061512880)) (node (lf 51129505521685) (lf 106114751766697) (lf 53332555816989) (lf 1720442135784439870))) (node (node (node (lf 1677860873) (lf 3359023) (lf 1677860873) (lf 1677860873)) (lf 2617548835) (lf 4362592315) (lf 1053968771944571042)) (node (node (lf 5570256915) (lf 3440993) (lf 5570256915) (lf 5570256915)) (lf 96218610196643) (lf 5436383241) (lf 68726792478765)) (node (node (lf 18143619768341) (lf 1490998) (lf 18143619768341) (lf 18143619768341)) (lf 11068532859376786292748) (lf 12544200349672429617172) (lf 2023603)) (node (lf 990879889489035404) (lf 3691405347) (lf 123709890978005) (lf 3326211))) (node (node (node (lf 42333143932933) (lf 3440955) (lf 42333143932933) (lf 42333143932933)) (lf 55528088969251) (lf 106115691372703) (lf 1062975421309026468)) (node (node (lf 46731190542357) (lf 3244399) (lf 46731190542357) (lf 46731190542357)) (lf 26940786663433) (lf 1679437) (lf 16980484301)) (node (lf 88520954912905) (lf 3154468903) (lf 1108004269683425430) (lf 1024123)) (node (lf 14966595743) (lf 169328347856916) (lf 9298167940976811344076) (lf 3260687))) (node (node (node (lf 148437157003280) (lf 3457353) (lf 148437157003280) (lf 148437157003280)) (lf 99517145063587) (lf 106115624206496) (lf 9076843046387410583718)) (node (node (lf 86321931657349) (lf 3416479) (lf 86321931657349) (lf 86321931657349)) (lf 8560081976655523119240) (lf 15906611405) (lf 131407344877742)) (node (lf 10404369013426501156891) (lf 1450033) (lf 6241869851) (lf 1711436586065690716)) (node (lf 53328528777241) (lf 93696104730988573316399126) (lf 12986944728738600517664) (lf 3162395))))) (node (node (node (node (node (lf 1204357) (lf 3375389) (lf 1204357) (lf 1204357)) (lf 53328528744465) (lf 135801968320663) (lf 123710025179345)) (node (node (lf 1187857) (lf 3244363) (lf 1187857) (lf 1187857)) (lf 99517413531813) (lf 140750441808032) (lf 57731273498665)) (node (node (lf 117110136316053) (lf 3359103) (lf 117110136316053) (lf 117110136316053)) (lf 32438747504683) (lf 6510223437) (lf 17248936169)) (node (lf 120407060603027) (lf 26941055115281) (lf 16846135515) (lf 141304224768237))) (node (node (node (lf 11074183301) (lf 3424553) (lf 11074183301) (lf 11074183301)) (lf 106113677893777) (lf 102816351084699) (lf 6913040483)) (node (node (lf 14027071633) (lf 3391835) (lf 14027071633) (lf 14027071633)) (lf 1368103) (lf 116561924366468) (lf 15906726115)) (node (node (lf 100615582834835) (lf 1409068) (lf 100615582834835) (lf 100615582834835)) (lf 1053944579064430763) (lf 14698569875) (lf 974899)) (node (lf 88521223397525) (lf 11879686289) (lf 68725987057749) (lf 17249050817))) (node (node (node (lf 92919001325701) (lf 3473717) (lf 92919001325701) (lf 92919001325701)) (lf 11208532131) (lf 34638576148527) (lf 59930162274341)) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (lf 127005875314855) (lf 12101460473105837752328) (lf 13429720636300764741676)) (node (node (lf 84628054144109948558278664) (lf 1572928) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 792728653582860428) (lf 121510330671253) (lf 1859763)) (node (lf 6375612447) (lf 12550840499) (lf 139103053766813) (lf 3482023))) (node (node (node (lf 95117487743109) (lf 3440961) (lf 95117487743109) (lf 95117487743109)) (lf 24741763391493) (lf 860289795624386718) (lf 61029808136231)) (node (node (lf 46731190509573) (lf 3482023) (lf 46731190509573) (lf 46731190509573)) (lf 10920940892388331929636) (lf 6241755205) (lf 130307497500845)) (node (lf 7969714099905612644488) (lf 91277957943850287122169894) (lf 53332287332377) (lf 1007707)) (node (lf 14966579351) (lf 12148162708) (lf 6510338079) (lf 3178773)))) (node (node (node (node (lf 1089541) (lf 3359007) (lf 1089541) (lf 1089541)) (lf 87046200935750735069642768) (lf 1107986125593821334) (lf 123709890961569)) (node (node (lf 3288473609) (lf 3440973) (lf 3288473609) (lf 3288473609)) (lf 125906229469349) (lf 5167947781) (lf 128108608659625)) (node (node (lf 117110136283269) (lf 3473791) (lf 117110136283269) (lf 117110136283269)) (lf 58827831894059) (lf 14027432081) (lf 17248919729)) (node (lf 120409073868947) (lf 11215908654132681342992) (lf 14967070875) (lf 140754468946140))) (node (node (node (lf 1122313) (lf 3195179) (lf 1122313) (lf 1122313)) (lf 123705863905425) (lf 1126004372998013082) (lf 6913024035)) (node (node (lf 1543675923) (lf 3211615) (lf 1543675923) (lf 1543675923)) (lf 56628003282983) (lf 1884359) (lf 16040943787)) (node (node (lf 12282175639) (lf 123157382692916) (lf 12282175639) (lf 12282175639)) (lf 59926672416811) (lf 46734814781461) (lf 811091)) (node (lf 121506572230805) (lf 12953460881) (lf 68725987057693) (lf 3187075))) (node (node (node (lf 92369178402948) (lf 3408183) (lf 92369178402948) (lf 92369178402948)) (lf 11476983971) (lf 4228341791) (lf 13134568224772871192612)) (node (node (lf 29138736029715) (lf 3539301) (lf 29138736029715) (lf 29138736029715)) (lf 127005875364007) (lf 12101532535098593280008) (lf 15906726061)) (node (node (lf 10330573015638421438472) (lf 1867876) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1062944631225090188) (lf 990909030104334484) (lf 974951)) (node (lf 4228112407) (lf 12282388643) (lf 139103322218701) (lf 3547567))) (node (node (node (lf 112710479093893) (lf 3211591) (lf 112710479093893) (lf 112710479093893)) (lf 55528088969221) (lf 175926223028272) (lf 108203214782563297027211302)) (node (node (lf 83418980732527781374738436) (lf 3539315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 10920940892388331913224) (lf 100344827939109294114897932) (lf 7449960551)) (node (lf 972865490711117960) (lf 11745452199) (lf 14564368537) (lf 16980599019)) (node (lf 18144022470681) (lf 1499191) (lf 15101321375) (lf 3277079)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3359011) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106113677910173) (lf 11585104751532957909034) (lf 123709622460577)) (node (node (lf 82209907429036952849055752) (lf 3342675) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 125905692565637) (lf 55531042086981) (lf 1925227)) (node (node (lf 7822230218758660702340) (lf 1277980) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 129204361732267) (lf 6107603027) (lf 1153052362330144944)) (node (lf 1286173) (lf 106114751783081) (lf 1810525) (lf 7986733119))) (node (node (node (lf 1677795333) (lf 3440941) (lf 1677795333) (lf 1677795333)) (lf 8265006124671624773776) (lf 35738356244535) (lf 15772475619)) (node (node (lf 1812127763) (lf 3342687) (lf 1812127763) (lf 1812127763)) (lf 56628540203047) (lf 5436399625) (lf 1941613)) (node (node (lf 12282224791) (lf 102266795671606) (lf 12282224791) (lf 12282224791)) (lf 11068262641749675245580) (lf 12544200349672429731860) (lf 2056439)) (node (lf 990879889489084564) (lf 3557187619) (lf 68725718491165) (lf 3260675))) (node (node (node (lf 24740957921293) (lf 3522871) (lf 24740957921293) (lf 24740957921293)) (lf 1351717) (lf 106115691405487) (lf 1062977070778040516)) (node (node (lf 46732801122323) (lf 3457383) (lf 46732801122323) (lf 46732801122323)) (lf 1384489) (lf 1925325) (lf 16980484325)) (node (lf 88520954929289) (lf 3288719399) (lf 1108007568621060294) (lf 16577781943)) (node (lf 10805829787) (lf 1482805) (lf 121510330736797) (lf 3162383))) (node (node (node (lf 918828892453707908) (lf 3375433) (lf 918828892453707908) (lf 918828892453707908)) (lf 55528894275589) (lf 175926222913568) (lf 9076870068535266394310)) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (lf 128104447402121) (lf 14832738501) (lf 16040943847)) (node (lf 32437539397651) (lf 16040452263) (lf 1794139) (lf 16846119099)) (node (lf 53330676293663) (lf 11437512784544503578646) (lf 53332690051105) (lf 3424537)))) (node (node (node (node (lf 13221568645) (lf 3309863) (lf 13221568645) (lf 13221568645)) (lf 123708011454623) (lf 105015911276699) (lf 9445746397716005126304)) (node (node (lf 10805715081) (lf 3473749) (lf 10805715081) (lf 10805715081)) (lf 8412490009117514285188) (lf 117111747289221) (lf 7449960547)) (node (node (lf 30238650343447) (lf 123156577386536) (lf 30238650343447) (lf 30238650343447)) (lf 102816082649251) (lf 14698586323) (lf 1153051262549885104)) (node (lf 51129237020685) (lf 97318390276241) (lf 68725718605909) (lf 1720442135247568958))) (node (node (node (lf 2751602697) (lf 3309873) (lf 2751602697) (lf 2751602697)) (lf 2885984291) (lf 35738356211743) (lf 1876069)) (node (node (lf 82814444134824463330082835) (lf 3490145) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 100616656707747) (lf 5973254153) (lf 68726792429645)) (node (node (lf 13745439023113) (lf 1523770) (lf 13745439023113) (lf 13745439023113)) (lf 11068532857727317475340) (lf 119311307530437) (lf 2056419)) (node (lf 1302559) (lf 3691405331) (lf 139103322218715) (lf 3350935))) (node (node (node (lf 42334217805837) (lf 3522875) (lf 42334217805837) (lf 42334217805837)) (lf 29140078338083) (lf 105015911309487) (lf 1062977070777794724)) (node (node (lf 29138736029701) (lf 3260783) (lf 29138736029701) (lf 29138736029701)) (lf 57727649128487) (lf 5436448837) (lf 16980484269)) (node (lf 119307817394325) (lf 7449468971) (lf 1108007568620961942) (lf 8389615723)) (node (lf 10671579287) (lf 1387137825643986964) (lf 9298167940976811278492) (lf 3293455))) (node (node (node (lf 1302673) (lf 3490121) (lf 1302673) (lf 1302673)) (lf 125905424130211) (lf 140750441922736) (lf 9076870068535266164902)) (node (node (lf 99516339658901) (lf 3441021) (lf 99516339658901) (lf 99516339658901)) (lf 1044928033423917192) (lf 14832738445) (lf 16040960233)) (node (lf 10404369013426501148690) (lf 26941189365801) (lf 6376087579) (lf 208915598884972)) (node (lf 35736342732817) (lf 105015642841255) (lf 12986944728738332016672) (lf 3195163))))) (node (node (node (node (node (lf 1335429) (lf 3391773) (lf 1335429) (lf 1335429)) (lf 53330676293657) (lf 855784546461073558) (lf 123710025113761)) (node (node (lf 2214731789) (lf 3260747) (lf 2214731789) (lf 2214731789)) (lf 95119098552453) (lf 1613893) (lf 7047274537)) (node (node (lf 99516339626117) (lf 3383707) (lf 99516339626117) (lf 99516339626117)) (lf 32438613270563) (lf 53331750395921) (lf 17248919785)) (node (lf 120409073885339) (lf 35737416605713) (lf 14832853147) (lf 141304224768221))) (node (node (node (lf 13221666949) (lf 3457321) (lf 13221666949) (lf 13221666949)) (lf 123705863938193) (lf 855786745484361882) (lf 7181475939)) (node (node (lf 14027202705) (lf 3178845) (lf 14027202705) (lf 14027202705)) (lf 30239321546787) (lf 125358017388676) (lf 16846266603)) (node (node (lf 10268893331) (lf 100067638165556) (lf 10268893331) (lf 10268893331)) (lf 1053944579064422562) (lf 1744981) (lf 1007715)) (node (lf 88521223397517) (lf 106114751733905) (lf 53332555767837) (lf 141304224555201))) (node (node (node (lf 92919001391241) (lf 3506485) (lf 92919001391241) (lf 92919001391241)) (lf 11476967587) (lf 34638576148511) (lf 13134568226422340206660)) (node (node (lf 7748434236364146507923) (lf 3424613) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617059360931) (lf 12101532530699875680264) (lf 13429788191944845393964)) (node (node (lf 10330573015638421454868) (lf 1736788) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1062946280693907620) (lf 990910679573217476) (lf 1728691)) (node (lf 2080595991) (lf 12148170915) (lf 123709890928845) (lf 3490053))) (node (node (node (lf 95118293082253) (lf 3506497) (lf 95118293082253) (lf 95118293082253)) (lf 55528357437477) (lf 1581121) (lf 108203214782563847118798918)) (node (node (lf 46732801187861) (lf 3359091) (lf 46732801187861) (lf 46732801187861)) (lf 89464347790445215167578120) (lf 5167947789) (lf 139104127393965)) (node (lf 972865490711134356) (lf 11879702695) (lf 5973385241) (lf 1007675)) (node (lf 14966841503) (lf 99517749035156) (lf 1576312652513886238) (lf 3277077)))) (node (node (node (node (lf 2483101701) (lf 3522847) (lf 2483101701) (lf 2483101701)) (lf 87046201075363972919820304) (lf 1107989974220062870) (lf 141302345474257)) (node (node (lf 3288604689) (lf 3457357) (lf 3288604689) (lf 3288604689)) (lf 125905424130181) (lf 6778691653) (lf 15638257833)) (node (node (lf 6641530511650192507012) (lf 3506559) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 10994736874783114616866) (lf 15101206673) (lf 15906513073)) (node (lf 981871590655615122) (lf 97318524526761) (lf 14698569883) (lf 139105000063196))) (node (node (node (lf 22541129293829) (lf 3309867) (lf 22541129293829) (lf 22541129293829)) (lf 123708011454617) (lf 1126002723126591642) (lf 15504023779)) (node (node (lf 1812111379) (lf 3244383) (lf 1812111379) (lf 1812111379)) (lf 56628540153895) (lf 7047012421) (lf 15772442795)) (node (node (lf 100615985488019) (lf 125356405981236) (lf 100615985488019) (lf 100615985488019)) (lf 59926403964965) (lf 51133264076821) (lf 811059)) (node (lf 121506572230797) (lf 1466419) (lf 68725718556749) (lf 3195139))) (node (node (node (lf 1155085) (lf 3424567) (lf 1155085) (lf 1155085)) (lf 12013854883) (lf 4228309039) (lf 13134568226422339960868)) (node (node (lf 46730922074131) (lf 3359079) (lf 46730922074131) (lf 46730922074131)) (lf 819750800968704162) (lf 876635) (lf 139104127639781)) (node (node (lf 88520954929301) (lf 1884262) (lf 88520954929301) (lf 88520954929301)) (lf 1062946280693858444) (lf 990910679573102740) (lf 974903)) (node (lf 6375596055) (lf 12282388627) (lf 123709890863261) (lf 3383707))) (node (node (node (lf 112711552966797) (lf 3227975) (lf 112711552966797) (lf 112711552966797)) (lf 29140078338053) (lf 175926223028256) (lf 128108608413863)) (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (lf 97318121824421) (lf 14027432133) (lf 7449960495)) (node (lf 1269787) (lf 12819226795) (lf 15101272217) (lf 16980599003)) (node (lf 35736342749213) (lf 34638307581975) (lf 123160269373598) (lf 3326231)))) (node (node (node (node (lf 9463472261) (lf 3178789) (lf 9463472261) (lf 9463472261)) (lf 123705863954589) (lf 11585104751532957909018) (lf 9445746397716005191888)) (node (node (lf 9731940489) (lf 3375445) (lf 9731940489) (lf 9731940489)) (lf 125906229436549) (lf 55530505150469) (lf 7449976939)) (node (node (lf 7822230220957885309060) (lf 98967321215016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 102815948431523) (lf 5704933395) (lf 1071986469257216176)) (node (lf 51129505521691) (lf 11879702697) (lf 53332555817045) (lf 1720442135784570974))) (node (node (node (lf 2751537157) (lf 3457325) (lf 2751537157) (lf 2751537157)) (lf 8265006124671624741008) (lf 35738356244527) (lf 15504007331)) (node (node (lf 3422740499) (lf 3375457) (lf 3422740499) (lf 3422740499)) (lf 10847144907794660253730) (lf 5973270537) (lf 68726792478821)) (node (node (lf 819742003801809042) (lf 105565330604086) (lf 819742003801809042) (lf 819742003801809042)) (lf 11068532859376786292772) (lf 12544182333624451366932) (lf 2023651)) (node (lf 990879889489084556) (lf 3557187603) (lf 105180088500219139439820828) (lf 3285391))) (node (node (node (lf 42334217707533) (lf 3359035) (lf 42334217707533) (lf 42334217707533)) (lf 24741763391523) (lf 106115691405471) (lf 1062977070778040484)) (node (node (lf 15944596496389) (lf 3309933) (lf 15944596496389) (lf 15944596496389)) (lf 26940786663461) (lf 1925339) (lf 15906676941)) (node (lf 119307817394327) (lf 4228259887) (lf 999917878626533526) (lf 2023607)) (node (lf 10805829783) (lf 1387137825643986964) (lf 139103053717661) (lf 3211535))) (node (node (node (lf 253969) (lf 3408201) (lf 253969) (lf 253969)) (lf 88255274378863047984037892) (lf 141300197744817) (lf 9076870068535266394278)) (node (node (lf 117108525670547) (lf 3375485) (lf 117108525670547) (lf 117108525670547)) (lf 792726454291169416) (lf 15906480325) (lf 16040943791)) (node (lf 50031738724379) (lf 16040583343) (lf 6376104027) (lf 1135045110511911098)) (node (lf 18143888220177) (lf 11437512780695877238806) (lf 53332555735073) (lf 3490073)))) (node (node (node (node (lf 10000375941) (lf 3326247) (lf 10000375941) (lf 10000375941)) (lf 88521223381137) (lf 105015911211163) (lf 9445746397715736690848)) (node (node (lf 11879456905) (lf 3490133) (lf 11879456905) (lf 11879456905)) (lf 8412526037914533249156) (lf 125907840311429) (lf 7449960491)) (node (node (lf 1252017190694215698) (lf 1376296) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 129205167055019) (lf 14295916691) (lf 1007735)) (node (lf 10477894764999764770828) (lf 11879686313) (lf 51133398294557) (lf 1720439936224313406))) (node (node (node (lf 2751668233) (lf 3375413) (lf 2751668233) (lf 2751668233)) (lf 2886000675) (lf 4362592311) (lf 57731139264581)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (lf 127004935774371) (lf 7046995977) (lf 68726792429613)) (node (node (lf 18143619768329) (lf 123158187999296) (lf 18143619768329) (lf 18143619768329)) (lf 11068532859376786243596) (lf 121510330785941) (lf 2056403)) (node (lf 2214846491) (lf 3959840803) (lf 123709890977949) (lf 3391749))) (node (node (node (lf 9887797112474236461060) (lf 3350935) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 55528357404707) (lf 105015911309471) (lf 1892455)) (node (node (lf 46730922074117) (lf 3285391) (lf 46730922074117) (lf 46730922074117)) (lf 57727112241161) (lf 6241787981) (lf 15906480301)) (node (lf 119307280490633) (lf 4228243495) (lf 1108007568218308758) (lf 8389615707)) (node (lf 12819095707) (lf 1387137825643986964) (lf 9298154428528259072156) (lf 3326223))) (node (node (node (lf 1433745) (lf 3539273) (lf 1433745) (lf 1433745)) (lf 99517413499043) (lf 140750441922720) (lf 9076870067985174806694)) (node (node (lf 117108525703317) (lf 3473789) (lf 117108525703317) (lf 117108525703317)) (lf 1044931881915957384) (lf 15906480269) (lf 17248936173)) (node (lf 102815008792731) (lf 35737416622125) (lf 104576584825608357357961242) (lf 208915598884956)) (node (lf 53328528777233) (lf 100617327796375) (lf 12986944727638820388896) (lf 3244315))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cbe162840892f31d0439a8009017e25e4206837308152cb627984f10f212cae4ba82ec904b23c44124b29851a0f8a593c29307d12c9627c865a96471a2c32b4b2181b62c2258fc2ed08e625d64ba8824963b04cc2064885910a13424dec1f908dd22664de8898963723144114b198c4a191a58bc73f0e6a2c56096855a96271594103814683bb03140ee4b1181ce2c3e2d38b0a961b192c39685369617158c247853a961307ec5814b078512195a582c567160700fc0a64b01825a102a57fc68d0cad2bf6070853695f70ea438e4af982aa0bda57bc2bd08112bd624d865a91530994176488791521ede26887b7110d2bce037834e95e30aac22283f283bb07740c94aef917e1fda576c73d0c62258c3c44aeb92ea1fd23e0c843108a1f043e288fd11922ba63c087270c912b9e1d989a6956f18bc3468ab695cb2b141478ae095c70f0c2064ae185fa195c32c84f7003a12924d8c21b13612b7e096840c95bb1d4415783f295b7298c3be4ad98d1a0be256bc6490e4e1df256ac685055e0b924e2c72b0e4a2712569c429084e1dd40ee818e95a30abc34382e8959f29943c584f514cd277e10389df0ef92b3607083e085470f2c229842a85370a6c00382a2959703042c3818e9593076c3f2c0a3010503b600180ed0f5623cc3f24ac78936151a562c28f09421962561c6f50c6a19d2560c5e90a42155255fc12901052af60f5846e957710fc23649b99372215a55cc99715552ade13e8656920b2414483883e956b25ec47b4ab3872e020a558c1030a9522061d6839901051eb63d6888109a12abe1d983d8955b23d43d74aab8eb61df2554c3b307be265c3be4aa791e223f2532c7910f1a1b2c36d8a64954b02340458472954707842c685ee8f3f03842b383db0e6214da3cec79f0e3e1e72550c76708292a7e392872b0f352a76393872b1537192c54cc96f07b12a5e499826b12992a5647e889b91e2226a549c74f08920fd2548c72b0efd2a3e4048a8d81062a2e0bf845f08552026189880895130ea41804339906a0ce2543c37305fd2a1639e878e95071d5c20549fb830627ea540c6330cad29fe44184d09013117421447c98f92202253ec3c307c929ee0bf81e88f9f1f3c42b841694f30c5c2174a7781fe29d62eb8a738a361522512c455144929c60ea842b085e293e0ec8a4e94df0e3c0414a6d93a20f92535c3b107bd29a63a1854894cf1db4532c76f09b1298e3cd8a6193ae23da52fc2ff048a0c0252ec4530815296e160808294b318945134a57936e14da52ac317068d294e1cb82fe94a326dc1ef4a4f86de020a526c62f0ca9292e13f83e8949309fc1f1480791f6201a523c475148b280c1f04a438daa195a520c5950f1128fe1cf86dd0e3928f627b84f50f1121c646f887094771d6c35f877c947316cc51bc7610efd28d6394877e94671cdc32b4a318e6a10aa50ac33f142a1df2517c8e511fd28b61cd8285060128ae15e83cd081928a61ee8a2792de192a512c4570105288e46488e5113928661608a1908b2288639d840e943f22fc4804a1d86d2286e0ec8082943311642034a178f8a2112405c7cd1015285647f883791ca20da509c3950105231647d88c4942309ec1f14a0f878e0f8a506c5b30f01282e3f487fd91ea1ff2419c8fb1065282607c89fa93bb277444c4a07879203c41f24a058dc61e2a501c95910c520b647a882c94031d043c7498d931a201a4ffc3c5085d27f61e283e293f7147c06349f9867e193441a88c791e2231a4fbc3a90e2927d6331879893e719843cc49c5938a11b24f8c9d7116d27be1e483e493db1d1432c49eb92f620824f4c4490f35279e03d84d10fae279647a888290972794425453d8e8614f432c49e58f9e218423749e38b9615224f0c5c90a91277e4c4847492ff25fc23648bd917e22f247cc5fb11f2277647d88b893b7146c2ad49cb879203e41f249c58f322714482486990d2272c3cd48558f9a21524ecc5a7040217ea4ebc9071209234e46988f1121527563b8874893a718bc346867693a30f244e7c3c7001527360ee80c5026d272e3e689109393242c427c8f1109d271e1578668938b241c43049c387b621263e688489383146c2aa49bf8292210642089bd91f61fca4ddc6b50ef9239e399877f11ce26e648388f6936f227c42349b581e6147c2a449b38b661dfa4d8c22d010526be3e78513135b239c39949ab82160fa2439c067069d1f7e43987bd80f61ef43ef49a98b5a17ea4d3c26307b1269613883d89347093416949a1843a08c4041499f8db20a4c32b499d8756011c17f499b84d60f624ccc3b30f020f6c4cbc95d11f9227e3e4889e932b0ecc1ed4993805a02a24c8c34f0696091c193498b840e262a4c7c98908dd263647d8862931711bc3bf898990c6261e47d88f8930b14943a449838ea2189413382af0c9219a44c0c8c3119f241c467497f87e625f6430897b920e212a4bcc00b05a202fc2064977800a002414e497591e221924b9c1a3034201640ba817312e3000c03d87af11ea1f5a3d9c0030f631ecc3d8496f908a25b647288c892d70ec41ed49698f9a21a24b3c86312cb23ec44c49638b7a173426c496181920fa24afc00309a21ec4477888492bb1f04421495b8ec21df24acc8fb1081089e11382170105255e34782c505fd2556247853292a70abc334872f07e5) (ReplayFast.packedGroup 6 0x218a4b0c25512c130861c1846c9243159c4904c1f8f1a1e443b6876f0dce136260ec4490e9e0ee45498c1507e5306e06d81f9137a21943fa8b049833039402c8491006e09943dc4c1585563052608c03f1821305e1828970982b0a9c5a24c13892214ea608c1490fe225ec5494c0f854e095c17447df8fbe12aa606c6590cae13dc2524b03860e2a82490c0db03f22c0c21a8921070600fc23a8c0b95d60532581c46f10ca1fd4581409580aa142404a4c0984ce0bb2603c119152530163a783f298070ee4155830507e61c7c20a4b5780ce0d12599c73f0a9129fe1e5831704f20af41298737081a1024094845d0106011c1ce82f68723114c554847b07222c240948a7e95530e6c23d4a7f8796101c20587350eaa10a418b82d094630c5c5f084d8920f0ec444a83db11f7256442648f58eea164a479c41f08ee0d2a478c775031a17a42c948ef8aae15643a984ac91db18c43a4481787a6205a475c0f3166523a60c38775054523961da83b70f6522463ba88910855237e0bf845f084d237602180a891670e441d088b291ab1cec51848bf8bc6222c3db87dd0f7618a44d6418987a6147c0918189018d22ce512808302fe109a33ec5870eea19f4452c3d1085d228e3a3854c912b0ec41fa489387620fca33ec775001622441e9842e8cf319e439b867c91230634005481787a2002a13bc7ab0f66205c44286bd04ed223e1a5888d8d9a1362444c7611551217e3b78b568f77217c3dd481f90be207a401c85f10051fbe42f87ee89a322cc268407b916601ea001c8b300051ed646f87b490fb237c46e451991de146240dc8ef10351fae47787ea90df23bc437486b91ea29fa3d7c8f50f5d1f4e47a87d28f9723cc3e547fb91e61fea0e9c86b03a500564358014905721ac415483990d620e2407c8f1101d21e64788878901b23ec40647e391f61f8a3dcc8fb0f71216647d8858812b22fc04a47bf917e1efa43dc8bf10f91f6647287d88f8723943e1483b91ca235240ac8e510f515fe483857e86cb241c1b24243920e090a3eac9070fa902f648380bc8e6723b4399480f91d61cca406c8e90e6515fe451857e8fc722942bf4519912214623f0c8950a311f76449851889db223427647d9911e13b2268c88909a10d9641d83648487205412141d3901e074a3eac80d03a502f63f180bc812b1f8404a407b8fba01ea3e5c7d500f51f1e3ec807a802b1f2c00a47c38f8600523dfc7c700291ee63df801480071ee400147b58f6a000a3ddc7bb00052a3e1e58a8e9643158c59049838d0a260a5abc51d16ad20261e5880894970f1c5254a9387722a4a600c3c71491268e1b689a297130dc45c44acb835a2b2a5ffcb490efd2ff63f6842d885a01ea5fdc11f155b000c55687e8971f16cc5c74bf9876e0ed413487b297ef1cdc32d49e58bce13444f288ac8f5f1ebc0014bf580860bda5f9c48f09912fc615782e897df0c641a34bed9206105c42ec86b10b9215e4838856943b028c50e4beb8c66094a5f4c72f0c912f9e099840a97cb1cbc1ee49ad920e26b21c9c3a50726020a5f1c31708512f863b9842897bf048c29280c697bb03a43d8c17900061ec43ff488389a21bcc44188f511b12f6e2ac87430ced2f663ab813508152f5e50b83da97ab13ec27e834a97a7265c1f04b3d967a1dfa5e8c12d0aad2f3e1e58773063610a25e6c30304aa0d1a5e5c4f109f61c625e4c6d90cb9093e1278748978f14b42994bc5978a01ea105c07b04162f163ea88f310212f0e3a989d297831b64144865c971f039c5c7455d825617b42abc5570e7215725dfc75b0efd1f6e0168164885b237c3ed4427885a1d042134bbd87622b725ddc5850b0e10aa2efc1950bbd2ee638b867707260b3a5dbc3190d65209e41382e4976b2b5441383dc8a5b1cb4296864a9767049c2ac4bb1825a15625d7c01d0cb12e665cc841694b7102c204812914b52eb6096816697570b0420448438eb6210a5d4c11902c52e9e21986eb0f312e962c185810aa92e8e22d845901052e865a887c107b12e7e1d889a6973b0e9c5094b9b808e02a25ccc16f03612e5e3bf8b958e5214ca5c9c01b02c52e46392872316dd2e3e42183da954f04642ac484390862a9c3bf4b8d823217842ac4b8b8c5e18c437d4b898d5a0c8a5c3c28f0cad2e1613c831706892e0e18b825297030ecc1ef4b7f91fa1dea5bec75b0f352dee033821f03751eae47987ab00052de608d814896ef1d6c3bd4b75836a06c42c184fd0bb52dce2ad855d0a4217ba5b8c39b08f9056e04e801902b601225b7c3db16db26dc29a4b6b89fa01c25b4c51b0a992d9e3b085ad0efd222e44584d096cb0f6c5b1c84102852d861e283e896bf0a942084b5d82962bac23a4b5b8c4a1a1456a8b1b0c912d660a6884107b52d5e2e0859294371034205837314352d5629180c696a70f9c3a3854a96a31cac3978781169f23243244b4d8c5618b44af4b4b8b4a14d25a4c7290a692d1e1d883d8968b047408d8970968709ac5354b19891e2c625a0c3dd142f1cc429a4827942e209a59fc781167b2a5429a4b0987420e440414a2f83f617fa50fc77b119328bc46447f98ad22c223fbca1f0fed1fd647887f48f9b1f343fc47d78fae01ea59dc95910ed0f5e1eb8b399082053259bc10b07c92cd6037834c8f8b1f144134b33824e031a598c6e715e5)) (q (ReplayFast.packedGroup 6 0x1eba6b4c10516c1359e4d38263108a1f145684d65874612026b1cc610d7e35864b688ff0ef9357e4cb83d89abb09541714d5b8ac614ec6158d598912279a652c5630b4a1dfc47e88c7113623dc24786891616353c6a185330d7a1adc39887230a2e14b44458ca504da1eea693c0db0b66349c51c4d57870a2d126aac997146d354e1d1848498c31afc6304d5186ea0b3a44cc537113205226a7c48f0d123536323872d0a65352e319899e9a93105c05a8d47882a105c34d81791006222a6a2c0db03f22c126a1c5150b3a34943bf4d4187ca0fac1e483c7052e002a69fc5650b4a34f6693877a9a770f0c1f34d39902a227269bc17303da068269ac87911f934ce5d1847e9a63226c463864f0c8e095439683eb1a5f032429b498b8aca2d2a223c5a51315111622384450f8d34b629283c90e9134ae4c3877e8aff05dc2bf4d298dd61c4a693c8fd113614ea692c8fd113614ca4efc38313bd348e317899e9a43145c29b4d0b99e2342a68fc62718c1347637b871899e703246794d178382073c2fd44398872345c23748d991b21bca68dc355071934661b0835905c9345e0df84169a2b07040a44d1386b2220a688c6270c8d2bc61dc8af099b30ee408e8cd89a1f0a942044d0d910a18a43d94d0b9a12279c0f8844308dd34261c0844108d9341e41687d69a0b1d5431b82cb0ced340e14983e299cb339423d4d01918a259424c826d161933fe1c489e699fb04840a54cfb88921e621c6c07b107a0e32362c6c511af134446b4cf98ffa05e267bc419082a07240bc4cf58a2a14ca679c29307d533c61c4820308e933be0f9811d0295221e44385b699db071c20b4ceb807e132a664c629199133a601d814c99cb21cc5d14c99890a326423f48a999ca1ecc01988a899cf05e420b4ce584ae0a9c1724ce387e630541fa4ce184061f1a66fcc8302953376319865a99b700cc13682ec9907320c1754cd9888e0fd266bc5e10f353356103846e99a71b543c44cd1870a0bb2667c03903ee0532491c6d512453336228844f0fad332e47288849993096c3244b5f88662d7a663c2030299331612a82e4998708042374cc185ca003c1754cbf86b21e6265ec5970bf532ee29a84e50a6d20663d78818995b32b42f34cb98a2a26b265bc1f1087211ba65ac381086e11b2659c6e30f1d32c645685e6995f07c40e78146995b14542bb85348aff14542cb85e30afd32ae28b8aad955a0482654c1c3038a1e6a653cbc5041d1e163b385e50f09329612d86290a5a26b2542ca850cb51406280891e9947068c29d804f1943121c0154c9f8dd619da64ec29107d5326e3b389ac94b3123c52c83de8a0314044a84c9988b6220264bc3b31865310e431846c90fb206c15c450190fa24f42808c4314c932563a6894e98b722042404c439226251c49980e10f4a1e8c4a28c75129530ae28a85970a691e16226879a8a032994621893b078624f448989470f46252c103856508761d9c280892507063234430886310ca219c4eb88071066259446287f5104a21e445e87571642245464a873d0e7e1db43b7878509b2136c62d894d04ce325c615894f0e9a1a143cc879b05da1bb43788039187d30ae1658c2b0d0200fc1764c2b985619ea64bcc3907d206ec010829c98b71d5c64b868b095a15cc62d4c978cae195414184f9187206ea64ac78f0f46252c35a86d50d961b6c4a684d904ce3254290833f122a1d2402786230376192461c8685187718dc4a745018aca081c36e878f0eda1dbc26c8c3b122a036c2d389bd10c6219c4038965117a068c29d85ff009e121c2818500992b036c2b285a718b206842fd8513192705bc2f0859299231db4367878e991f280c1ec4c8d88763082645c43b1379322632588cd1196212444f83dd0e622bf2643c17508311eb619f833700be0c243d687d0990b121423f845b1611320e1528c818232104263fcacd10822c1263eca0308d931ee0708c79932a25644318c77887611ba63ac43b132a081c639ca0308dd316e62d855a98e3098c5234c6f8882110c3e34c6d8c4a1a143244c6981b6169c6348b2098d723343254c698fe6319e4b28b0a98cb081c23a4c638dc21b3c26c4c6184ce192262fc3c305da0bac12a82a507ce10340648c5d8232052262dc1350bde155262cc56501b6169c29a4c5787860f8a62ac0d518a703a44af4c51891e192a627c5330f7631362cb85a31115312e2848505187d21f643e8950989318943354c478d12123c586487d90fa310c5324c4583be079c2c94c438f4a2512620c07b085a20bc400830f02f2106a61fc5e30bca279a61ec039040a0532316c3070c5a090a05ec517023602f260dc38500aa0cfa490c5170a6921f64a88947122624f421a887d01c226544ac8863184211bc492820712961b743d1879090fb24f448989471836249443e89211229306e4a88933127a10d448989471876306c48a4c3b980230e41f283eb03761d041a1878e9873041c07a800a986f308461ac86312b2269a619c0e107b530c634f8c2f80f623843794c2d879203d41f24c2b895200fc5f9c68917e530a634f8c278006300e417830e90fb10d4610886113ae215c4bd843518060ee456e874f0ece2a4c3cc879b0236047443e4c25816a308e0bc8a0b023d21f63b3819518462a842be830902f2200443e86f298470e0c236841710b2) (ReplayFast.packedGroup 6 0x353275dc27107bd3ae603181b09bc316946f08b189d6f147c75a874707cd3ad613d828b00152e5e4b28987172d3a9e56284a11d4e18c4759c5d50b861362758c49d00553abe2a58549090e16546f086469d5b152c2a484f5094d3aae17c801b05fd3aa6143830095ef0f3457b4ea7958a04243a1854c9d4b0b142064e959d2a2cf2732c565076603842d28e649bd30b1433b8409081a078c6f44ea38e9a110437887989d430a3c1804e9f89ee1c726d9c2010b4e36ca508c3c714213a7606d85b316793a6e3b883c50855290e1468a429d33227c47e8b489d2f38dc23d4e958e62399673283de9d2724244c3877a9d231524747c0f900153a3647e8a3a9d170dbc1914e8990922e02743c45308f93a163a78ccd0fae17943cd4db39b6617ea097c3cf174604bc0414e838fee0512740c3b908920fea097c12f081539fe1048469082a08f41a989709cfb1b54567878b0e7a196a73dc2071cb139e606e803502990c36442830d0f8d27862b589e09cef18d437a867e9ceb0ee456e8ab50efd39ce22d85ee9ce30f2c2054e6f879a39b6165840c9cd7012c0b54e6982ce00640b54e678cde12b2732c84712ba227c47e8bfe9beb159c3448df49cc70014004829e9cc30be404f82fc9cbf1d6c2d688f8963b0f3c58e4a21851e09f400544079442101a72ec51b0ad617246bb47e583aa1f9272dc6db0d96136272cc03f0ad20532592c36f06e6094a27fc4ff1649395e1418a0e96932d243bd4e558a6e1cb4323459b8b36178c2fd4d0d8c4e3432207c3a7072a2e8c0418129081d394e09687570ada276a5a7cb4f1475381e2d08e06957f1d5455f4be597ca192a728c16d03ae05a2727c2c505fe05b40b481d7075539362e485490a8e03242438a2707c10d5e1ab85ff0bf6024c0e887c69c970d641aa86689c9303441ed4e4784c21eca722c68b1499390e135864e9a471a2c6914e418bb21b6c3c74327869e0d1436683269c6f089471b4e3f87520be271ec6f50c6a19da639c5c518e538ee1cf8af29c73048c0b14e37842a020a583c62f0db22c1a71ac4f9094931ce2ec84d8827f29843cc413d827a04fc63983da9c670e7c38a4e3184ba37e2717c75d0d761df2716c47510c6261c2d28bbe946b16942b28b6c9317261c4b285a5146a262a715c07f009138a615582a712e1389e0f281369bff0f6c6ff877e9c4b0e8c36c86550cae1c7414a8e2389de1292710c5110e3927c63cd89f10bf5387e35b825b12bd38763cc89c907f1386e08589e29c3303240a64e17819e037c3d74e159ad60fda709c2d712061dfa708c2af087e1d3c3ad83b111260b5c4268903122225643be877f0f322df46da89a709d21bb4707c5770d890b5e1d889691092215416b846c9c1b261c4114e0b8c5e18cc1694e098b32381e3af877e9c0b1dfc3be84e90b32221216bc3f305ae0f62701c68904d6123c54e8ca49ba30e246e84b6396c60f82700c0d903f22ce659c83e09bff03242ca85489bfb0f841ec8dfb81ba23926fcc7d70f8e1ebc47280cd07b52fa65f483d89bab089410a8ba31ba937de393877a96db03845b6890311fa212444d8bd696db0384548877f18661ca45b64df5891e32226f9c595177d3586135864f153a35826f8c4410886279a5fcc3e117f20f6a47cc8f90efd37be4eb8b7c9bdb11bc575814a9bd7006401282fc935307ec4d44de986ee11826f3c6b7155534e669c84cc9bcb134c26a86370eee1d226d9cdb31171378e08282931b3d378646487829bbf16b45df4ddd955610fc4c74ddb890e191a6ecc3cd0eaa0b2c2084dd78c4a358a322c733135a212444b88f707be14e432287809bab2c2423e4db98f1e1cf432b46e18c66196432b86e1094936de2ad855503ca02fc09b4b739b6e33523e8c5570ab62dcc3a381e717b11f2e6dc865480bf1f2c3e8805e9ba7154c33d49dd93ba14ca6e6c7631b99374610484749b9f146c2a34dcd8eca279a6e5c6350e913726081854b1b8f00740b44dc58b8215226e1c7650f2d3706396864c98ff038463f4dbf8e3a1c4c1b586fa9b7b03643fc4c6d84d631b26ddc7310e46338a62ac5970b4631526dcc029094936de50183da9b6b0ec44cd4db392ca14d26d8c3e11a6721043fc4117936e2c2a089c113000a045a509cdb11a662e8c10a8a1308f936c611283a7090936be3b6878a9b5b03844834dab8c8e288e5118532991303846444da9935a20fa6d3c2f905fa027c0244da58daa1e2c567873d0ca9368e56e897d08e5368614082950015367e1f38b531b2b0f241e38d949b3b04646cdc5e111dd2cae59584749b331d1c2a44d978d22290a6cac4a1001510f621e8d9383ea11ba6c8c3f707e61ed40e687ed023d363e4db83da9817123c3448b0b1446193a007c0dd148e11d40078c0a95670db45594d8d84ea0f725f1c3d117c5362e1e98183085536263a780e71b112ace126832287570eac5594d89887e241a6c3c3b1087e0fd26c2c28513f9360e1428c568f3f25644b2879e9b0300940884d7f8786102252ec3cb14b932261358c890e5e1cb43e9ca5707b901860d081a3039201843e987d6991309ac6444d7d83ae04da6bdc5710e8e35e62e580ff0a9135de2a385491aeb009c2534d738066035c0a64d718e561e6255fcba30812102c1668abe9a3f1ae468f4d6f8642094a6b6c3cd079e002a6b5c3bb077a))) (q (q (ReplayFast.packedGroup 6 0xa141f5494387723da24a0c56d138124e662b8d8114f924de3ab89c0926302b41fb492d870e279a495c1051b3d24a61d8843f18092476348828d1c7d246e55d8989155524661de811b07ed245e1358a9918d9237e152897e914b3b0c7738082884711b44c48a3a873b0f445248c7d12650d0e18b8343114a0e7446f8928873b229418b8343073a22cc48e439d914a0c5c1a1892b125a28742118279073a0d340bf8f74884724ac1a18317114a108c4968a1d06f610cc48d891907261b7c0bf834d036209fc064891708da24be501896a925b0c5c48e492b914a0c5c1a1842702fe24a61c9891c88470c5c7bf84231ee6109a48ec6df0695108e45283170686108c36f834c884728741bd843305aa22947bc8939000e29e418b8343125a095413f8949084606dc0d885950b9e032448e892b125225044a1893707622ed2495cc431262249c4958ad5125d310e7b38c4295ab2b5463388229ee705fc1c948a5800e29e418b834309b222940bf8f73000e29e444643f9913e20a21f8c3f90e4a0fc27c5cc7d000e29e418b8343125a0f44524892e9f0321144ae896d11fa2b5a63ecf8106860c5c0038a791292223c3b9837b072613640bf86df084e0d342198a1d04aa06c4064894518fa0f827c4c31711be0e4c7bfc317000e29e47bf4f878eaa3e1616584089f0724243cc4f81800e29e418b88b31eff0d0c4474f7d9082051a7bdc8fd0e5e231c3244f7992921dc44a84f7589f606da5c6c97b13ae361c5c1cb8d0f352c9606a87ae94630384489487d90fa31ba1a1c00714f201bc1a18a3094df0afc5c1439d970a0e745374af586960d1435a82550c9124b6140892d069925261e88317085210bc0ef8343000e29e449f4939862e001c53c89391462109c037817f127f0e4c44746e585021b9457a4939964a0d0c50e893903be0e4a49cc317000e29e40db88a50baa1362496c6d11ee924764a4891d125a24e47b7893e964b0d0c18b800714f2223a1a1c317000e29e41e8806f00ce13645128639114a1dcc0ef8a8f08c62c941bb83430d653dde37386d309b1223e1a586df111d3dd637284d89ee70e4c1a54f7181b207e45234f6f88da280c6da4f6d8f1613ec3c64a0194020fa27b5c1b5037202640394f69889230127b3c959130e2a441ed4f65878a0f927b1c0e311c93d86079851f0ada049c2a488ef0b0217bc03e81db009605926d8c0d91b6129e60c38775102e29e27afc0e10a69340606f8d009ebb033c4904f5b88aa109a710cb690ca2126c71044f38e3613cc38a4f59852626aa7abc26f11c93a364ae8e8c9eab169429d4f5387663aea7a8c7a51dc53d3e14183e89e9b01ac1a74f4b8f360d8c3cb4f49840a00e40a54f4780f623827a2c77308aa0c7c21447cf82de1f3a7a1c6bf1e83123c6a64f3f92ca261c5a44b4192ca2d0279ec65b09ea129279cc6bf04e23ce2452c77311492dde35f8b769e771b2432b4f398ec22e044cb87809e6f1dd40c3842a97c31aa45f04f358d961e2a5d9c52317653cce05681209e6310b43f681209bdf33546f788609e5f21246fe4f2d8d7a16a43c14f2b8eb6379c555877f0d7a16644f34f2992b2261c1f083d91bf63b22793cec30812094c1b784609e4b03f41f24bc584d209643d9420d978a0832791ca9f15b92e0e1e8863704f22e0a759ceb30a9130263448c089b0f1d3c6c34f219142233429b89610c95327e1528c9e9e3f1b7c4464f1d83ce17ba78dc31b0d9a1bd43594f19830e23d278bc04702c502f606780bc93c3146c4f04d6f8c7235ba77dc7571df5393e3478e4e9acf0ec46b34de18d0637824a9c75112a53b963a18ee4960f1a2c58346e1800e1b8271dc2d50a0102560ff809494630f44518441b877e106a6a1c6df1c751dae3af8d428aff1dac2bf462d877e18b205ec3bd017925e6002897897df1b445f7418d8eea0632777c39d1ddd3bae39d8eea96331a0c58c4e818e9e3a0258ac75716292c8e3178b229adf0f446b748f18a4623c2475c52311d529c603e8a709af315c46bc4b1d8eae2c72769c7571da5391636a8e4492471b744914f158f4a307a0c4c0f303112fbe1408bee88371d84183841a9e271cd439b836f06ee1aca21bc46d08ea10dc788c2090f8d3c3e12682d09e1b20ac1724f0b82020a2c1f34eff9dfe059a784c31b085d39d6369878a9097212c44944358ec210d473a4f07932e1e0a782c5bb0b8e1362781c49304ea192a780c16702d23bfe04e804a9af31ce46bc4e8b8a36251a448c6250d061922191c455085e091c191418d831a0f4c004800509ae2244745842e9dfb03dc48a4efb808612b4769800a9df3244442e8aa097eb0e9c5fa4ef78212002a77ac85715413bce070848f0a6d3bc622983cb08113bbe1438bf49ddb3aac17c82790015343e1e58d0e9dd71d1c1ff855e9dd32e8c5ec80829dcf0f2c160845d08113b962a38549004e02fc0054d399a7214ca771c5d90f213b863a385549dbf0e9c02183009dbb036c5874edb8c6e0afc33b4c498d06312276cc4a70a993b5e2f089f09dab077c2304d2b9a562422769c5230266157a768c6830c4a3142767c509041217fa766c18303713b2e01488a29d93379c70249ed803200744f683e69d8f14242664ec58916124c4af4ec3881a078c2044ec19546157a75fc75b0f2d3af62bd84169a9b1e0447e889b118e) (ReplayFast.packedGroup 6 0x1c941ee8847108a2bbc3e2896d187a05240a682ed05d231840e08d1a8b17162c3a4484187ae0f5454b84ff0a4e0da44a2872512a21eb47b185c901b2252c42087f891571c843928547115615225b2c7251087210c1ec49a18c6a1dcc78d48ab8192121c51443d78e9a253c455893d18b20f5c2ca8d550e4a2b9c1ec892504aa3dd21ebc4ff0a4e3a2c3a7893b0e9a253c1b4894502720f54392874b007e0f5c4a5856b1b9e152425080c90f5233f40f5822904622d940878119079e26845d182cd08210f5e3a6894f0d1613fc2b48c590be200fc455893d0e9a253c317874f12760da44a287250e960f5c1d186d91a1e195432b81eb09420a045ac800b019203641e78133122a34cc1128e209a6711e420543d78ad2316401f88ab127a1d344a7862f09fe0b541ea871f0e4a249413183d9108e257443d88fd146e38bc3be85a90b32381435a888b10de195432b84ab090e128414c84c5047217dc5ac83d7019a1eea687c63d0e3e1c9419486d90caa195c25082550502002c1ec883f12ba215c47e8a3716ce1df42d48599122a1b1407b869b036a05bc20c4b3b96760f6262cc4ff0a4e1c944a88c590b923d8c4a580d91a660f6a62cc74d129e0da44a284ff0f4a391466989bf8936299a455c74d129e18bc27f85271d161d3c49d8369128a1c7c392874b08a60f2c3a487710ee61dd44a884d9137e16542ea88aa937f126c31787250a8e15342b0856b0192252c01f8c59122a042407b800b0dca3764492811904c626fc1ec4c598e4a07ec5ac4afd8a423c624e1cdd3081913fe1b487230e4a25144a380e113862544687894b0aca13fc492826307ba211c44f8f5f0b2a1eb63d28a6489ff1eb44a389c312a21d344a783d515fa095454b862f0dc6196c1a7802309fe129257ec369128a251c4e189511a1e252c2b280e10e9e24ec09c87230e4a1d2c1ee8847113e31647af8afd122a16542438d9b129a1b8c5428cb3052a0a043a08771001638ec09982251435366e6fa89469a1f270c4a88369128a1e9c6cd8d0f1249366e07087251ce11eb64a389c312a203841b489450e4a1eb44a58d9b124a39c613183dd138625443a6894f0e46211c44f8df5129a159c7c84d9b8f4e343e60f85cd0b7a13645f0c76d1ce91eb64a38369128a2f8449e87ad1a170e8c49247ad8aca0dec4e1895101c21d344a78369128a1c8c1318ae71722211c42285950b46169c2cb8aef113e20dc61e8afd090e1eb4722894c8f5b12643d686b51a1d2f864a3856513862544070874f12760da44a287230e4a114c1e58d0b179e2f84492826307ba211c44f8f5f0b2a343e3d287909a171d3c49d8369128a251c4e1895101c21c8c3a58d0b122a316445087cd0ff1342e22983cb0ee210a4151817f16122acc7784a0b816a05e4505812099fb1a2c30d86210bda17a428584d90d921bd4440871493873e643a6894f0c5e1c94619895d11fa2aac35a8723108e227c2b38afd090e19542dbc68b129d0da63a7874d0e461c941b4894f0b6e251c0708c33107e211c4ae89d715de227c43288fd1a1233c45558bbf0d6a13a42ce8d0b1bce1aec34b894d124a1a2c4e1856115fa121c01f8b050cba05240f8829505021f1c00587eb015604824e1c94d0e9e24ec3a589c3052a0a0400583cf0266102c219879d0a46366a4e1c74d129e2c8c4a645b799fa252c1b4871f0e4a16dc2ca85cb11571dfc48a890301b2270a2dbccfd129615ac28d83691156257447e85b7177d22ae39288ab07b516de67e894b0ad6146c1b48aab09d200fc2db88ab819215222dbc72507b62574432884715de1d3c49d874b0b6e31e42378143127a10cc08c8e708b6f25744328cf11a1221143e2883f13ae215c67e894b0ad6149c3a7893b07aa1d344a7874b03e207e43de89151156238c2db8575099e15dc2bd8f93152e1bcc3ce8433087611a449e8d0f05c53e4e28d871f0e4a1d2c3178dcf0a92128424d80f7001613641e682cb0e9210243b98433082e24f21b4c36912a13e3e35a8ad488c322844248c3286df397427b879086d33e3c67e846705aa1d3c3a683d50e96252c4a7893b1f263e5c4a38e8b13c2151c1b483cf02662c7447789db08160b3433885ed13aa11821b4c02700160f3431b82cb0e921024761876d0ede1dc423084d91e4e0dbc1b484f7093613e41a5829a9f2f1c8c3928c33108e227c7cb84870ace2bf27cbcf971f3337d44a64f978e9a3e56722894e9f271d344a78cfd12961c8c39285610ad6251c6fa894d1866211c44f8f9195fa121c7224f8f9f1e25442ca85c9128e03842b38b909f1f252c67ec56919f93e362a48f7f804e35b267eccfd04c609ac12a874d129e24944a68f758db22c8a7b9c71f11f21dfc3ca898e9ed3081c38f872518f210ec63b80cd10c2219c42b88bd082e17ec2be87b50bca20040bc4cfd840e33f43928c8f08e90f5e392803301ba0f5a420c84107b93d8e4a389150bae254226fc5fb09be17f267ec389040e1d3c39283d9108e2574577886519aa110c63787eb1cb200fc0668cfc9e9b1dc43c74f25879610326c0c0cd01ba1eea495c56d1255319e26f89e686470c8c2154c439ec60f8261ac51f001527164e28c3508d9301613183e0976b1d5c2044b018eae2c0256ac5d10f2129e61e28f2494930a4c5b049c184121ef24c4c2af07e125fe1438f4c9293)) (q (ReplayFast.packedGroup 6 0x37ac50e816286d701147348169143a009417b419785420f543928913123e21042b7836b12a2065c4a68a9716ca0f642ca884512da2e444a3851b0d1222aa0cbc945123e21041b589510e9a253c78e81968c3311b45af82e2832f2d9439283d912ba23f455584e90d6a219441f89d710ae16543a6894f0542244c096856f0d1618bc38f8657149a00a46b68197128e12945c7859d0a1613e448a82230c321784564846d0f3a344e34b8d12959310cc21d8dd9127a002c0778ecc832f16543a6894f0542244c38f87250e96146c2a485b901fe24f448a843b18ee065c20b436b87aa1c941b5894d152e0f64422896d1592251c5c8c7211f352b263448ebc86d70a84489856f0e9a253c3a5862f137e1e8c36a8e450d162c8c01484a50b9a142c38e86210c2e1c4c1b58ac8937f172473889bf1b9d21064a2891f0542244c4a5884112a23d842b0856d128e16945c84f618542244c1ea8f61152e2d942d289471d162b3a7b0cf61128e16942b18b9196ca2efc5c88f73120603540fa820912d22f1468487c69ec31d344a782a11226146c5678b651e3b09541318b231c471b644924acf8b2a16b42a48a9b81fe2452420c945123e0a8448983d50e421c9454d8acf129a2a5c1ec884512da3e743bc894b0e9a253c390874b10812a6e4a2891f0542244c1ea87210e4a3d842b689471c46253454b8a9a9c471d344a7874b0daa18bc722868b1c46195c33d8029059612940058be709a63c747694f618542244c096874d129e247c1ea87250e961f44711894d152e2a647cc4e238542244c096874d129e1c943a586d50c5e3914345865704aa00a41ec8d6d12ba102c206886508660b2c339846d00160dec7b08e230e2d2106344864b090e123c4a38e8b1b9e152c4208f63019224f41008c78959f1d344a786d5159e39127cec56d128e3e6e3448c509f331c843a586890c96121c24789471d16373c2a587870b82174c08184d91ada372a692cd25177d2a6e247868915353e5e09684ad0fa12f9e6b68be700153bde07b8ef69417071c50546cf8d9e196a7c9c2c51d5635b27c8c96f0c993e3671386589eeb35b43a44f69836a06e40eb8099046d3d7e29187489de715ac7138dce9d7b172428d856b115539c62e4851b0ad61d247c68dce9c9b140c38c4e2789361362710cf7d07b937a63198748893b002c2ea849c9bab1e347b685c109b1374e7c083d89b3716f426c4d758baa126c2a64d1b9baa3212687c1cd029533f612282ce991f159c7794c758232276a62cce270aa92b663a186b50cad29d63588252914f23f44dd47ab836206ec2c381928af72a8c2ac449d821212742a743d794422b621b7c26104ed0da614382fb003a00642a742a18e9e24ec3a6894f06d2247c16281390e461c9458e836f129a0a842b383d685431d3c49d874d129e0da448f82c5054204e42bd8b1d06de253439289471d1615ac62c87ab128a29d448188491d76229a3d5c57b128e3a2c2b58c590e9e24ec3a6894f06d2247c16282a112a204e458e836f129a17c438f872507b620fc4ae87ab10ae219447e893d19162efc5558de7087613a475e888698b3032406c89e312291eae3a7893b079625443a6894f058a1d2c41f895d13ae23f45df8aab0b2a1ad42a38c3d0b7225342538a3b09de1a3c4928a6f073e002c38b81330dd6156420885e108661e722bdc2a112a2252c3d5893d0af625143a7893b0e9a253c1b4891f058a2c7409c8a751206212462c89250e4a26941b7894c98b30b1458e839b0d1e3bb253ac74f12761d344a782c5163a25441b7894d1476229e34783a91dda24922bdc3690e3e1c941038c75087631dc06e80cd10c2218c42b8959130e105420b83d9177e2aac11e869b065e15ec13b47ab8e9e24ec3a6894f06d2247c162894b0e4a1d2c1e58ef108122514452843319aa218c4ac83d904aa1a3c73045b98c5e126c3a484ff8ee6137e3ba84d885431c8c1508369123e1d344a7874f1276159c09c82c5163a0dbc4a68ef3114221243928c3286df1a3427f42a18e9e24ec3a6894f06d2247c16287210e96251c74582a10ad617242a38c3d163a002c1e686370e921db43b7877109b2126c4a6836f0f4e37a4793868104aa3932150c74b0e9a1d3c3bc8e8b1276253c1b4891f02720f544a58a750b7224f426f8945058a2c7434783a909fe0be47768eab05420f3431b89c289bf15a438f8725040e10ec26f8c748b731d3c49d874d129e0da448f82c5163a1c943a583cb0ee23bc445284090e922514219862f0c6e081c4a6800b1dde24941388c8f08dd137e63b80dd01b20334430886310ce215c4ac88bd082a105c557823d1ed21eac3da857b114e20042dc81790bca137a53ac94b0e961d343a789471d1624ec4a78369123e0b14572893d0e9e24ec3a6894f06d2247c162894714ea04e463a89450d1e1e941d489571d56012404e8484987b151c013854895cb0f2c3b887490c5e18d431b8a3d0a8e1524013800b094e04cc26985591e3a104253ac0c901b229d448a484187961dc43a4862f0c6a210451ec5c10ba61362420c5470a9228f46ba44ff8c5e28845728da688c3028405382fe87af1184779436986d2165442083d707aa2a5c5b2436987ae253427f83690a4e3a2c344884107aa2a5c3908725115615842b5894b187a03242a68487153530f6344803f0e42) (ReplayFast.packedGroup 6 0x1d6c3bf8901117a3b3c701894d0c5e04b4020806300161cfc3e840b18eb616943bf8903109223dc4eb83d907c202c41da80e90f5e1ecc3eb8c6f0bca2df2031c12d0eaa1d2454685230016087c16582531bb2107c5ba40418eb616943bf88fd1136240c4248969001a328449e804104aa0a541ec892511ca0e0c637846c808318bc2b08063008132863ad85a50efe240c424896911ee215c1d9843b18ee2abc4ca846d09ff0354564404189fe0102031c06d093e00ac32d816109f606ea020c7550e922a34289804100c63284299429b9266251448f894b0ada251c14d83af1ada0f2c49e89f9122a08040738c7893f3251421d89330ece27e412a802107b220fc4ae885710ca105c237816f03d606c24fcc945126633b454b826313f22492676c43b155e31f441f895d124a215c432806b154211b4181837b068931f65578a0319192a362a88a8c96cb06ec01585d9094515463aa82cd08ba104214dc933128a247c2b68947129604b43aa829b0156148c063816f0aa224f43b881830e9224543178b548aa31d9c1d9843b082e216c42b885912ba218448483d91a1211bc3c28bc51e210a6e48f812d0eaa0a6c2a889679cda002a2a8c933129615b44a38551124a259c48a89f916ab24cc073894d152e2d945884967926615b42a88925128e04b4035896713f31b8c59149679266253454b848f16a915464a2894b0ada251c1c1826318fa25141c1856d128e04b43aa8967129a1a242478551192a22ac4fc8c41037527e6027806d09b21dbc3a4878f0c461ad44fc4c958e7e14845ccce5b0f1d15462b0859518e618d445586f50a26154433f8533054a3c3445049678daa2c8a14dc933128a247c4a5856d128e04b44b3800b00522e64722829a98fb245410080e7148d310610f8a1a9733008412a894b052a25342478b55122a2c440738b65914221241f04b558eaa15845aa81bb16f6286a5aac59518e61db431a88ab0a2614cc4508f1b10922abc49e496784aa1d542b086370596376421986a1124a0e0c23689c510c61bac4ac867f155e15444ea893c8d430954140894d0d4224541008b1112ce11ba350c48f0d122a741948239032a31f449e83b3155e20fc423884512ba215c4eb889f12da219420b843915421e6c623864b1a1211bc2be80af0d4208246204ab18a4604cc0638aa31da526fe6768d488f2b0f9c1458eac8e3f081c38f85650b4a111c3ca88f88af70f3c29181330af6031a173ca1107ca0b9c1f148ab8eda372a3e9c63716c91f460c180c68ce704b42b68dc9001514360738db2881f009c32c406980d206ea186c0fb0082087c0b242a1858a101a0cbc4a11561005e00b8c94813f0b142074017802e25441508913032e1c8c38f87250e961d3c49d812d1f4226fc49e809f0ac215b42b789471296169451b8b3d11ee23f406488571136058c455894d061a10cc5d18417008205bc6b6840d05962d54005430d8c5e1d2c4df840b0d161f4204fc74b032e0a84489874f127604b44df830d1f5205ac7348ba3013e02846b6840d0596002c2918b150ce619bc38d42e7804a002a00bc30d0542244c0cb87230e4a1d2c3a7893b025a26fc642850d124a253413882e70ac215bc2b6894b128e123c00b8ba31ce61f4a173c2710e96065c15089130e9e24ec7d0893d025a26fc39087251f5205ac734816708662e8c01680471ada032448f840d07be0a9441f88450d12215c3e2896d0c922a8419682e6937f08ac5d18b991f5114363a581970542244c3a7893b137e149c18686d51c8a1a2c59180291ada129455f850d075a1c72739c0c902c6027c24249bf8c5e04b44a38e8b1ce215b43b78fa90ab226fc739430d861a32525ccc22b0432055c04182cd080d28e66b68f8500151e9e27a85da88f3128414a865a861b0a8448981970e461c943a5874f127604b47d0893d08f215bc11787a71f52059c0b58e6912a210cc5d180c91ada0214023840d123e0b2c00580f301de251c48a8a390b6623dc48188fd10ae212444d8aa1170214e411e826909120c3223cc74b032e0a84489874f12763e8449e812d0e461c7c392894b08f215842b689471f5625442d28bbf167a23dc47e80c901ce215c44d8915115608844a681630c5e1a2c3e88abf0816025c2198b988fa31f446b64fab8f4a065a5c8c5210a46002c631804102c6009c012865a802f253415089130e9e24ec096819707aa1d2c20584071ada0b1448f8a971722232c44f88ab1622005c5c9c22112291f4639185330a6a121c0648b930cb1005e2ca85a7122a03ec0dd801702c511e63a581970542244c3a7893b025a1f447d4845b08f239a46b6840d0ce20b2c00585230ab2162c2f74fa98816101c6b682cd1cd23e9e115821901053e962a58fa3803a3ab27d0c12d14b938ce3478e329e3f3c7c4924f9f8dae1b2426c4f9d98e624527cdc16702da04ac02380829f33148c0054f75843e058c7b9c0fb01de002a186c71f0e4a105c20a817502ee05cc3d9830c9ec30eac4ab4f1d881a101c1b58d6c9d7b1c4c053c0a70e2939c64a38e8b1ce215b43a4854b020635b273fc5a5128e3a2c2b68ace9ce3251c74584a11ee92d96165867a96bf23b47134ac983ea39fa0cbc1970e9e24ea455c723091e158c299419785421d2c0cb89130e9a253c1628841825a10346b6868f008a0b14203840d1f26)))) (q (q (q (ReplayFast.packedGroup 6 0x96413488e5164a0f6a18cc3cb073a15447e4800a8537251c48f89331f2e253c18c89150536032407d80ef1ada002c7c384330d4224947c4893d0ece0ecc63c899509fe07d4104883f12ba244442b88650f3210546848c308d43098c5228c208633251c499820101ce2a3463c8925127a1dc44a38cb316a90a6e4a3891f12663e5c4a7875500823c3c49e876708760ecc14d84ff124a2444096857b0f363f2c2f085590e861d1c29089f90ac6002c35082cb1eee094c3c7831918e53f2e39f876d0ede156455185ef042631cc0da47db905625a43ed4fc980d60c340418fc382fe3f0a724cfbf1887310c1db8e489f7f34247d6846f1f5e11d27dac5ad1ecd3ece312868518c13ec611c830e9f2f197c7c1c0410eae3e5a787c041079639ce3ab812d02d239b60b3809d143532f64a38ca194ee2452620c4ad13b51f6e1c182631f6618640f587da849b0f2c12644ff876625a4424885d09fe11ba5ebc5e319792ac607385a708de269c431450d901e216a020c041129512ce237846d011e0dfc1064153843e2ac2020c4b30786054c73984b302a601042864ae39a920f9a286c4ad07861d5c5158d490a1a39b2259c4b312892ac61098082896712cc650421f808e087c0b1450d879e2ac2259c12d0eae010425681530ac22b8c25987470796157c2f08933122a24f421d850c896701040a98ae30966057c064812d0eae12b42b0840b081a10cc15282bd1266253c48a82010b4e14342f0855f1da6144c0058535004a225c450889b119e275c4b4880b117611c40d185ff1d9e0dec2718c7106021a0462047938a261ca466b855e896701040a98ae3025a1d5c256856109661d1c1e783cd0796157c2f08bd70b4e2452259c04102a62b8c0968757095a1584205840d156210cc15282bd1266253c0058915008a08042d380e702c6286c042850d0bc2157c2898535112e228444d88cf13ae202c45d81a30bfe138c63887270f263104259866c98e31e6475186ed187d310639387930cd114362d3820113e21ca42864ae3825a2b8c07780fb1ada1d5c20682bd00152b8e0968757095a2b8c1d78747079e0f341e5855f0bc2253c005893d008a1d9c21d81631eea1e6c0f5821312222424041896910ba23141608471082a0dec17f82f70d221a0412a8287129a2494312832d0c912f5e005893d008a1d9c21d816303d627c2571c12d0eae10346388ab1057a058c511c04500150d0e312848f1446192a0a9c3430eae0f0c1f283e302a62b8c1228fb0868725141a1894a979b18ac376880d1f05285e2d98a16972336a45574343926601041a18b90976f1b641c9834e972332845a5c561129e247c4a8875b0b4a2efc47b890311fa24044eb8969113622f47518d931d9e02c43eb87c704b209a45e28b250a2e2d2a1a1c91f00820d0c6508561122a08042d380e718f224f43b889a710c611d42378383086624941e58757025a2f8c7da49a792b225945eb47ab87062e421b6c36d1e1d0d0e0208343127a1eac14d89248f5724f41d9843b0ece15842b68947095a04b43ab89a70f321e6c37585e10dba157c76987430e8e144c6208c950b2a31cc5b780c90f561cfc5db47ab8e8e1eac4e2c06b0015269e1d9843b122225a4424885d08da0f64550837b0dba2f321a1c56d128e253c096875707961dc45458343124a0e0c1318fbf0866117461089c50106218443186f1010a275c4ac89a707c20ed41db8a9f01d23f1e3d785e50fad3efe3b883cb1f7d0d0e3ab812d07961dc41a1880905a210327e2c46d08de0e241064fc3842606c27e0c6d50f1d32d63b383b318ee32d421c820d0876023c2364fbf9f763ed2126c24d1f693ef639a8f849f771dc42158429030e0c8472084d89f731b8c66e424d882209342144fb78b8a06d23d5cfb70f56104404082d09f6f1eac0ef81b09f6b1044214836d05a13ece1c184749f63352453e4d079a0e0c3a7d7c38918dd3eb60f781fd0f8d310e5e28c4298a70ed41db8c529b27110c6c94f4d8dce3d32621cc4307b132ce7c58cb29f57169c4b28b0f178e034c072825b0f653ea63e38c6f070211ca7c5ce4509ea3c327c2c6dd0f1d13fe557899508da09a427f4f258bde157a62ac48f118a25941358c549cdf1d547374ac9959211b2036c5d900da06ea62ac64b178e311c313862918a92f1e24788c512ca2f1c5854f1183ea17ea786ce450daa12940148b229ce704940a98e6d9d6a0f9a020c0411c070f0c3aa812d15c60b2c6e5cd4907c936ce03e81d902c6006c0254d4981e204040054ced8ee21e2a650c56d128d2106464864e808301041628755108131f63cc8975910634244ba8d188f2f3d2c441879698e3055c6204b9188da218443189d712b22a7c4d349fb8a3a3c620aec2630d1205724b3c3cb024a27ea0aecd630d7e1cbc6e940418eaa1584096856d1266252c4a2891f128e0104064815d12ce245410085a716aa31e450b862f127a25441e585511e4a1dc420582cb0e92117c5c8808292cf1d5407780fb1ada259a5bac925151b0e0c6384a1781ce1d6c5c7873116790a6e1318c7c808324cc4a2891f129615b44a38561053625442d2875b0efe240c47e890112d2226c45e8d091d9e02c412a826304d22494650893d00c60f2c020891480c72e3c0738a168083252c2b6894712a2380c7c58561129615b44a389510b4a) (ReplayFast.packedGroup 6 0xa4400545f78bc210fc2fb894e9303189434282af15ba26241de8119023e155c3f484a91ad619ac4c08ae48bef2b4425682551dc10b6e4a68041128e03f409c8aa7129e1d4c21f83d50ac61a2424782db109a213c46280eb121616543cd8a050ece24f216dc48f0d12158c4a78753087e0f542fb89111212243c4b488c501d621ec2ca8a05127a250c6108a9305b6249408c84a91f0a1cfc2ad4a05992a3f322fbc48f0d12158c4a7843f0f362a7c3ce87270e521d9c3b183f3127a0aac1e28a051e4224944b4838308e61bcc2fb88e2954f10fc79188c3154d2b961368f86954f1a141ea843f0ac62b4458c82550d6a0fa450083af0b2a2b74075884c90d310fc07e836510d2178446b893d154e1d4c7e58925184221844bd8a93124604641f4855905060a5c7cc4aa781fa10fc4a78ae512f621846108925164e12b45dc4869887e21a44a78f2310c22a9a572c2af15ba26244a183af023224f43e8c3e90fa23c2a434c0fd11ae3f2c49e89250ece21a46104aa781fa368c2364923875e1d1c55383f491af03f455883c50a5b3c2c1f444ff923e13fc787843f128e14b4499470585ae2b9227fc91f09fe158c4a344ff9e1e1c144a3843f008213fc4914705928e10fc27f87048d8f235c3634ee187d22ee639d8ee0956303bc5dc43658ada0d924bec97d12850d961b2894a93830e240fe847286cb25141b2891e931f039c4b545f783ea27021b2c5f700820d944a3893b12a224542d3843f040213064c78bbe86cb17dc48a8ab11e1e08044a385a7087e158409c8cc310c2218c432886712ca231441288bd0b3627642ff8ecf0bca141425c89251e3635044a686891f56353c3e388850d2e1a6c1c082ab06c912e64b289470b4e0e0c60c84b9129a1a241338bc68973251c36a8fcf169612e42608b230a66095428b8e2905c53f3e36a8cc1129e2c8c12a8283052e002c17280ab1c513c6e6008d4895633c3c21f8561128e24cc48a820115613c3e020893a9c27175c59b83eb19221d041e388a300523e1414e45f78ada17da648cfc119221cfc3b78cb39c4e153263ec7711f09315601184a6989f0e0c21145f79296247c2fb894497730f4c62745f780823c3c02085f701fa0fac2b08bb907c9313e09387d0977309544a389d1052e0a444a68ad1161b31f449245f78bee2512502c7711f0a31cc31a8f1a8bef251c5028561008224cc49d84ff0a5b25443ad85a51c2513fe3a984fe85b7132426182db0bee11ca27fc933008224ec1d88c37124a04e427f894d152e1a242478c55109a22e444a8893054e2ee44238845113e25b4586864b0a5a03540748627189d2ee65578b43127a035407487710f6a3e143f685951a2e047a27fc93b076230dc492862f0dc632cc3ac87710ede1db449e84d909fe24443cc868b1c8a2c8c37584ef17713ede1e987d08fcf076423140eb891e25945e38b0b0a66096c13685170f6a1f9c0754bb985022ee2502ca05128d2d2e343894e940b010449d89230e0a2d2c4994923952e2b444a747058c7a24cc4a783b1177a21344bd884f10b221844858c21124a28144918fc10bb231cc38286310cae195414a84a4940b1d643b8876f0eda1e6c49e84d918ee136c1048c708e0b1b545028fc10e0a31cc31886b306060c6c6a8caa1127919ee0c38fb68ceb19ec33a82451aa13f361e28fc907d2188c12a864a9f972c9c3a08cb29f930f144ea4cc1919e25ec21f82af15ba3c8c4c4895307760ef40e786f1023e1fa43f68cc10f5d3f1e3718cec96cb01ac5b24c7d8d12123c1c1826708da218443189d7118a2f1c68f864b0b46165c3938c7c9f2f0e740054f89806e0b6c6b583f29f0f126432547a780d606ec0d8802b0b0e1e9a68cc5e50bc6123c462864b178e1c9c31385a30bea1e6443584731a320e243eb4f838556220a7bbc1831b161cfc0634f2392f6275c7914ad18d0e251c4a6893b091e189432588c3119a25ec46789d710562b744a98ad107760ef454f86f1006e00f47e34f0f887e24ea660c42d07123302785c2970506002a760c5231d82031a3e8c5230fa1368e1bd8383124a2c9c36c8293069e01ac4e84cc5855e11cc6d18865075e209466283e89d673ab4014854a9c9321dc2644cbd84e20f824b3c3c306d605a4150436b808a04141f3827b051a259a150c10507ce3c2c13d800a843f0a3434883e7020230320b4c0f1024a05a2058c0ff02d2059c10f80451ada286a020c04101623e0c1628755025a2c741508a2b06d6002a5d8c10300152e46557883f12ba215c4328cb4942b1d6c1c18a3b0d7e28542118903088611044b48475010e08325aac5b30ce22b964818bbe951b0ecc5c849f9852209fc4b3cc351d591f6e39f87731d650c66237886110c6275c4ac8a9f07b102c64a589451f2e01044a780b105370f0c0968e731cde3522058cf97129e1d5448f8041126602c4293829b122a08043ed8951063224f43b3843b18ee21844eb879b1d1617845d847db9bbe240c338c9691092392218cc3cb0a4e1d54745812d13b627543388ae48537149c499894f0eaa01040ca8319127a10ec65e8951025a146c2ac85e116fa24244c3829a8633253c0208a7712a203fc4b383cb0eaa04b418c89250fb6240c14dce7f177d02c648f8933128e0a6c4a885a5177e240c4808969109222f46848d930ac63b3c05887d70f8e)) (q (ReplayFast.packedGroup 6 0xe1c1bf8bfd023d01de68b8ecf00ed1b8606a896080ef01dc08f82b117f90e3e0748d8c8007251c001894482b30c246254157942235241f583e507923ad2001cf0f087e000c2b080eb027224cc0ac89150b4e330c430886310ce25ec4eb8965117a276476785e5071e253424785330e621ca41f9815707e90e3e14686911b2e1b843a28ae282b303f46168eb507d5055e64e87990fda0d842164003928e000c4a2407981aa348203bc7bb0f6a1ebc3f6811f00f201dc68b8e850ec631320a9c28902ad000e787843f02b20f54075813902a609540af891502ae25341308275071e000c494884d12f62564430896b087a03545fd4003929a123c21f856105aa04e4001896b107e211c4ae89d7113e2194585853708de17d4394879a800710fc1d880d500061eec3da881d0fda047c03c85e5087a07d415b89dd10ca18942958c4d0ec6203a1c7c94d04ea0984247843f0ac22254426897b109e2594430890b120e10f4236846f01aa08243d987c706b21e745c6879882bf080455341578dc625c463986311b2d054e787843f02b21584075804102722adc0a98157154624a20abc94d091e158409c8b47108e257444f8865087a11b423783550412057a0a9c43f07621de46c48895122a21344ac83dd155e032449e8f7901de002c022828700d62d94015815702a6128c1c78b30956f10fc3718289156e2a8c4948b47108e257444f8865087a11b4237835504121f1c4b887eb0b2a2eca55bc43f112a2a8e4268959168d25c63488db882b3251c78780eb124a05644a24161907e21844b58b4708da03a412e838706fe25c20acc43f0ac204e40ac894d04e2123c5a3883f108e25744bd889f10ca361c494843d08da0e1c1aa815f885a1fb408f8c9d01aa14da0acc43f02721b543488159129e18bc5918ab7170e002c12a80ab168e20fc4ae897b10ca361c494843d08da047c1c3835517f9056634886d502b225ac5a380e704aa24546cb863118e636e20acc65f095a1a4436a843f027220fc4ae8b8312f621940af816102b201146c38929198610f423682b5122a0e1c3e38aa30fd62daa5c6c5f517292a8e51986570cba1b843a187450c62157c7608c731546002c01181b2970710fc41f895d12f621946c38929087a11b415282b506f60e1c3e382fb0fd60a3c5b5c27d023e02ac0054b0d8a46049c4774acf8bea37343cd49238fd6047a075c0eb12951c164bd89d717062252075c0eb128917de6ce879a8a0f17bc477443591ee1dfa09fc75b087e10d43bf86f3027d0d9632f84ac831f10a40c7842e85b710fc5c641898de6220c47185070f7903ae48f818901d61c141b2804105b5118e4bd89d707ea36745be42db8a3624ec4a88933087e1d6c0ef8915159e17dc5be85e105b624f421a8bbf129e23dc3a9897b180e156216dc2db020a146c1e28eb31355077e1008b0c8313247c07583650e0a010453b851b127624cc48a843f020a08042a48a3d1b4625340c4894f0ea618d44558fc9127a1d9c661886112f6275c66b8922831324541008105127610fc15786851a56249436e8cc506f606240ef893c831328f43b681051ad20f1418d8a05052210a41a5818916d601fc2314da38a3604142a48a3d0eda065c4e888ed0ea6253c5a58d2b1ae32c9c4924d2b87063312650c5c11c4d1b1e27086c68e0b010407583651942247c28d893b087e34ac38282010192235a695ca9b0e0b10fc2a485950e0a2542650c91f1a56010449d843f07aa3284100846f10c6256454b8b46994303ac1b28ca09a570d94075851b032e010453b893b076210fc48a820108de2184431897b12b2361c1ed811901923c025edc84d12122254449879902320a943758bda9a3320fc4b549558a26255264ec517023d2ece08f892181aa24824eec9f10bf61ca44ee4b0d88de218c4bec9871bbd077e4be8cc2831f077c0c74ae582023272568c3bd023d29563b3894313921e6a4c2c3d313091f9e21f82d712222df2077c77101de0f4c0c18d8b085e0c6c18987e7036206d403785c509b126061e981831e1213624b0c51716dd03ae0758944907b0abc4a140eb81d6247a27fc35506b235c41f944b981260e2e03d883d071503ae25c894d01d60d9478789470272158c27f486984fe295227fc9470b4e10fc1008aa710d22184431886712f6259445e89d90bc213fc3448bc712c22c2a434c947087e08044e08473070221a42f085e51f521f5c4c087df0d123eac247884d10ee3e2426449818d0a26047d5884c90d30e042d3843f040227644f888b711721ca43b1876513ae3c8c4b2879d0a66125444144b9928e158c07583651e1e10fc4a385a7040213044a88aa71986219c45e886312ca21844bd813913b2178427f84b9124a0a4c59380c91a9221a429d44b990ce22f44a389d90bca08042d385ff10ca20944318861087e2a9c26089511d9e12e2553c947126624be07388d7925e11ba434c4871f7103ae48a80eb123d13fe39d892281d713fc787894701d625442d282db102b25343ad8ca48bef34ac4a842db887e235c49e8435177e253c48189691842348c49240eb80823c3c4a384ff01fa0d9409c8869129a0b6c2f085f70cbe1d4c5d983d5087e158c344848f154e2134428897b109e03ac3e2881510c2242c2fa85f31a3211cc17084cc954f158c2f0843f12460fa45868a059496) (ReplayFast.packedGroup 6 0xebc173480792e225343ac87270e521d9c3c7893d0d6a396c1e2864d031a232c75a889f1a5e0fa22fec2851f0a350c53340ef93ea03bc21bc5fd122103be4fa880713ea081c27381950aca290c5eb84370bf617fc767850519aa2184431886510ae2594455893d0ece31c44a780ef129a3d74247853300561cc46a348ab8bc21dc41e280611c8213645028c71129e03bc3a988ab12aa2532502c7290a6a14cc064848f07d20a344a644e789ce247a460ccbf0715139e4fa84e7100f23042fec96919a914c63448bc689cf27d452184e710c221944b4897b13ae1fd4412853089bb1374270802a8a63081c2b28003007e39ec2b9814b0192037c08c83eb100e17ec2fe8a9f0f36165429585310a12338c3ac872712763f041e1894d0d123c82403c5e10aae23bc256873f0a4639045028f0d124a25341c18c0889cf33544fa40618b8a2bf2008c0db0fe61fd4403896510ca068c29d847508de3424678801109ce0e0c0304a4380be24ca3c3c7871c75289e58e811092e31b5414689708af71d5c2bd49f58006244a1afc35f0cd10d5e2b280e10b4e0d5c3f987f880bf017c4a249f38ee21e32496ce2f12591466472851913592776130827504ee23940668b7292c309ac13186c490e7261c7178960898316cc26043a5951e0e9443949d98eb620fc4ae89d710ca23f43cc846f1a1233c45558bbf03e21f5c27486970b3a21aa019c0330299273e28b89ac936f000409049af89ea06e24b0c9591ece0f6c2ce8cca925f3e2c66948df98663d5c56648718f7a22d42f347b5892a14ea1abc9591681017e4a3805f0006252c4898a3512a1017e00189131296251c1038c7b127a1dc41ab85950b4e168c2cb8fc1129a017c13887a798fa249202fc94b040e31ec49e8771122a3f044a6856501c20f845238847108a2574577883710ca05346c98cd5011a10cc21f84411b1624ec4f383cb18fa3eec214892500160c0c35c800d00be0cf21abc0031226252c4a3856501c2081c4d388630fe622e46c98cd508ea2c4c21f83570fd60484370c3b70dc11e563f781208e0b179454f46e38eca178c3cd44e589ca13a432746cf8d2e1e62297c0fd07d5143635f8f068a0f1cfc3ba8773196501e606a8d8f00f112e65138b46896700f471444a38d7e3772001c00312950a863ad83b1171e10fc5e68473107e218447b8b4712d60a845558bbf002603542ce85af04ee2d3411d873310aa24a2239c3b1087e25ec4eb89ad13ea24a221ec83f11ee25ac2978bbe86d710fc4bd89d713e624a2150c43f08de12cc0e08ca91392361a078c3c901e20f9a11ac28b008a0c0417e837b11bd080631886ce8007000c4a240eb9d1a2692051c51d1b8901063dd87e08007000c07580a3008106f61468d9e814704141f589cb1d69010649980030a360104051856d127610fc1d8895108c61d6c1d8883f11ee37fa051c00301d608d40de81050a3629dc2a485c104020b6c58682a10e760f1c5dc85590016055414580a305ee12b4337830085b7076c2f742b187ce0a343ca4201820a05b40b3804506d6049c4e741bd837a24ca077c68f01dd06f611a8f0f087e000c09c8a77122a0804661884b10c2218c4bd89591b0e046428d8b4712d608ec06480d101c615243d785c10fd2047c0de8506846b15b4001c003128d028e0b68e51014608d20a9c68f129d01de47e802b918e226c6e085328007000c0758041128a24ec1588563127610fc09c8951122a169403b8209076200ac5df884302a6240c12a804501f61e9c4b48abc80ef04e403b815e856310fc100892f02bd0826499828507d6058607e891482bf055c499402b92a21d6c2d2877f127a00ac47b407792a2169403b415395623e5a001c94700062512077c62f1485000e0758157000501de0b08924800724cc2b1800280571d9c1d8843f12f6215c4eb8d87082e1e143cd80b50afa308a001cf0f087e057c48a83b1000603ac0208139087a24940a9894d00ee16542d18597041220fc430838f005624f44ca852b01aa1d9c686850d056100ae0a987791ef203bc0058045050e03ec035802b1e9a128a104cfbd01d6054c4a683b1087e082416d84731a1a07d43ac8f8488e703a424c8a57071d0b6e0a9894d01aa123c03c88a11092265463e893c8413144c394870483eb0ec44d782da80ef25341d8876300ee218443a8897116e248421b81f5087e361c1048928886f179478842b18ece31dc5648aae83eb213c485884d10b224841d8894d0ec6249421f815f122a1de416a848f16163b3c29980c90a261ca43cd87990bc223bc09381f503d60ac400582391ef21ebc3d9893d1d0a10541a98436856301141438b6483eb11cc2ff8359097101de1d8894d0ec610fc4bd8d87125201dc46088b9117625a44b28879124208242f281f5091e2772104c139023e1fa43f687eb0f5e21c415882b30f8e12ac1048aa508e6024c24784c480ef25ec4948d8713ae0ec44a6876302721b8c03b476381d212641c789b70a751b8e1d886e0887b10fc3b1894d04e22d1c41f884712ba25ec4eb889f10ca361c236846f087a1b8c1c3837f01aa145c4908cbb159d1d8e0b085951f821cfc39a87590ede0b6c631883f12e209545a34161876210fc370876310c210f40b0476387621b8421f897b13ae361c49486e310c6219c4d388bd01d201da371c46d087a))) (q (q (ReplayFast.packedGroup 6 0xedc1ed4c71826a020a633c3cb0eb626cc5df89150b2a088c5e78f3718ce13625c6c39d1e6e10a46c583130636002c11384d900d62e32635c92506e22522633c06f1ee606ea4e2c9c503752b7e4998925127a0dc452445298b5e1af43bd436b8eae2b7a09ec567076210fc070875b16da25ac6d6883f108e04f44bd89d708e60dac43d89290f3214a433284c898bf1b746764811947609c45e947fb82f21fec408497183e225c262ec3b11865314e2e686e70f212bae6a28aeb1915313621f8c37977a23ec6da459f891e0e0c60486c108d600f40e0820d13ce039c2cf8538985f36d441f897b12520aac21f8f6f0f361e641c481cf185d06ce0c381b29847228444d884911fa30cc5668aab1476379c1da83b704ea09da30cc03f0ace03845668c7f108e21144ae846915de1f144328618980f1d6c421877f0e5e23f4463864a97fb1a8461b8e2f18a52f861488b6097ab243443a4bcd8fe6052243ac03f10c221d447b8cf1196e34242668bbf1bce319a20fc41f036100462b38010978f07e406d87f7136507160e2820c8d3b07c467043818fea209462f40ef887e1d6c3be8ddd123623dc47e81f104060e044bd89d7118e1ef43eb80ef0f32238c24c826d0de61a74326401183f216cc0088d4493cb2d1c5018bc692a723dc48189d712d22f1c5be490d87721d6c4bd885713ae2bc420b879916fa15f444148b5882a08fc15b483b83062f340da42eb807e0baa295c96b0a561dfa30ccc5d0c31050621f875b035a17c44f28d0908de33c40f887bd116a05045ea88f715561dfc2d789e70d2e1e64488890d10aa20ec343895297ab179c79141418b3a14543bf88f712f626240a0813b167927963ad886110c625ec4eb8f23130e26243cc877f023a1bb42d7859d13c92f463968668979b16fc2e7898193021dcc26c4bcb90c22f1e684846f038a3f125d9c86110ca20946604b99878a340a3fbc7f7028d2e560fc84c0971b173c0dd42ef85820bbc5c1c71b0e3a1b2c37d427380b209cc01a801518d52dfe1e1840d017e0b9a5b5c01905ed2d9617c8b41963a291a57bc75715ee2f9a598cdeb1b4d2cbe26c85cd0f110546162868f0eaa37ac6b6840d1d8605447b04b138ade2ada586ca650b9a16f426c8e5b1b5d2bf64d8816d02ce011c091808294b71e8c52d4ae394761afc47e88c716312b3e4a786810d0625343d186d515922bb45c384a509aa142c6df4ac98f461a4436a8aed0ca92ade3ab812d162a3c74515852300160b044d88e68954f0a4413f800a954b06b44a7856f05352a8e51d86bf04ce2102547ca071e15087e14683e71a9218cc10f4a8b8d0e247a540c56f17a129de3be88fd118e2c644a64a5b8daa2bb46cb4a578b3a1dfa060c0c10861291e75a891e9487296c023822d02d9281625e853893eb1d54597498d8eb621644c38aa1065a1df24c5c359071525c610187d6915725ec4eb8943193e1e62403c86112f6215c4df8a928bfb0a0c54041ad929600ae233852700be24cc015825507d606b4455891f122a284461c41ad8bfa201c0d648ab8056201c2fe825507d603241038cd510ca1fd472c4807805610ec49e825513f91f8e01184a48f4f30e448a4371924a0dc448a45fd88ce27d2015c4670a4e00aa2cbc35506b23872273c75b0e361c7437586b51d261e62019c0df0065138e14a8bb689bb1b6438e44bb8a4604cc2ac4371873a30e2015c00300be00ac49984bb06e210cc21f843b088611044898565040e25443ad85a5177e23e449d893d120624042f0875707862f644b488bd1dce102c2048af7010611d409982c5010a3bec1bd8eb509ba0c04348894c8977000c02f802b126612ec48984e3123e081c1c18e2d12a1138e48f84e301b625444c587f31a89138e10385650882110c21d843f12a2169448a8925127624f41ce83c318722c9c4a68bbf120624044b488bd1ba213762d2875b17ae17fc26e89e70d6e01de24780770ef5137635e84dd16fd13863ab84108977000c0158371922625443ad844686732f5427e8bcb06e22642015c02b12950c861e183e7051609ec75a8be70266148c58e80c706e63b520d6c5a7097503be6b58ce2805703bc21d8433148600ac2ca85a7127a24543b88e9b0f1e061c72d402b89ce27d410380ef0882110c21d843f0866290c49d893d07863a6c0b781ad123e0e0c01580850642245406d84e086431dc42148a8b030e020c720831f09b106b61e18f6501820b9a015c77108520c0c74d816f040e159419c84e1122a362c0c38e411cb613643c78695064206b42cb800b07d20a5c015894c89c311d44c681a086731f5c3b8842906063a6c0b785650192036c70b83e9122a08e46c581870016390414b84d9129a1a542cb802b8672125436085ff005622ea19cc4dd09c6138419c4597987e279c6e685fb0a2a1f8c45c44e781de10ec27385950f4e24f2273c9f501de10ec21f8433148624ec49e8925179e1dc47c28c73122a360c48f80db040e15940088e7a81df03bc48a85a713ea12ee06d82070aca330c431886510ce25943fa88bd0a76053425d85fe886f307c5f08c7281df27d421b8a4309ce03bc2ca85fd13ea000c2ca8971129a165c2d182070aca123c2b988070f36178464a88ef1156219466a49558ee201845cc48ab823216543fa814b028e00d406480cf0a5634347b4880f018a) (ReplayFast.packedGroup 6 0x1b7400b896b108e21ec44f896f0cca1e843948539130316543c8496f8cce131c3758e4c871f192c4b7881c86df253440782d5128e25d449d80a31266005c2338913000617c4150856f0a2e145428983b1087e1d6c4a6862508c61a0c2478a7715c620fc25c86b7071e0dba4bac94d101e243448980a31266197c00b84670006259e2568ab692471dac13b490d9226028c49988b5802e119c2b78002901f028c499891f101e313449d480f9226028c499801708ce000c4a3891f04d61a14312880f12a22074422896d18a1207e3b38a8c903b1e8c55783e1127a0324073891504462b5433d8e5a901f028c499826b002e251c2338913000617c43ad8b551ac624545c88925044624f41ce8f73107627142ca85bf0b9e13645df8bcf0866254a309c73f0ee61dd4713854689cf280c5a344c188e20bb4259c3830712341a238c037096510e6135875b002e19c448189111556381c3cc86bd1bce25d20b4c75b087e005c6da82d7107e240c488897b1bce30bc44a413f87621d6c41f88f7168e37fc555825515b103162ea85c31301028e1ea80c508ce05a44898947127604143a780030ae204fc0518950827f244c1ea80c5128e119c0b4893b0e9e000c2b8843f020a04fc48f81bd08ce000c2b88105123e3adc2a485950eb6253414d816d0efe07ac309861111ee240c4eb89690f3211c4375837b09ce1c64340868f129e1ad43128eae827f244c1ea80c5128e0414233816912761d3c0018571087e04fc4a68d9f1bc63c2c492851f136a30842ca886110c6261c5488462827f05a4233891307aa03144a3810512761d3c0018571087e313c49284c1129e04fc3a3851f154e0f9a09fc75b0e9e10fc2a489e30b2a16ec2e389150efe136447b89030d2a268442b8969127a34244e083b9027e10e47a344c18eb61d3c21f86851766342455d846f071207ac0b381191312213442789871216379c3be877f16fa32a435e857713cd0a6e0228eac82d30f5406281691226251c48f856d12cd05a61ea80c502d2244c4a3895105360414233874d000615c4051c5c901462ccc3d18e5b0f1105a61ea80c502d2244c4a3829b929e15b414d42f389d2351a0b4c75b05aa0f0c1ea80c508ce1d344898003128e04142b883e704aa05a439c854b0a92121c014859505e613044a642f38d0a189432588c90efd05a61e1810507ce15c417989250a5e253478581251cda05a2297c6851bad0bce1e1810507ce15c417944c19e16049477f81688483040411ac29707cd0316062874d0e9e24cc489894f1c0624ea10fc42d00f61fb440e8c9d056e090440741ef818e1ce450d40c5818a07bc4a8420d877225ec42b89d712862a843cc83610d3e22d43798209903e238a0f7cb0d0359031653c893d14c624ec1dc875b122624cc0d685f11b3a149c491894f03de031448f82090d1e08d44e8821f129a1afc2118a3b1bba0e1c1bf898d11ee08344318857087103160d6891303de245411180fd0eb617c416a89530efe16542d784c1124a14bc5bd8aa7052206d4062804b02c513066468e2f121a21820f7c3b90eb613044d981ef03fa23dc481897b10ae275c4b4894315421e6455d83551861248e53c893d14c624ec1dc8913126606b42f88d9d12462b4448f820917522b8c4e8894d0d2208d25d4c5271b252b461dc82af15ba29544bd8bca92471d6c48984c113662b4449181eb11ee0f1c4e8891f12f635240228ba9152529e6531893b1266367453c4dad907627142e785bf09b1248e3ad84c1136607bc47b890312f625a456e89891f7e0ef44914a79922636b432f8a790eb606b42f884c1136607bc0fe88f71206275c4b487990f362aec1ac842d00f622c44708daf8de6133c2f34dad878a244c4a78ad114f1369641d8aa695a31d6c4898527098226cc0f781fd11ee240c4bd89d712d23a8c55d8fad0fd62b4448f8d9307152b4656e8ad11311364e5718d92954b1af43234a63835a298c586895094c7244c4998a630cbe2a92531cd9d1266244c3ad83c3035a15bc73980fd095a245454089b30bc2298a6d1c43f127610ec49e83cb08662c044894d9d9b3a24ca53cca7912293676219843b127a244c21f893b078a2c026c9c21f12991d563aa82c50821363e4b5893a96eb24cc5ba891e9b1b1d547524d89948e0faa616cc2d05cd360e1f4840f881e30326b5c1331f6d35a610681c1838232a439583f49a8b0e744e2cf73138922d61dc8767116a250a697c7530c5e3d7c7854d2b93ae25ec0e581c7153e0fd25edc18d1e15057e48f815f122508261048924838b11bc236808f038927e63a78bda925b0dfc49642f3852627e2177c2f305dd09ce06b827280c716cc0314b2581d22c923f3c74f0fcd0d0e341834294ab1d3c52a48a587962292690c7a51b4933863ab8fa097b71d4c5ed41f5802e07d2322c0170c890bbe16282ee84e7124c1394473802e11ca665c7571ce133161e68f268f271c8c3c942d7802e0b5a546c0171519270e3ab89c29097005c4254a5588922952660c1e31b652f9e3ab8be694731d5451c46738a3619ca483c017120d2c363d18b0c80f30edc03c4cbf87a63dda04fc755013d32ee00b8dac996708ac78b46e58c661b9244ac0171129224e00b88928abb15bc2ae44bb8eae12ea2a8c3cb0aa11f4e3aa87d298ab13e462a4c9f8e5a14e264ac0d518fb)) (q (ReplayFast.packedGroup 6 0x71405189331226005c2338003128e05444a8881d107e275c3d180650daa087c2ca87890e7e1d640fa421f838a028c4998913002e119c001894702a2254440e883f13ae1e8c032856f043e2c540fa84ad0eb224ba10fc0a31266244c00b84670006251c0a88951103a21143e28847113e1e8c03285130e7e207c4978cd3127a2d2c2e88fc7122a249407383830a7214d425e82ec83eb15bc09687570f461b5458a8559095a17843458f0d0f42142c69441c5814624cc489801708ce000c4a3815112a2207442287c5108e227c3d180650daa10ec49e8fc70ee22b54492892f19a624541c1894f1696165407382ed05ca00dc01e82a918de1ecc28b8a051241070600b8863109a242455d846f1126023c1aa8d6882a3028c49980650c7a251c00b84671226000c2f881c504aa07d43968151087e087c150894f03821ad4591421f802e1d6c3978b8f04c6254c555877f09d21a642ce86c482a3028c4998017038a119c489800302a224ea0fac1c50eb6028c4998065128e005c2338913000617c40fa893b087e0ec410f891f0d2215bc12682a1101a253c4848cd713f109361d8875b002e144c231883f11ee14aa10fc0170eb60ec45c7843f05ae254c488873315561dfc3cc851509d21a5c4b041f5838a028c499801708ce244c001815183ea247c0a8865f095a2c4a0fac2550eb6028c49980650c7a251c00b84671226000c2f88b5504c6245449286d903ea254c555877f09d2167436286970f3224444b4885d08da32d41bd893d073a0e941a3842118cd07d603286d9014624cc00b84671226000c1118433087624f41e5839d074a2f3c79b8f730e7a136441d865b093e002a0e2c0a31266251c00b84671226000c2f881f50eb6005c21f83b1168e2e3c41f895d12f6275c43288930f361e641b081c483eb07d448680a31266005c2338913000624ec0a8865f12cd07d60518933002e251c2338913000617c448f8b5503ea24ec21f89e50fcd07d610f894f128e028c499891f16aa005c2338913000617c45c8893d122a24343ad812d156215440fa843308be254c0418aab0efe0c34274859d00162ff41ce892483eb04b42a88ab104463764005830d010617b40fa421f814624cc00b84671226000c4a3891f16aa245411185f1172224f4486875b0cbe3844256893b0eae04b45408ab1162e178410f89530f561dfc49285951a89087e4a380a31266247c5aa801708ce244c00185f1172224f4219824c83eb04a453d4065814624cc00b84671226000c0fa87a306de253c032891f0d1e253410f8271124a1b7451f8e330a1e142c37a86f9010613644d885bd0bd615bc30d421f9226028c499801708ce000c4a3836f00ca247c0a8893b087e07d43d1894f0d1e207441f897b13ae224c152890d043e188c39387531c7a19dc37586f904121e844d8850b0bc213642de861a843f243405189331226005c2338003128e07d440e883f12f60dbc032891f02a224ec6c38119087e224c152884512da211c44f89d70762253424787a3129e1a3c32686b50ea638f41a889ad043e1d6448a80e7148214e21a8c5130e5223bc2f085e90bda1e8426c83ab0dd613ca10fc0a31266244c00b84670006251c0fa881d108a25b43d1894d1f1e19320fac94706de019448f894d014624cc00b84671226000c4a88151127605540e086430c8207d20e0c3b1087e1d6c00b8aab1236377447b88fd011e25ec4eb88931b0e07041aa821e83eb251c4a6836f12a2244c0518933002e119c0018065123e054449d8155091e2434130827504e21d6c4a7875303ea20fc46188f7087a32543238de7124505462b7815082ab1d6c00b843f07622d1c421883f12ba16742d7897b13ae219447e88930f322aec6f38355110505464a7875702a20b141a88e4f02aa3c721a8c94f02a215bc5d642098f461bd437c89b112c61882032c0a31266244c00b84670006251c4a6826b096e254440e895d10ca21144b687c5108e227c41f885712f60dbc4a785f10d12123c54e864f071e1ad4397872d0c4e18a4032893b087e224c6c382ab0b3e24941a8893d082e105405a81c7098101964a680a31266244c00b84670006251c34484b712a209ac247838f0c52189c396872f103a21144b6864f0d6a2a744ae88650f8a211c44f887b107e275c42b87a306de253c1f68757097204b4104892506a224f421d841700ca12a44b786270e5a123c13586890c9e039c0bb81750a721b1c27284c7006e3432032c7a3162a2c5c540855d0cce148c1c982a505960b343c4800b05d226c4041860100ca264a1a8c7a31342314c6cd87908413123c344838318120b94016803d101e11ac0f58165019214e42ca86210c36143c2f085ed01061e841a886f304120ae2407c44110f9199e3d18b17158239dc59744b98ade244a25bc0a312662534135836f129e251c00b84671226000c2f88b55122a2e4450a8223127a24944d0839d1ee636b21b7c94d06de25444ba893b014624cc4898017128e197c312880f116a119c00187a3095a2b3c24784b904e2157449283ab0dba12dc41f89c112d512de4a386dd014624cc00b84671226000c21f87a312f6233c4eb88931b0e04642ab85e11366199c3d08729096e2706073896f95aa245225bc96b12de211c44f84b70a6d26ce2ab85e90f461bac38c850b0c0213643b6878892df) (q (ReplayFast.packedGroup 6 0x1fdc6ef46638dae1952179c57d05e5190e3ba87488bef1dd471345b1807e10e22cfc3cb166d15f60fc80d918f10bce1d9843b002e1d6c430886310ae275c4ac8987082e2df44ca8aab146e072c2be80cd05e5157628d8ac111da3bca2a8c74f115514ae4b4884919e231bc279cdfd178a03345fc443983f203647008b59029a09a421c44e7887e139c66a44e583f2036446b41fd83fa1522260c109037512f62b48207007e211c4ae8aef10ca39ec0a58cf10973033479844b794760e1c4818f2f0f8d11ce1db88630fe611d40a1803b07150ede130827504e20eda235c8851be223943d9803b019a2d6221ec26104ea09c40fc80d908de218c1dbc959130e0f6c5558de71c0e0edc13b419b95563dec6e9415d8d061894032844108861d6c01a803b071631bc7b88dfd02ba066c7c044398fea23944328fbe886f2cac176869d104625646fe440583f20364522846e876b275c4bd87670bee2a4a1c7cc550a9d0dbe1c18b2a86a30e7410d430d987a3a42150c4f7049b09fc18b834c8437172c4f181fd987a03dc00541c58a36172c4f18dcf187a03dc00584a71ada0e746f241c183f21d6c6f68b5d02960e243f989870efa379c70386bd1be1066e35e80fe82d338440b4415d802e37f44728da881ff1cc46e988430d6e15e444340b38d12122c35e8d6081630fac1f183c71871028e35f89de80cb1afc5a7403d88ce028c4998913002e000c5868951007a095448980a31266005c233800300ca15c407f80b30d2203b478280b10c66195c35a8aab11ee25ec0ae82f90e1a1c3c1d5821b0c4105760518933054a0af4494893a81db18c479d40b392a2028c499803d1226005c233800300ca15c429385f1129a071449e843b02ba24ec059897b13ae2a4c5be81190bc23a2c47740b3876610ec13082750eb6005c41f886111ee26542378aab0efe19040cd81c101da02cc406415d82ba03fa0e2c0a3126600f44a68271124a019400b84671226000c0e2894f13423c14489806501fe29bc0a880a31266005c23380030ae229ca0e2c0a3122624cc00b84670006019401e825501fe25341388925073e07f449d81c512a217c4312824d0a260a840038317061a0d442ca8f05177e35bc47b82a512f6224a1a8c0a31266244c00b8467000601942b88546861b315425384f706910a860518933002e119c48980030be2254407f81c500ca00f412a894d04e224941cf81fd1276189412685130d0615c40a8894d0a92152c75785bb0b8e315435a84d906360d22126c3b10eb6005c23988e7101a20fc43081c112d6066c23741fd8ae229fc0a882a105823b9c17b8739053507160518933007a25341388925073e0954489801708ce000c0328571086610fc49d8a7f0796054452187391d5a0a6c6e4840505ed05460798bb081ff25440518933007a09544898065123e2a5c13189250db22c8c0e2894e816302c44da800a816312840a8403d814624cc00b84671226000c58680a31266019400b84671226000c2f8803d1b4607f448a80b112762d1c4ac81c0816324cc00b80030b9615c407f854f14d235ec1118d790162290c0b6812508020114023800b114a331413e8c55037507f66d189510eb6028c4998017049a24ec1d88b47108620fc4ae85a10b6a25ec4eb886511fa224c6c38b7d0f3211bc5558361039e1a5c0fe42a193622bf4511816c83fb07f44f3424d807a057605189331226005c233800300ca15c47298757025a12b41628f1c82a3040c2a7403d92a2028c4998913002e119c00180650ae2149c48f803d02a2057448a80ff1d16278a0aec75b002e19c4481891115561dfc703879909d21a5c4428c4312ba219461086c482a300f4051891f12a21d6c49980650a4e005c2338913000617c40ae8151124a165412689151722088c07f893d10763512126c68900ca244c05189330872197c0e2ce11095a394c49d403d9226028c499801708ce000c0328571087610fc49e893b007a07142ca83cb0a36394c6e78757043f16e425642098c5e1a2c59186550fa607d6014800a838b019401e843f1276028c48f893312a2244c00b8467000615c42938bbf1206212433883e1122a03242e58a691666332a01ec43b127a10fc49d83cb0866028c48f89510eb624cc489801708ce000c03285710a4e25340ae892502a200f448a80ff0fb62e3201ec6890882110c33885a10b6a240c6f38cff007905463448bbf180e210c4818493076a0edc424867101da0f8201ece0713ce00f40fe8b2a80cb028c499801708ce244c001894700ca05444a886d50f462bb40e2825514b6196c591891f090e253c1318269124a3f1c21b893d122a10ec3b383b301ce265441f8847109225ec42b89d7113e2ef420b893b02ee05d40fa87330a7216c45a641f58a2607d20e2c15112a201940518933002e119c48980030f461b5457681c50d222b245c384a509aa142c38982091b7d071605189331226005c2338003128e05444a8881d107e25ec03287a30daa247c0e2821f12762ef44a7868b1e1a142c38982098ade082210fc1c5014624cc489801708ce000c4a3815112a2207441f89d70f46019436a821f0e4e09342ca87890e7e07d2126c72d0e4e21143e28847113e20fc4eb87a3128e005c0fa873f125e334c4a784ad1696174454089150bc2039c3d085390a6a198c25e82e8843f) (ReplayFast.packedGroup 6 0x24cc0e0893b0e9e3a2c2b583b501fd070601e8951129a04ec49e80b305aa057449985f1016e05544a3415d88761d6c00b82f3076610dc63b8cb708da080c1c5835906a63be43cc4155878604f64e582e6816f0b544a8843b0eb600f42b3848f1a4e1dac05b893b0e9e03bc0f88203027a246c55d86bd0d6e21844f389d71d46083209ec74f08761d6c09e820d11ee28ec2948de707161edc1aa88b10bce2952077c3b908761d6c6ee846f0d7a201a05bc48f05aa254421d875b007a02dc499801705e610dc63d879f196e11b41018909118102de16a83c301de1d3405b40ef8786254401e8567091e1dac16a843b027203bc65b846f08da080c1bd813d129e0b1434782a112ae3aac715413d8eb618943418ae307163a8c4698e4a81df1d6c01e886110c621944eb89870fea2df451d85291bce24943db828511620fac2f380c9195d02de4a78d8d058a1a3c1508133072e291c17c40b3827624f421d85f1129a254401e891f016602dc49d874f077203bc4a3851b0ad6118c07fce1b10c2322c48a40ef8e9e1a2421d8567091e0504077876b0d7a1adc5ea40b3929a1a2401e843b0eb624cc54b82f3076637d4059857d155e03fc65b8d0908da374c41f8a8d0d6e215c31484b3082902de1f6813b127a10ec4a68951007a313c492803f078602dc4a3813d08de218c43289870fea2efc2ca87570a3615ac6e78c3d0a920c3425380c909a613540a1877702321d244ed8637095904f60f581f9122a26ac2e5810b154e06ec28f870c816f04ec49e843b129a254401e803f0d1217c43ad856715d6123c48a876b10ea215c4eb813d016e07ac0f8820302aa1c9439184171a4a05bc5058595036a032444c41558eb62df43cc85e7115e22c4437842d09561bbc39387b6816f11bc6f688631416261c68084170a52379c05b83bf12bd04f62b3848f0ed600fc3ad874d14ee3a8c5be86bd0d6e21ac45689711bda073c2f3413b8be225444a6875b007a070416a815d127610fc3a781c512660ec409e89471d1615ac231883f10c22d1c4b5846f08da09d4130813b03e2080c2cb8df8827b1d3c21f8567091e04f465d80e102aa1e7c03c876b023a09d413089090f5e308c5be88ad1959071601e893b0be225444a683c5038a2494142824d128e1b1c1f4810d01f2377400586b5073e21a2126c93b087e00f41a88950838b0f143a7843f007a1d6c51d84a3084623dc0fc81f104060dfc4eb891500f610b45be879911c222c46d78a3b11fa231c35f8ae31122251c12a89aa82bb070416a894d12a200f412689330eae057420f8915076e253c1b489470ad610dc0e28924886f28ec138842312060dfc25b896903e211ba1b4c03d12a20b5420f891501c20da44088924876f00f416a841f122a18943418065124a0e741b489471d1615ac10d43698ace123c5b6879f0b2a218c55e843682bb25340e0824d12660f2c4a8803d08660ac4492815d129e0b143aa8a6f023204cc005828706d210f448a4369807a0ac4492844108860b540fc80d9076e15842b3894708e600f47b8837b13421a3c782836882bb00f44a8894d0382093449982b1124a10cc3ab82d50be2197c256845d128e3a2c2b5855b023204cc0ae8915073a1274234415d8562110422181f901b211cc06c81f902ba2d8a22ec94d007a0ac4492875b0ace123c5b680e1142e29dc3cf876b0b2a16bc48a86b70fe610dc6f881eb19d110f66a18468886f0e741cf843d08d2117c22e80830a1e019c46e8437036d11a61e58bcf1e6e136221ec39d00de350c0db8287086f060c005441f887a1012032c27100c90ede0fc80d9028e1fcc4ac83b707c10ac62208443147609c448184b712d2212423a8dfd0d3909361e582d512a200f409c824d06e2251c745856b0562361408680f9124a002c52386bf14760af46b78b3111fa3c14340868f129e231c6e786251bb50dc63ab8ee7079600f4150894f15c60d465ca8c6a85430b546c682c50d1e04cc6388a471cc109361e58951086627d44a78af71506046411389471d1615ac08682b0844f1d6c01e856715c62f1c63541c1929a254448f8227127607040b4893283830f1448f894d12a200f4113893b087e313c492824d007a313c492803f0ace2e540e0891506e204641f58fb7154d089e01e891f129a25441508c4f124a089c4998a971bea10144a38e8b122a15ac1a84227923e25344a8803d0542313c49283cb044e09364a38e8b0ad61b1c2378863130e2aac5df86b50b2a373c1868c550499089e01e8c4f124a2e5434c891506e2117c22e8d6b0726089c0418aa700ce107c5ab42a187961d5c01e891f007e2534344843308820a844998a97081210dc152838905d231bc411895909e50a8621983cb007a247c01f894d0d122544297894f0d32251c745856b08d20dbc49289a11e0a373c1868c3d18aa0a84253436f84ce0dba34cc3cb0d1200f4247801115461a64399cbcf124914be4a883cb0eae1d6c01e865f0a5e12b44928bcf0d32065400889471d1615ac782855b061a04cc18b8ad2838300f46278925038237b448a837103d636941f54469807a00fc23486c7147638346044699924a24541b886988e4f122c35e84c91a6a1df2386cc550a991b1e49281eb03f224541b88da513551a6679b84d916c2173c0378ecd154d1576309855c8ce31a5c702466781b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2c3ab8033128e3a2c0ce894b040e15a405b893302d224540078925073a11a477b8d74801f15a41038441088607e410b890315562efc71781c509d216643f7892d001e2d744db846a842f081c4b487cd18ca05340a58387097107e62208443006a00ec63787bd038a240c4248e311bf907165558bbf01ff166407740b7851a02dc57b4033886610ec49e83cb007a159c0e2891503f224cc07f856716da16bc2ce80e100561fcc019803b198d00ce2208443006631ba0fcc3cb165107163ad803d178e046454140ff924a0a2421e403393ce237c4cb8e2e805703843cf849110e5004605189510eb600f448f8011127a10ec01987570a3600ac49280ff122a0714499801705e60ecc66a8c771a12252c4b8869d0db215ac10d882d09e608e4140883f1646215c4eb894f15421e64376830e81ff254421d803d007e26f4431886505e6261c3fa8933007a07e428d80a312a2077c5df894b0b2a15ac2a480c9028604644ed8d23095900ae0198951002224f448f83ed005600f464682f31266245408588650fea218c4c3886113ae215c28d843b007e1d6c7178aab177e13a42ca85490ac215ac4a582071cf638142cc8ded015a1fac07f402b807a2544008893d123e3234179893310ca1fd4431898700661d5c21d803f03f200ac2b0851b0146254401e8aab177e1ad42ca8549061a032414181431646046462041c587863d62059caab177e38bc274888680672544008893d087600f448f83ed01461d6c4a38aeb088e24544a58033124a071449980170165071636c829307d630e408386330bfa3cf432d84a509f213bc5798bb70e2217b410b861c80671d6c21d844715d63234430886310ca215c4eb89870fea2aac5df8e2f09d21674445886b115a00cc0f889710bce0c1454f84148067159c01f8ded0066282c20d40b393b2325a019c567160a00cc06787ba802300f448f80a312a21d6c1e580110166071449980170eae06744a58cd510c2218c4eb8959130e1e642798671155507161e5803d01461d5c0ce894b038a3354492886514921fd40648e7a838b00f405183cb0eae06744a58569184221943fa8e7b0056032448a8d6b1e1626aa015c03d03f225446108865104a1fd4431898710660e0c01f8d731bda0534056802a81df1b0c35d888a816700441e5803d123e028c4a889470ace2e5448a80b31266005c5b680e113b216742d786a117f20f84492888504aa0e7436c83a50d2a1cf43ba84d90cb62cd424f842117cd02ce01e8b95122a104c01f875b07aa2b7c1c18c21088e2184431886513ae261c3fa882515562efc71786b509d2167443588ad016607c44b885e71d461e744a783611aba2c8a059c567007e2d74582811901921f42008c3cb007a247c01f83ed0146254421984430882004405989330a56240c5df85950eae03bc205894b0232081c2b484bd16ba13cc7d740b3814611042218433079600f401f83ed016624941c181c51296081c2b48c6516ba219443387f5104a22f473d80c9015a1d5c28d8f3119be3b3c5a585950b722da20e2c0a307961d5c0cec51b01de3c140aec77311d903be2b5851b1b9e087c2ae40b39492043407c8bcf00161b9426f8be280572aac5df8e2f1c0e1b0c0ce888b0f76095c171823f0669004601e8951128e00444a5871f005500464a3803d0ace10cc1e5891f007e028c0088933087224543ab8bd90c320954131892508d201bc5db4011807a251c2b3895108660f2c209891f007e028c3ad83d50022245456f83831e6e02cc0f5820301de032407a8c391e1618cc6c187570d0204ec0ae89031c5e2aac3618df082bb1f344158c83029104ee2ce8515167903be1f58f0b0306362c0da87730b9e1362059c567123e00fc23a8b5d10ca04643fa8b0501920fac65f8f0a8147254401e894d0166252c10380a3027624ec21f874f0946077c0d6815d126631ac49e80ef0bc637ba0aec74f087e081c3ad83b108de139c6ee8def16e6218413a86bd0d6e033445f413b81460b54059894b12a2253401e8467027624f421d87570382251c0ae81df12662454085832083831d6c223803c8277028c16a803d0166252c1038951129a1d6c09d81df122a07044a3859f1266005c21b846f1bde218c2f189871e523b246f389dd1555070601e8a3506e224ca09dc3cb014600f4059894b0ad2081c4a689510272119c219813b1266005c02f82b10a3624940b48915073a11a403785d51dee35ac0dc81bb001605fc11b809d050e3ac20b4c7571cbe199c2f081190abe1d54256413b879627d45418af7129e04641458227128e02de08683e6814702cc4a58951129a1d6c01e891f0146249405b893b087e1d3c0ef81ad122a251c0b489330216272c55383ea816f00f448f803f0166252c2b4820712a225343ad83ed016e24f421d81df19aa37b4430886310ca215c4eb89870fea3b245558bbf1cf61fac35e8599015a03fe4df8705024102de4a8894d0166252c48f80b7007a077c48a83cb0eb6028c4928ca519aa251c431886512b2261c3fa8ec91cf613cc06489331ad62a9c4d540b78eae0f2c01e891f0882110c21983ed007e1a242b48207016e218c43289870fea2094795838919bd02de2208443007e15a41038dd11f523cac3f589030f9a39ec799814a816725344a8803d0be204ec49e843b01660b5405b894702ba) (ReplayFast.packedGroup 6 0x15a409e89251f0a3d8c2d8803d001e028c02f813d124a1dc47c28a3d0da624cc3bc85271ec60c6c2eb85d3123e0e7c1a3834b04aa0a1c03884051ee202142218441071504f601e8139001e028c02f80611296081c3b8852712661de4194813d1f82170451e8f6318c618c406c8b751b2e1a4412a828f04fa1954202800b0a82151421f857b127504f60518933065200f409c800f00be01844a582070a4e1de44a6827109ce24ec09e8433027e10142f089151ec6255209ec51b07961d5c4ea8771085209443578b89147a375431d8ab30f1e10443838ee50aa619e2030c7710a3617242b589e10f1e151c61e84f71cba318c2f488f100c2043a02fc0a31266005c0078467161a017a090c0cd016a051a051c00f007a06744a582070ad204840b4851b02aa24ec21f874f014625340ae828d027a24f43b383b919162184433897b10ae275c1da88bd1286105420b879b0f320d6c0b785e10d3e312c42f85ff18c616545008543150904f63b883c51f820fa451e85450401028e09e893d0ece04840b4815512761d3c21f851b05aa06744a5803d0282218443289d710f21e6c2f180a2827b04840b483c5027905a6090819d08ce251c0d6874d0e9e05a44a7893b078a0b1458e82e6824306744a5803d040e003c48f81df038207c449e843b02ba26f443281210fea24946798e5882bb149c3bc89151ec605720f8c3c513963c2c1f141c183be003c4a681c1122a042c70941c1807a003c0ce81df1296081c48f803f0d120dbc49281f1127a1d9c21d851b0ad2322c6f6886110ca04644bd885713ae1fd44128e591ae6032406583eb04aa2a9c1748b1f0792031c1aa838902de30740e08f3083e31dc41e28f850b8228f42eb831b1396063a0efc19d001e1de401e8139128e15cc0d687210e461d343a7894f12760f0c0ef894d0daa39147868b2309a613d47858d2f09761dc416d850083bf0f0c48f803f129615a41038689091e3c843e6882b160a03241f5857b04aa2a9c176838312490486661886110ae275c0e288650fea25ec43387670ad2081c01f83831cb235cc04a8b5d0196307409041c58ece05cc0e0c5e5153e105a090cf3102420c143f48415077e1eba051c76713ae1e643cd897b0ad208344a18a930d063a8c33286ed0566046c051419d961a003a0b4c74b0e9a1d3c4a7893b058a2dfc190415d8216324209fc2710631028e6258ec5098500ae354842e802309ac557400f807a25443ad80a3001e24ec21f874f00220b540158925027e24cc1d884e502ba24544a38e8b02d2252c1038cd51bde178c5b984e71bba212c43080cd01ba08ec4eb86cf04ed05a61d8874f0ad6278c23180c91a3104fe007893b087e25443ad874f014600440158925027e251c745814110c2275c3cc8b7d10c6261c31e8aab177e1a5c2748e0e827f254401e8b95122a1a446a5899f18721d14593402b8022003c49d874f087e00f44a880a30056251c745816912660ec4348813f0ad6252c1038def0bc62dcc2738ddd019a037412e87bb01dd04fe1d8874f087e118c09f4169801e24ec21f89510e9e028c01e80110056251c745814110c2275c5be85e110c6261c146813915562efc35a85950d22195c591865d146603b439e84ad1c4e157c4e685928283050401e402b8e9e10fc01e89510ace00ac49983b116da30cc2ce895d10ca05a2015c691007a10fc5ca89150e9e0a34076802b02d2218c4c38aab0d6a195c2fe874518720fa20b4c75b088e11bc23681f104060dfc21687bd116203bc2f38ada805715d43b584d9090e1b5c32e4011801e24ec3a7843f12a21d6c48f802b12660b5c70887e70762240c48880110f32218423680b795562efc27485771a2500ae051800f1276247c0158925016e251c745803d087e2e6449e83b9002221840a0ccd5137a252c48a856b1c3502de3a7843f007a25440a0894f1a4624cc1d889d9186500ae01e891f007e003c49d874f087e25443ad838318422184431886513ae261c4128b7d0f3200441dd83bd15222aac71784e90aee221445487b31516099444182ab05c50046007893b087e25443ad874f13ae1e64375897b01462b741f9894f054a18bc3a9868b0ced003e4a880a3007a004400780b7126600ac492828902ba251c7458169122a067449e82f3076633544a5856b0436278c15e83cd0c66032412983db06063bd441f419d807a25440518011001e02dc499802b124a05744a38169122a1d5c1e5839d033a3bdc4a58d6b19aa002c43184a1130e37cc5b4415d8512005c16a875b0d222f24243879f10c62424237846d0f3207c4101898a8057254405b8933007a028c3ab800f00221a4401589471d1605a448a8ea71ada070449e819d02ba15a44a541c1807a1a4400b82f3076632dc66a846f08da252c101837f131a15ac2e5842d1212086c4588b7d04fa179c07685751de5057605189510022003c05b89330056251c01e869102d224547538d6d1d16005c3ab815d033a252c1038cd51bde218c43285e10bc6261c3fa8aab177e38bc73c84e90b2a22144728f1916e6389c0648b6882d3254405b8933007a028c3ab800f0afa077c49e894b07960672015c03d002e159c0e08b6d0b3a16bc0158863121211bc2368b7d03e2080c1bf8870816f028c008828d18ad00ce0868e8e801f00441f680a312a200f4219843b127a)) (q (ReplayFast.packedGroup 6 0x173e2e7894a8b9b17344a545cb8b96252a111c223129517462e8894a8f531ea44a5460b8c16252a2b8c571129517262e4894a8f471e8c4a542298452252a3d5c7a50752111a3cfc3a909011e761d783b30e921dd449e479b801e2512362c5050b5217fa272c4e50d89154622485508f1f04345f0478991660d123c3c83f12f6250a3bec70719c91bbe7d382c115f22862294c6ef0a5103160c180c48eab0acc3d8423b87661d8400b8a3705ae210c47b897b10ae275c11d475387661d840dd81b10b2a05bc5f68a36833f013c0cf474b8eae3bc2395cb1d08b20b42393c98712ca16cc5a4427b84f60afc0a98e3e86cf0d9c67e47258456186218fc31f01051c8607385b316dd1c7e55c8b9e8e2718cc0054129825210fa388c5b31e8514f628f8f0b0a791c362a183e68deb1bd4382c2191101053e62b8a7d004a1c144bb829d1272053c34647058b6e3482120c3c304810a8e3b88e8708a60a8c23f83950fc9110e0f884428df7011c0b542b792862a4c15b811b10311be61b28e528857289421546f5993211f422c8fa68ddf112c0238ba28dcb041425b431d89be111c10c8b0883830f4418e81c0874f0e9c5cd418f80120c5c1ce818e8db3146c2d187488daf28940418a7108f51b4e1b382ce8d9f179465485fa8d8f1d5c58a812d0ade3c92357cc590ab505063ad81408cbf16cc073865f07be211c4ae8e988cbf1cac3988b3e89d7197c27542038406253a225c44b129d1a865e1894e8aa315444a7469d9586253a34cc65f17051a5e697894e841308244a746939db6253a347c92f129d19d633a894e8d1b39bc4a7409f813e253a345c9d3129d19fe7c9894e8cf338cc4a746779472253a338c7d3129d0db632f836c87af0f5c4a7466f9386253a333c9a1129d1996537894e8cc739dc4a7463d9a46253a31dcb07129d18de526894e8c6b38f44a7462f9646253a30ccabf129d17de682894e8ba7197c4bc42c98592253a166c2cd129d0b0e161894e8b8319bc4a742bf857e253a165c2cb129d16e637c894e8b631bd44a742c5858a253a2d1c753129d167e346894e8b2f197c349457d8cbe268a168c65f05a10b4e32f82d28af719fc4a7455d8cee253a2a2c635129d14be317894e8a57197c37d452992ae253a28cc6c90e2514061d486910e39087e2ce821e89e700fc5f844eb86ee1bea274c5b3134d08f61ec87670479022e04584ca89cf169451b44e584ee22120d2c1a50711137e242847f0742289209dc75f027513760738a511621104e20983d8898711fc24284c1875a2892062c0c5036912f66fd83e08973011475044b78a3615b42a444b384aa210a1b0c3b308310ac600b851882830d8415880dd028112b61e48a08894f1d7c2cc877a881f1d9c4f441898de6238c2f185e50312220c2d485ff040a1ef20a3c11d03da051a191c3eb07c61d14207402b878a3d944fe8457159600ac19144a383ee068a24ec3c5165111d62d38a2e88e71de43c3446f890a11fc22d8b9c86ff099c1bf41c5889a071205bc75b16fa02dc3cc446d882e26e43be446b80d61302234c389036d03fe3bf80ff0ef9118e462898715d1024e10280390bfe024c176445f819a31f2101c62f15fd080671782030402221222ec0170766326a147c28f1dbd112e3478f9313e90aee53282bb0eda28f2223c48508fa08ac51244438ece105c550817302ea305a21fce691cd50d6621f835888833ecc21fc6bf143d10f61d88842839b0fdc1f981cd023d08f61c180131542105c3cc869f047a02bc613423b8706004c2248a9312862a843cc80ad047630a221dc14f017e35f221cc449076910de3b38cfa88470ec407540df81be304a175c68705d5104e4ae8412870f098c1c3442183f6397a20fc7730bed106e3ae86b70ef5104e47e8dde882325944c38bfe880b1dcc3a443f584c60ec4157882707b10ede226841703961e6a1d2c7a51cf901de35f807687170ecc4d243899c6e0c4c7ad4387807e2ce21c1c44b082a0d743cc437f83f616b435f87610f02240c4058839183625cc1b8c30506fa0cda1b7c4d309ae1ba21b4c3b1171d0d867178e0486b31a24630435381f22d821a8c69109b908361e1820c845b0a343488300839f073c44a4003845a3e9c001433584d60bb20e1c1c31a1d0c8636b871c81830f4c06043199efa25aa179c0d912d50b6e713866285af28dc4cb899485773cd46ea42b191ca0f6c066813e85431afc145c271112109de13a8e4684af068c275878084a324cc48f8915078630b2126c5a30f6908de1d883b3126908d632684990f61089e1d98b6e843f145429a421b84ae0aa431642178b4e0682106c1331505081e0838234840716bc361878284031d7c52b41f99a1a192a0f8c3bf1605077e36a878a83830aec129402b8ee600aa0d6c13d1a1a192c70f8646833b13e43f141698f96195a0aec13f01d2050613783e0827f1ecc472825d07b104f62ce8cf4824321ac658879681470fcc1fa82b505662d12044c72f0c9901861e289cb154e0f8a02fc089034500f66ef80d917a5003e01e80a31266005c007893d08761d9c1d9819d1296081c2b48cd510c2218c432886710ae275c4ac87f5117a105c55087850f321e6c73c81210d3e0d742f18c4b0bfe017c11e8aae80bf1ec43d985ab1109003e007805f0a4e028c4998779007a04e43b880611296) (ReplayFast.packedGroup 6 0x249448f8153058a07bc4898933002e06fc007894511660ea449e867f05fe0be4755844b076600b40248433010a095428d8b1d109628840058569129a092c33885f70cde12a437583ff07be032475943ff8ece20fc423885713ae21ec55087a1060a0c2461f8c4b091613120dfc933002e054c3ab82c51226251c39e800f128a22cc1d4893d0cfe0bfc17c8eab08960ecc2b3840d005a0954024843302320f7c042883f108e1d9c42b89d715de105c20a8145037e0c1418487bd11c61bcc3cc41ef923e027c3cd41d580fa07540f7436b8dd61572178c17702e6279a100c0451d5105ae3ad8e94813f080412a809f06ca1be4096875719c228641788a2b127a3e9c0b581630ac215bc0648025128e35247b98d6d00162bdc499891510e2030c769843308b6005c1d985a7010a1b1c2f083df0ece15d441f884710ae275c44f84170f4214ec0b986ed0de23562178c20105e2011c5d1840684030dac100846e86d7237c377420187fe0dac16082011f4e04b437d887086d708041b543ff8ac2027c1b2856f07fe10cc5d1845308ee011c49e82f7057a10042018f751966245406489230ece169c3d2895112362cf4294c9090f250ffe580820184020ea417b83010dde0ffc1fe848302c61a44294492382a2251a48dc5b3082114a61e683cb0786234c499893d129a05444a38f73122a1e944a88b11152a139a100c0451ad9027e04f852882fb1ff40be415d930e0574100490d92f62ef2330c2a50d021bac330887d8b4621f23cfc7a90f3d241e239861c91e30e1465348e58732054c16182f88bf717e410585fa91c30ea423d48df872a3e9a46ec1b5003e06da46dc2bf001517e62fc85fa91af14bc32b41df8f4a077a2fcc0910bf1234e3d4822f0905212e1d4884b0f5211f2425c7a91095221e35f88869183099c7d98b1b09e522d63d489f691670b143a548b18a161292350c231043a020c2dc82c30d4122b61e48f5e9157035c66747c18f8236d2454c1a90711229640b842a91332134671488784e2066a43ec52f0ab91abe3a383c90d5d21e6152863490eb10cc5de4873800a03e476c48718eae2e8c5d58ee8872f1ea46a942fd8586294a120c28d000e011425c824105fa0e5c169415d992a0572017c02f05d9219e2ca861c8853289421448658cae1c541ba8b8a8097012c71c4863843a17b430f4861810a028a42fc5bd0ae62e92425cba3046211ba41dc857088520ce0ba817712bd02661a783470132293a1c9c3930e3120b610e82310105209e0348cd2904b14bc146859f15c1077e03481de903f0abc01f84f305d6303c132837d1aad207603f851090331c6c38e86a30a55204615783b909e627ac1f940af8ec22662009c01304b2258434d8361082a072405787b08fef137c23e823114491f4e46d86f2825301f409445d3820a3acc0b68fa316a514662c685ee88e71ea4118821d0fa5102e0768f8c87bb05d406581a0874b0f0c3ab874886af16c428c423784620eb4240418585b613640c285c31ed507860998ed3018e07842f740698f36299c03487f70dea1b541d282550c2e174c2058237128e244c1ab8914846f185c12a87710e6a1d04771847303d61cf440881191a6608dc1ee883f12f624f441e893a902324f44a3891307661594710473d9462251a205c5d300d21fdc1d282550ee2102c49e893b107a21344ac8aae881701a43fb82d5074a1cd43a0812d0815174e2e9893288171034205845905a101a62e989330daa299c30b88190fee1bd41d282550ede1dc439f87410e7a24f44a383b30ac601a47a889150b4e0f7c4238aef113e36f429d8913090e0dac4088e670ca901a63b68741019203840738913122a18641108c7300d1206653385d312661b543fb86f5074a09543b88759046e185c49e8947127620647a88914903311242b18aaf01ce169c41f8847120e1b844bd885715de227c4a184171b7a14ec153817309222fea408cb0108b61b1a168c24505a1203e2f6861c901b142c3104807800a002414c47f794ce247c34886d50e7a195427a85f10f21185e3d286168fcf08c45d145d38fca34841d2829305060a3412a8f0b123e249450389130ba624ec3f384f30b6d1f9e50389130ee224f422483b90e820f944148aef1042215c411856701921e9c6678c190885174e53e85d30b6d1f9637a89468cef102c0928676874b003c1d28944821f065408746f58be20aea2c5c6f5193116262c4858a8b1f163c2c887488fc7087404140f1851a03c23edc51b1aed185e2e6879083b7185c31081db04621f4e04188810b721c6a051c75101450ed63a783b488db1d8423643838ece0e0a1dbc767076d13ce34384f285b7134c16d47d18e9e34aa1d3c22b074d10de3a78436881f1d3c20747cb8b8627ea001c07f00051ed63488bc08be31e943cd45738be215ca119c5f1046517762f885dc8bb717c42ed45118be214422f7c5f10bdd187e30f894a8c3b18744a5461b8c36252a30bc61712951886310894a846308c44a5421d843a252a2f4c5e9129516fe2df894a8b7b16f44a545bb8b76252a306c60d129508be117894a8ad715ac4a5456f8ade252a307c60f12951816302894a8c2318444a546098c12252a30ac6151295143e287894a8c0f181c4a546038c06252a300c601129517b62f6894a8bd717ac4a5450b8a16252a2e3c5c71295))) (q (q (ReplayFast.packedGroup 6 0x182e00789450d0234844a845ff855e17fc00789450d023e7c30584d90f52142c38e888108e618dc27a880e8c1714bc26a81688bff1a0415782a50bf33e7c31b8e270b4618d2140c281124917be557899712b5179672b8a071a9215e678583ea8a67355455745298f4e3d9228cc99f1249118661d800a85130a2449240a18a22118403f80a109e3297c169408b8122022a275c3b908922a82267cbc9124912d6034868e88ef321449244758ece112441e89c90f4110e62d2877a88431d3c2288ccd1c523852208c6890ace123c4b288c51a021042143c03f0d12159c2478d39099a21dc4b288c51a020a1a208c2870a6510361bd82ec88131d6c2b185a504ce01da201c51b0805101e06c8cbc880b178c6e143638a2e14544af435f86c60d7a0dfc1bf1275100e2b5843888031d9c20b81f11065029e053851081632cdc05889d102163b2a1fec3fd128d07261d984cf06121da41b0841503921ec21fec3fd12890ffe2b4891287fb175c3d642f785860bda105c75704150eae021893a85eb09c432742ef8ece1542173c1f308a2074a162c3b908921d9c20b8c93081d0b062d68a2e857b146c2b5854883a704743e885e503a50ac633d80fb102d0a8e29785b70cb10a3e4e688ee85171d743af8884850f1cb428b8aa5035909ce1de893084a30ef44e7420d8f5211fc23e821d1101082e1e68de883df15ac6e741e58bc61d945eb8f4b0bf21b3c10541d78a8a10120eac1e50bdd0556450884918b9015602c8055022f0ee42214113923e272c5088a4700660faa03dc43308f5010e3cd891f0086212a032c6bf1631010e02183d5123e06fc0f7891300ca24f43b38251081a07ec0aa820d128e10cc2d38913128e159409985230eae1d344f885e10ae61562032c0430786247c3cd8453041a0b9a021c91f03de06fc1ff879b00f6010c4a3891300ca1a44089811715ee21c43a28ac4822f1a441478af68227244c021806506ca1a444a382bd08b6100c1fe8401174611dc14785690016147c08989510abe178428c84211dfa031a089c5f100d2209c4768a3c80cb24cc4a68947057a0b04152884b0dea2544312894700ca249408989151c6e3bdc23d84331746114c03387531279044e2b48365002e03642d681fb1cbe377c74585e10eae23dc48189010abe233c3e688bd023231240a284b50bfd03de2b589da808703dc4a88913126603843ad81d50f5215942d2811701ee25440ea87a90b4a244c2b2893301c20b045df816b120623f412a8af71016226c0218e971229010e2d2856501c2149c0ca81fb0842044c2f08ca300860d94775887083ab03dc4a889131266038429382c1109615942d281d5090607ac71b8bbf082205ac48a8113120623f445c825515ee202c44d84751946140c17a881883ab16943ad81178866100c2008365167a104429440f78a4e24cc16089130be2284c0898287124a045c07b8272822f03842f882a3127a0a1c492828b1426245429382c101ee1a6424180a50106075c08b894d0daa219451083cf03a9045e2d38271022e2e02145c3b30d021a444a68625091e101a07bc5f1054624f4509891508662e8c04280f7129a1a4441386d50d323af42788b8b02d10a1e5b886dd190a2e8c04c80a505dd09ce3d2828b0fc6120a03dc91f037e0ffc3cd83ab126601ec4a381ef0e7a0a1c5da89130562114c49e83b3174609cc2f8894d0c4a1a0c2478407124a28a464286dd04aa0262158c93308a624f41d98ba312a2159c158894d0c4a1a0c2478a2904aa0b1417c42b18d2211dc17c82551cc901963418064850f0eac03d893303de1cf44a3891f0f360ffc0df8913075e0f2c6b6893d1d561a042b382b117460a1c3488681129a18942478407124a3c544a882c5858a1694425440784e228a2158cd6d075e0ac45fa894d04aa2962143c5951226251c39e85671ada3aac1e5893d075e0a1c4a88691058b1d84340894d0c4a3ce424786451a9a28a428a85170d6e1af42724287880e0d943a3873b08f6075c143857310be17bc2aa42878c1a180c1b2855480f701ec14342b1879e35b45108bf4851708c43d2848284e717c413942878dea2542139c6910daa118438e40f781b20ecc31282710d060f7c139883b107d01ee1d58933123e1e6c1ff81bf03de0a2c14384331746114c158807b04621ea4287856b0c4101ee492807b0b5a245468d822500ce06ec07b8ef71dda09e43be407b924a3bbc042807a8563114c4928ba31dde0214219859500f724f41d9875b002e28dc47b885713ae0edc20a83830f321a7c03d8b1d105e3ec40054287851624944998913080e04643ab84090e8e35b414382f7005a006400e82c50a96158415884eb122a17542e1888d12fd13ae06c844a8563182c306848285170a2c158894c88ef1ea4348850f0e361c7435184ea85632c74510869105f10a2e4998527002e244c31286bf0eae3bc449e83b30ec20a2c46188cd118e215c4d6884911fa3d4c3c080d901ba03342bc82b10fc21ffc6c0830719ed0a2e145893287572d041e1891f07fe07bc17b8a0f07ce0eac61c8019144d11be31c8a750e91112e0fd8e831bbd10365238c5687ff247c1d4879a875700cc69d42c59ada228c0128b6a8497211c422889f12da39520dfc91f058a054c0df839f163a3bb20dfc91f02a61d5c16281bf07863b0c1d58b64837f) (ReplayFast.packedGroup 6 0xe8c49241a5834a2492062c0c51249025604a892486530ca45ed4831927e2492100c20112490ce619c892487270e4c492447988f2249204cc09912490c7618e8924904f2b94492478f8f1e24920c7c18f1249201e1948806829f0ca40a7481998022492332c665124900ae194802a902739d449246678cce249231ec63d124919e633c892489bf137c492446988d224921b7c32906dd0d461a88924901f292c492480998be24923dac7b51249018603089248fef2a9c49244e389c6249231dc63b12491f8e4a489248fc3223c49247d197de24923e5caf512490636194818c8f5b2dc44924327864e24923c9ce2512491e266d089248efb359449247699aa624923b2cd0312491d7e55489248ebb2c2449247539e2a24923a3cc1f12491cfe479892487230e4449246fb970a2492379c80912491bbe516892480cf019c4924315862a2492188c31112490d061a0892480eb0ca403a431b86362492368c6d112491ba619486e880d701ac4924317862e24921cdc39b12490a76194829c85330ca414c4073865201ca192c32906491b9e4c88924869b0d344924349869224921a5c34b124901be0378924868f0d1c492434f869e2492366c6cd12491b7e36f89248dbb1b74492427984f2249213fc27f12490a461488924852b0a54492439f873e2492142c28512490e861d089248d8f00fc160844b0a123cc201cc03919a1070e157803f09e6207c1758c0f04ca26241c2837d0f66070c3e340cf819e2de234cc86912491a3e2198861144909d63b085b30a76228444d884911fa09d45c0467f81aa2f7213ac2750c82283213ac89b11fa225c1308275002e1d841d98a0d135a1adc35e83628cf7233445080e7188d086604082191f3519c62b6867086270c4c49246718a3626d461e800a83a3098413a8c26839f07440e74345868a2492337cdc71e0109ce1d8827304b20f62330c22f072f0e5c492427387620f644b5826904e63642322c3c71e9d0e8e37387a507460ce478a4635974611f21cec5e90c35004e2d4801285270a4c49243898e6a1cec39b86d8842310b44098210834b0e7445482251c6e0e240d283130306069c3c481f51146153439f84288c2b15bc11785d38a36174a305cf95104e328425a45cd9eca24f22a8c0b10825005600a846b8d12253221ac43308f903161ce8ef708d603140054413955e08ec2cc863885b329944a842478eda3cd20d4c1a902fe316a0e5c5b109b106ce2de85cd09b102c61d88412812b1dd411485bf030e06dc46e8067114900563058435055e003c4a282dd05b20a9416a80950f52005449e80b1124a0e8c3fb40b1927a1dd43ad800f128a1a040e58551016216542c387811206212441c8b47066e24cc18189fe8163251c05881b313fa24ca0d9c3b107b218544ae822911fa283448a40b181620ca40d98bdb12660a6430a824708e620b4380870f08aa0de230ac3b107b221144ae883711fa0cfc506804f05bd06ce0028f0b004a008449983b107b2257447e8a0d122a08a40d945518a5e16ec28e855109421964012854c8aa31dd40c240b186521dd429780b112660ec41ec895d11fa1e042ca863711ae00a440b84a50db222c2252c7a908e61c7430e85eb11010b7e48a8187036d072e49e86810d6a1dd4269852f0c6e235c0b48029030b205c36c40b197b6235a00ac0950c161d6c21a8575055e14bc16f82dd05b21a0415383b9089202c447b890312f6215c424883915262abc08c8933133e249420b816f016a061419f86b501de18dc46b87bb090e3c2c00a83c90a4a032406340b1812a182c21a82af0d020a940e5897b15261d6c00780b11289072e22483b9012a182c3ad843509a60abc297800f128a0b7416c8681054a1fc4418883f155e24cc4cf892501622a4c426884f10b2242c20b816f0396061419f86b50bfa235c785852502d216ec18641858892003c4a28055030a10f611489148397182c3ad83b908920abc2978681133e249420b816f15420c2404a84350aea134c00789450e9e0b7416c82a70556072c19f81850c2a11ca0e5c5610eb614bc34086b501de1b0c46b880311063c2c3d080ab039605e43dd87bd02d222ac2b88912830b11240278055122a16fc0db40b18f52134c29781190b4614842f4855d0ab216e42b5882d02d21ad438088670f010256305875b086a15d426b84d3055e14bc16f82dd05b21a04155843d133e249431a893d012a24540c284a511ee1e0c2ca85a50162251a252c5a30aa1061648a852f0d02267c35a85fd0c6e235c3d380291e160614252409588920ee43ad874f0b5a191407786bb0d86220c3cc8911121e215442e80951526105c0e387bc8c8b11243c188f71206215c41c8055067d18d60c68f0b13f910f62978681054a24cc1d88413122a10f41ec85750e9e20fc4eb86390c6a24f231cc95d11fa20fc42b897b07621d6c2248a3712b62a4c2d489be8c6b1f2c0c385e116fa3afc21986eb11aa1572306c5a51085182e21a84d709a60abc297800f128a1a044a887a5104e1b5451e8168886b1a0415782a50bf210d22ffc5fd140e18dc0fa88d6886b3e7c15782d90bfe251c30585a50eb61de4297874f0d020a941f685a30cc2157431a843d133e17f431b88d7171207d429188ad140e1ddc2b9843513ae3afc3cc85e1086623bc4e68426887b251c2d2843d1265)) (q (ReplayFast.packedGroup 6 0x1474297893304c615144818849173e24ec3ab84c30b2624f2186c51d0d6a14bc16a82550ca60c344998aab120621245cf893b0eae17dc3ce85c4861b1474297829705062744019854d0b0a0e243a442c98d0e0e242358f9f0a3a388c35a86870a5e003c4a280a70d0216f43a485890eea161449e83570be21b94489803f05920ffc386810b8a9223bc064810b023224542d681fb1d061e0a164c9070ad61c04186861b0aba0b2441645f19c461d6c49982630b270ecc6af854486af24f435a82550ca61534064859306ad16f623586870a5e029c34082d5075e1d042de83f30cb209242e28d2d1e15171628e8933053200942a6859510850fce1d7846b094235b44e88817127624cc488893d002a11245cf88fb07e516f612a82630cb236544994357911224ca053c00f0d02251434389510f4a0ac47ca86d50c16126c2d880a706ad164e14180328af704142b88d9e8a8b26ec3174539824e3c02292c5250eae163c09980c68a6f19641f3848701923d52263c5c5122909fe41d827f0a95130e1e5864288ff170c48a438b8bda020a147c5e9051e164a187c5c7158d0bc6189882d08fd09de06480d904eb172c15e4223882a105c187817711a9025613584330f36013c15889510a8a16c43ad8223144a24f455780fb107e0c0c04a897b0d66224c39a88788447143c1d6871881f70bc455740958d0216c42a2826b07621a5400b83030d661cd43b9893d155e20fc423884512f6215c43d87c5112622545788417054a0a9c0e380b50af611c425482ed06f61c6428184c7092603ec613408981ce251a027c7a90f35008e293804f107e0224064873d01ce245411185bf012a1874287879b04ea24f43ba8023030e10aa13ac38b1a160e5204ac5bf0b1a06d2044c897107e123c1588951132a24f404489130986003c2b389450a7602542d98914811314842f4856f11de04b46c7404f891e0ac44a8897b009e244c13b85950b7e160c2c0891501ce02243cd831d127a09d42b088ef023204b4549893a8113039c35f827111ba0224422853912da370213bc79b009e244c11780798ade0e72027c85712f6123c2ba801705622544261800f01c237d42b38945008624ec1d88155122a08a404a877d0b7e24f42198761132a336420b8893082a01e4422816f02f208fc0db87ff0f66013c13b80350f850ac63d182b10ede16f43c6443b8496211c422889f12da14dc32644258b721c5220ec71d0e32165c2dc43fd860e0c244af42b185621e6a197c43b057900c62478767065e1b0420081a901ca00c43df43d3905a184468e4395845e1212178c83f10ae13aa158c7a3048e396c30b84d88443189c35c86488353105420b830505e105764ac815c80470f4c1e88023001503ee2388cd11c51008e30680230be227ca036c39508f5008e007860d01f608844a2841d035203ec110860d056201b426c800f128a10741e28933084a0ff43a087450362109c01080230d52196c3c588df129906a62f881a88c1b003c212822101f60f141d7860d128a1074451859511c2248a306c00f044203ec4a28947083a11fc07d8221001e251420e842511c20f14499860d0f51228e45180230375107620e8a24924724cc48f88b112a118361d7891f12a2098c30648318e8a006c5d7449f8e8a195424f8168883b107475c442581f601ac7e18221037606c42c384251061244600b874f124d243e2dc873b0e8a0b0c0a9855c844308843cd48f382162452476c9ab1229238e5128426824b0494780485f9102234a31fc76110b623f420a84170f020c140bb817310bd03f606480fd161e24520a7c3a3029e326229bc72d0c7e14da3e9cf4b0fa5237e2f88271001e25144a887a90eb601de2d2807691bb039c65e48d589a220ba459c39b090922c6131884283fb245461a81fc84e723dc481897b109209ca404c6110e35172e2e5891486230b1c1888bea874720241d14011802224f21b5c2a506d510a63d4882d0ef90e962b584ba84631ea4118820c87430c3c1b0428b99ba0c5c1e8841f08520e841a341c384ee0a2a061ce230c5d01a6297806918ae29f41d280c31e15033e01f80cf038522b608181970a963acc62a834e8e4b0e441e5872487471b743c5800f0eda25141d18a669157207438b48a984ce1afc23141ad918a259468080cf03592296229877c911f18742f68880911b17a430e48718b6222d2434c10d08f21d146b840f9879203e46b840138766256c3b08a3700262aba345c5b905861a2a190c50b0641219e2b585bb0fb521962248c368ffb05e43fe87d690c30ec449d415581c216cc0aa853a90bf1ef4077485d890a026423e46c78b4a15a427388fd11363d7448088bd11ee275c42b875b01b63a74363873107051c36386865889871afc24780e104e2022464787310e5a3e4475d408984e21afc450889d109225b40448eba8463289411884c29097098c6d8428b9d923cb414544f18d7a12542d78df70c9901de2b18076898313c426084468e0b01f40f1843e89e311fc382844686db03647da42ff89e20bfa168c36d05a20d2229ac69101d9034e28b80d30a69203e451880f0a9909fe148827f1869203e40783e9052230d209ec48f007e159c411882912ca23142088d0115de04f46648d110b5e033c4af48138eda204a1dac449076920ee13f81f489ef13dc27d85468747) (ReplayFast.packedGroup 6 0x251c3d284b5129a136424782b10f4a1b6c2e28b1101ce228444e884912da17fc3a98d0b165a13f438e834f0d0209545f245ff85621e9436d85c51622228442488dc8b8b17143c84341836e0d0421344b7953612da2f8c26b1532390a2f7c26b0f810ad615a8ca68a9f2a6c2e5854e885f0c5c0c78187085d17ae2ca88a88ab7146c27bc4f70fb507560ea855a8bbb159c01f8d15160908ce0f188ee832b065411945d9832a1772088c195022101d60ca807480e306540384191832a06420d8c1b1122906de0db8914837306e448a41b5836a24522e8c5d11229173e2e789148b7f16fc48a42138426245210ac2151229019e033891480d701ac48a410982122452083c1071229089611289148baf175c48a40f581ea2452037c06f122917562ea89148b8b176448a4187830e24520d5c1ab122906be0d789148303060448a417f82fe24520d3c1a71229060e0c18914819f159c06741d383e6074a201c74f0805170e343881e89770f3c25d4525879e149227fc0e70cfd074613881d089ab113c27f433989aa0ce2092c005024911d63a684748b7b09ac33d458f8ea22042298c5630a610e562d3839485170a04145450d83b21c12277c751138d0906348824089d31cec35744a38a3e21ca234c0e709d1118e3ba898486230a04188418f87a2063a17ec15305f9026650e809881bf159c06f4351873e0d42053c631014d0d7639c86010c0a35da092c0f3024909ce00b827284af0d7461441a38b6a095a09ac757026a17b42ac40598342068c02c88328897142c74f441386020f9c00e89d087f32d442318898878309c42868b46877f1ad435f878b12a108f64eb88570766005c11e8994872b036c0fd81a285b7135416d43498afa0d22046c08d1d8d0e1e1cf81530401071e0e38c2485c309541708e1907d10ca61d487a907290c1e06c8c04846f1ea411b42e587061ff420b42dd853e0c9a16bcd8f1265091e1dc80550946110a121c2670c520c1c1df8cc904860b7419b42298f8e279c3d983090782321a025c881075a012a10bcf371229081e71482e4837720646a4882714d905f60dd8914829f395c6e54003800611aa04dc93312a2026c3d2814e81c3169c2d28915013725443d282470f4a31cc532400382fa24ec04d8947001e251434386811a42254400189331cae29f41038d49007e244a001cd2112a2251c07089130b16000c02783af1ada169424f884304c6388a070c52f0ace038410b8793193207ac1c34217946a013a001c0170eb6162c30c804f00060eb42d2847b0efe10cc22988f7120624f442b89d710920ecc16b8ae70479081e3ad893b0eae315c72b8a7d080e3c2c06487a71a9202fc2b185a71226297474e891b089624f439188b91a2e1b1a0bec00f128a1a1c04d8681002a34844a882070452251c2d9875b0a5e05f435a8f9f0f0223dc481897b1092250c5cf893d12660f141948d8282fb081c0be837b1a4225444a385b30eb618bc31b8255090e0fe448985ff042d0fe601f856701b60b8c1fc853a82fb34844a8852f128e104c2ff862f0c6e05a44898f0b090e13bc2b380ab0e3a013c693817c88271d6c10b42298eb6251c31e821786d224ca103cd2112a2081c31e89331c4624542978793018618dc0b4804f04aa0a0414a8e35001613d4209893d030611a2103c9151a4225443ad852f128e085c4998207127a11241dc8943109a21644c3841702de139c114858f020e03d47858c0c8b1f06d42e785bf1f3e05a2103c52f078a360c1038f0b065203d40c18f9f0c6e05a471a89ae842f251c69089510762085c49e88b10b4a08c22a9c01510aa250a2a4c94311f6263a23cca8f13f9085e4a188fb15cd05f63ad85a50efe240445e88f712060b9c40587cd12f615940fd80db1d3a166c6b98ccf042e36ec0be8ccc880f1ea464c87e704190fce203893286af24cc54b803d122a170c0d288e90bde24f2164c7871b69069648a893b12662a5c20980c5034a24f2053c6d108f1026e23580a7001e1a0416a89450d0e14bc16488d70c6e121c25083571266152404d86eb0b62389c28e85530f3a0fcc6b684c3127a163c14084bb0015163e499825505aa201c10484a9002e2abc421883f108e257473f885713ae21ec47e891307fe0e0c75f8e2f007e312c26243f388d61a0434382c90c6e0b54007894506ae026c2d88e270aea16e42a4893311ae095429780a7127602c448a85c31c6e03141f98b470db218e420f893c818b02c448a8413018a24f22a9c6870711026e2a485a30c6e126c25088d70a5e1574122830d00160a646b68d0b0db21c5c288809b0976389c35887e0897704cc28d858f0b12031c2a184ba8a9318dc25088d70a5e1ea425287151a160a642d182450ab912963d486370b7216c44168e270b761294287808306cf17ac2b5861a86af11ac34086870592235c007894505aa0a0c785803306ae0d9c1d2c5bb05790d9e3d4863711ae389c2fc85b10e2a22041b385ed07490d5e23586870d020b2446b8283006618dc2508c3513a23c2c29782d506ae164c1c487490b1e19d42c284ad0aa615222c9c03314f90d5e46b8283006618dc24d8e270bf216c453e830d86ce22ac67e42c988d61a1c29780a70eb61a0435a8e231f3e0b2402786ff061a19641f983570e1a042e28e85a30db216242c286e512260ffc01f810a86af)))) (q (q (q (ReplayFast.packedGroup 6 0x217a0bfc17f0681093e2e585711536093a1dfc3d1085d0e5e112842a80571dc44f9802b19d90e3e26a838c848f23cc2e58247101d0e062ea806f02f90de623b8215044a1d7431a436f844a020a0dcc4f903710c8e1a58347004201c217ec50505f906462928191018d0b4e0238a248547172c2b5843d05430e3c0be424f8a9e091e62a817c83c7060c0da41a980461c543078716822f112408b8497035106fe4ae88c717d1008e158895100463e7c4a68f1f0d6a16543cd8081126609c41e082a117421a240df4023809e1e6c0f18081129a008c49941e38562254435a85951c463e7c2dd85bf128e078c040893283c7039c783810d92d630141d540238b76008c4a340818f520434194823701021604212836f127502060868329123e02042ca82b103c504360408595056204344a385bb0226078e4a8875b1f3e25342208f1e821b02043a682470d6a1654158820d021a388c0f1824f12a23e7c489891f0eb616fc01f80db1e7e2cfc3c0884d11a21fcc411872d0a2e23f406781490bba333c49d8f310eae392c1c0424f8f520ea4348828d045a27b426d41e3821a1b2404086810d0e02043d4824709f6247c02183a910120b4a086c081021a1a0c4a6410d841a1ad42ca82b112a225343ad8f4081031ea427d82b10102043438581e309ae177c26e41e389f613640408947021a16dc15884fb0dd21984106859502a61a042c085830b7e168c4a881e30952244c48f894d0abe036c208803f02322f32106c5671225078e4a88913123e2534208848f007e392209bc913123e24f406d8c10821b04343d48081128e091c2ca82b1026e1c6c2398d0b1102078c10681e70c3e15844a8875b123e25342358f4283c7091c3d481370e360434040852f03c60a8c6068027000e34ec1f386d30e7615720f1c2470f5204dc38d888101020a5c19184fb0562078c2df8f9e83c714bc2ef83970b0a168c69641378f521c3c21d410d81021ea412384fb05620ea426e871b0bbe184426b87690a1a1ba428883010546007426d40818af61a9c04083c90d4a1b62040c5a30b7a15ec35286a70d92091c27d80810aba1ea42b5851b049e002c0868fa51d662a2436981e2810302042de857b0d521a9436686a70d921ea412386b50b2a0ac4340870b0e12054c2e0856b0c2a146c36c8863127604dc47783c70e9e180c005800d021a152c7d28c550152020c1bc843312a2244c48f894d0bd6099c1fc8823007102062de857b0d4e1a74331870b02a602041678cfd077d0206040837311a604dc07b45bd8af61a9435383c30db115ee27d857a8b570ac44a8457b8b7613621cbc1110c8a002a123c79b0a7e24ec27d86a309b216ec4a385bf0b020ac41cb86e90e061bf42ca824712260dbc2868510848f08c449e86b5056225443b080db0f0223f444d8903101623dc42b844901be091a29fc4070f350e5e29f83970f3514fe1bb820d0f350e5e41683968a2315ec25c80f10e263032286c28d0dd20a12169c3a90f520ac424183970dd21a44146891d09b60dcc00382d289bb10f424242a192a225344998b7711920a8226dc71b0602143c02444b585aa010a212c7a90b1508de117820d090a08dc440436f845e13ec158836f1f3e177c2b885d286df0ac44a8804f098224f43b081bb045e247c35a859506de1e0447b897b0ade187c38487010e1e143c241843f0a1a046404183731d020abc43e43239cae1ea410681d9090a0ea4503832300160094660423782c233041f5407d80fe01f4232823683c71c6c21285810b0612d4308850f0c12120c512837308ca078c2ac44b5884a160c38d824f103a0b3a212c425059e0dcc23e44258e3601641e38245084a10ee3088484850f253448f8287122510962ec88ed0bb50efe1e3824f0a7e0f9a0c5c4d903162f7a1ccc3990849093e61d824e8593253448f893d12760b2449942fd8d8216ac02e848b0fb10b663d282ba80b31bd402c424b819202962938e8b0ada04b4337854a8137112442b89d7070613ac0f8843706121ebc46c4089875213f202cc0590112026c26987a5096a0ac44a6891f037e0ea411c81ff0a220294242423987620ea415889470ac6123c3d286dd01fa08e427e873c84731b7413886b5087629aa07ec27109b9026e04480590ede1e94499891f00860e8c3c6878b075203f4242815b08fa076417e802b08c9022602c876f0f4a12d4158877905aa11ac04489470ac6092c11c80e501b624cc4a6809b12260e8c247893b09820efc1338d31127a216c41a84491836045a125c7a50ef2131c16c42398562251c2d382b10f4a25341d18267077e302a044c2b10f4a08e41258089128e158c4a68df50b7a136c48940898f4a08e4044824b898e1e4211cc6b50dba08e4064894d128e1cf424780e71726390c26388cd036a21240c38ae7127908e635a82b10f4a25344a3848f0ac637d41258239122513f65c9848481fb0ea43d28a7d1eca12141f2847d121e0764232405981fa016226dc84904732d0c2c5893a81fb1b2c3b687a50f15016627e84d90f4a251c25a82b109b61b6c5968f6d1302171467687410eb2253449e81ff123e0164634891280b3253415883e501fa225c450889d10ae202c4b6805883ff054c57d405981921e941d1894d07aa0ac409c858b1a92057c49d823908d6347c1dc844900b207fc0d444fd9266) (ReplayFast.packedGroup 6 0x3acc209408d805600e44a3801b0f3600c43ad894d011a247c2cb88c1088224ec2ca87a90ad6146c0f787db026a2204225408d81d600e44a382d5022501de0758039128e006c2e588f3057900e6018802b0eb6253435f8473129a006c015875b00621e6c09c820d011a123c35f840700ee24ec48f826708d600fc327813d1812303c46688cb00720df43e6887b17e612ac3ef886d1c2e1772046c6bf0d062c6438888c3119a101c03b897b0f9a20ac49d80cf123d01de3d483a909b900c600d879b01d6244c0188615128d00c600d80eb0f5200c411b802b123e000c4a682670d7e16cc5bb88fd118e123c327403180360ca2015c01b0b5500863db895f100205ec05e401b8036244c007894501d62534015875b004216b4018844100ee251c046893b013624f43a58f65059600ca04dc94d1476240c41c86bf04ce306c47e88c7101623dc4eb88570b5a07ec12181c507ba0dfc06b87af06e21f5a046c01b122600ac010803100ee16b44a6875b04ce28ec47e88c712061f3447f88f703f61afc3a7846b16a20884327803f07fe1fe417e8493029623e405688be80ef16b44a68a3b11fa231c44d86bf082100c607580e1129a00ac010801b12261d6c35f8472804300ac4a686bf0036244c075803100ee251c4798a7d12760234010895b0b9900864a388f3129a099c35f88fd118e026c1e2846b18c2193c31184871d160e2436c81d70a9a1dd4010409b91ee240c173882b13ae215c4bd874f0eb624f41dc844908da250c54986e3016a005401c82e4811b2534133875b0d7e3ecc4c18b5b1186233446386f10dda0e1417388fd0f7a1dec25385a9111501de01882bb005501963a7893d0772026a018c0eb001e2514015875b129a1afc48f8113128e10e447e88c7006209ec02ec7a713de3622018c113128e01944a6402b8036244c007894501d625344a887a500b20934018802b0d0a0232015c951001e25143d28031123e010c1d4848508fa00ac0ec846500fe0652018ca6503321db47ce401b81d600c44a8801b075624ec16a82bb128e0414052401b803600c44a8894d0b5a1d6c3bf88fd118e240c41c88f710ae1afc075805d04ce000c60d864f16a2088415d8947020a173408b894c80bb00c44a8800f128a03ac48f805d04f6352403b89471d6e05b203bc0eb001e251448f803112a225343ad805d04f6352403b825507d501764a686bf00ba0386089894680bb37844a64031803604e4007894501d60f544a6815f0f4a016412682670982162c312874d0d0a038449e893b077211242b18ed10a62230c46588d110ee215c277805d09d601543768030803703ac007894502ae006a075c0fd0eb6253435f893301d609c41a18129037e244c1f9883f108a25744bd87c5106e25b447e8c1b0f0216842da846b007e332468f82f505d23024762888506fa206c4f382b903da11440e7811d02e21f520dfc00f128a24cc07580fd0686092c3d481290eb62534117842512760ec416c89470ae211ac3ad894d0d7e09c400b8b9f0bde06fc41f88450b2a16842da8835121625ec4b6861b1836347c2f0886b199a224c7c187a08497253435f82710b5a092c2358b50849725346ef890310922e7c49d82c9128e0c1c48982d504963aea164c5ad129a1afc13880e7181504a616a875b129a1afc00789451f66110416488cd0b5a16cc49e8849128e0c1c5cf8913127608bc2b88128868703f44a6893308460eaa19ec9d7129a189c3148d0d117e1ecc3e9840485b31afc0738a0d132e3aea07ec0fd0fca2542164c94d04e231b41648e8911990b2606880e307661d9c4a6827118da230c4668857043620e419e87b318360c14221844d0f8d08d6432894c81fb25444a682b1126603ac007894501fa0162075c933046a03ac4a68689110d0aee204894c846b003c4a28951046a093616c8946846b254415882351276003c4a2895101d624cc4a687a500b2162c34289130aca322424a849906be25343128933127a2b9c1d98917107e1ae410d836308b908d64a880eb07da003c4a282d50f4a01641578343059103ae499823512a20eac1d880eb129908d649983ab001e251448f83a9129a09c415887a500b213f415d86251226251c39e82290aca20fc4238845113e25b41268c2b046a0d7e3d283438ee2066211ac85712f624cc1d8894d04e2005c49e876708922a4c20b89bf04a207c466c823485ef11fc2c681b4853b0fac4e587f6834f069c213429b8212002a10cc39b09f900862ea84d880372e4c0b083e51eca0fac1e3829d003600840b1817d0362161c0ee416d8ada3acc14d821902da2e7417b8fa6867708541b7433387721114051425f820e002a114c93307561cf453541998f1629942638e5a81fb09c42d380fd0e620d0a072c29b1d660c02046c6251dba123c450889d101625b4768864706660e5202ec48f0b4e189458c8dab1186233446588c70e52145428b88571072227c58780e500ba0ff420c8415067a06640b9835f04be0cec046822880bb017428284ec867b0cf40cc841889f32a1c17f44d7854a0fea109c213030206d21a2c07106890d0e2b1834289ab0e6c21d4497857e00ca239c0db0b66159c2478d3c887710f4240442f8c021c62215c5c7101910461068d4e87f32534235848f0be10f060dd891286832534235848f193e192a094c12908a6)) (q (ReplayFast.packedGroup 6 0xfe2030c01b001e251404080118036017c0dd893d01d62a5c499800f128a08bc4a680e70022211c422889f12da02b449d806112a216cc1a040ad8036017c0dd8933015a16aa075c05f001e2514194891e815b2534073898f0b6620fc05788570d6e1af405640b782fe1d7202fc05f0a7e24ea02fc00f128a1ea4007894500be10f400d84df016d033e0be81b500de01ac0c1818709b2045c00540b7803603ac78f8023019e02dc007894500be10f4106888d0a06041a075c00f128a017c21e801b1a16120406782d507da02dc10681070a061c6438e80eb0b2e173c2df81ca820f244c01f894d091e11ac16a8287099a16bc43f88770f9a06b2075c00f128a006c685861d083a17b423240cf801e251402f843d003622cc48f40b78036003c4a2805f12a202063d285d10e8d017e00789450462253449e808100be24cc6fa891280bf24f405b8767129a006c1e0847300360f0406d800f128a24f405b85b30102253435a86b70d7a101c49d874f019e1fc4402882101d6216c4278af11526250c02f8015054e083466d8ccf168903ae00d83c1001e2514203893b019e225c2d980db1186342c2758303068e09541a040cf877211243a78767003625ec42b8af112860a9c11140b78036003c4a289510f4a204c0d98746810325342d585b3010224cc0738995015e20fc35b86bd10ae02b41d540818ece253400d83c1123e11cc007894500361ad43d48080815b0ecc3b3801b08921524275835b01d50266148810707d10206142839b0f5a026424240618f4a11da020c79b00c208bc1278061084a2534020801b00c2033c2b88081126608bc49d8db5107e215c4bd83b10f5210ac3ad8017152e11ac01580ad0b2a16ec5d084d90d6e02dc49e844901f6250c57880eb847e088a05bc77d10ea199a056c94d1b6a20fc4eb885712f60ec43ad80170036186c31085e10a1e029449e844901f6250c57887a1047e1a7c111402b8d7a00aa052ca250ef902060828a0704fe0faa030c04105aa149c00d80b7126603ac09087a91a16018403e8e8b0ad602942dd85c70102136419183d3062a120423280ad0465018600d80b700c224ca090ca7d103200ca05bc01b024202dc093c7a906f102de0208913007e2534135801708d6049c49d8231127a2abc224858f107e21144ae89d70f8a23f405b833482432534020826b08d6049c3ad84670036244c06c803f07c220fc423884512ba215c4eb8aef0f921f144b688fd066a0ba41528355025204f449e805f0b6a1684090862511220aa478186b710661344601836082430ecc4a6826b002e048202fcd37071a07dc02f41218eb6253456b8de71c0e0edc35e8120827b114c1e587a90efa10a40f586f302861cd464041298082253448980d904d60f8441f893b0462100c49e41278036033a08bc773031d044600d854709ee31541a640fd87ee0fc41de842081d7006c21e824681c32e040ba81d0819f25443d285c90e8d02fe77e829a817b0efc37d87750ee6026e03784d880f736647bf8dce8083247c3cd804100f60d943d48571045e10ac00d839f09060c7404f851b10ce3c7c26c809b015a25044778f1302561192056c01b03ce180423283770725026e21587da808316ac1d580430226010403dc1530f52006c2b5809b10ce3c7c26c85b10cf1010649983b112261d3c3d4801b073e1d6c4a685270c4a1a0c1b2807b05e6036441f8847108a25ec42b89ad0f9225b47818041127a1a3c3cf82f103d6109c3e5816f033d01062248a931286105c08d82b302ee010203dc51b0ad61ea403d409b8f52171c28581da80f7172c21e82a30856186c310835d1b6d01765d281d50aa9008648f894700ba244c04683ab0aca1d3c2d2800f128a006c1cd875b0136054c01089330fc609ec37787a7003207ec0888523017e15cc0ad88ef00f63b5a010c947129a123c04689470b4a253402e89130aca0eac1d88763003608ec3ad8b8f0e7a0f543a78d3f1eaa1adc35e889711422124173822904c2190465c802081370174021801b129a18941b28573013624cc14284e907c5026e4a68947091e0eac3a7808d0b4a0174489875b00360f5439e83b1161634fc44b88a10d6e1af412889ad109214542728228811b254400d800f128a01de3d283a280bb247c02e875b003606ec4998017001e25144a68947075616941d880770ac6123c1c38153177e2e5c3b58d2511ee23f443b88b91212144c28b85a310ae226c3678b1116162e4c064875f08662df43cc85e10dd61a4c005812702c632cc2af802d144a12a449e84c50a120b9203bc01b037624cc1d583b10b4a1d6c00b894d0c4a158c2478de1177e239c3b586b70d7a23f428b88c709ca3b4202ec91f0756254400d800f128a0e6c0dd8933129a08e43a987a50f560ce410c87ad116608ac52783228073149c00789451d1605b2018c91f14220172015c5b5091621043c0401b81d6006c3cd8039128e023404d891f08d62534133802b00ee00c43ad86bf0ad6146c2d180a50b2a16ec2e385eb06b21e045a884d9109a189c47b890311fa215c41c88c71836193c243848b0926152c01983c703ae24f460e8401127610cc1658d7e814b15ac3d4855b0fb62034285821d105a220420e409b8f520ea40a9827b0066026c05280810c1207fa052c0331d6e15342258413094607d204dceb70a96) (ReplayFast.packedGroup 6 0x18f43ad84eb082e0c24182800d109e242c21b8189081d0036000816f0b6e250c54982a50232046c2fc84ad0aea002c00687b0805700042db852f05b618f41e283e91e1606342fc84d91f3e16c4186401b80021ea42db8e231a16129438a4011800204e42978933123e167c562828d13a20f9c24b8da6800301044a3879b00820234028801b00560484499804300021be44894001929a09ac000803d002101463cd802b00a2020448940518056253400d879b024224cc021826b00020104008803d011900ae02089471276253402889330f3600040208011005609ac058808c80571e6c030891f00a224cc1d8894d00be18944888001008200444a8875b0b5a377c47388f7120623f4289885713ae212446382f312261a0c781806b127a11241c184eb086e103c20b86ed02ea074401588be80d715b43cd801b0736111c049810302a209e418b806b022219f478f40938f36006c1cd80e51d5a1c1c456405f92761e6c02889331222017c030895080bf0ec44a680010082004400d875b1bbe23dc481897b10ae275c4248db505e6244c48f805f127a11241c184eb086e103c20b869f1d1617840ba80e10ada23bc071811904ae08fc1fd405f8036199400d8387186a1e6c0a8816c80a31e6c020893b00a2017c046c24d12a1017e08980010022017c49e883d156a2d9a02fc01b02260abc1e08011000207ec1e2856900be1fc441084f305c20baa02fc01b0f1e1e6c0008011129a044c1578d0b0eb61a14312874f078225ec46789d7123213bc378805f04aa09b412d83530f5e002c7428699062e021436f834480bf00fc02f882905d1014649d808d00360f040898011000207ec2d68051127a2d9c47b890312f6215c4eb87cd1016250c27584370ff20f7415380d704ad014600d83c10226004400085ad03f61e3c2358569007e02541a9825500a21fc441088b71ae6052c1748093182902563cd801b1a160f143c7800b08c21a6436c87751e3d01464eb879b0036000400885ad129a0f04685803f0ad21d6c3a781fb0082017c48088291196106c3bd82e905da1ad435e82ab054e1a6400580ab012a192c028872f0fe635cc19e4095802225342498ec50f5e2364202405193ae25ec00080110b5a1d6c4a6874f03f6003c020801b0c961cbc19e80d71ae61ee43fa805111761b3c1c7405f93ae00fc0088569000216b43ad894d0e9e07ec007804115de22f43fc8d7319de1b142cd89a90196017c462898703f2106c76283bb117d020604f856d025a0494346867280d70c5c13c8346801300dc26440018f36000400d80810bae1d4a000c95100d6002400d894d012a02040908001126609ac299893d017a0202000c94d012a006c0358121126609ac05d86850336006c0358121126600442d48599129a025405d874d0c4a1d6c00486b50d6e000449e8d0b08a6008423d4001929a2214056883f13ae215c268882f0f6e010400d83b30706117400087dc817701044a380bb012a2534035800900360484499826b0a6624f405ec01b0242004405e86b506ae3c7a05ec01b00ef114c399802100ee342c05f8317084e06ac1a540bb802200240408569129a025400d806b024224cc1358009017a066c00885a90b32253435b80bb110a02b42f9886f108e12ac43d8cea817b11ac04a40bb802e00442d485990eb6253435b88850f2e2414056c26b097a266a04ac04300d7254449d8011129a006c004808100d6044c499891f012a342c05e80bf0136085411280210106289478f8313030e109a04dcd0b019e01dc366831b0696019c0d788e2812b24f422485510476166431c823d08be23dc0e14077819e0e0423f84d880d72544040801b00ee24ec4a6826b07aa004400d8551127a0b5400d8011034a175423f8d0b00d501de499803991e60a72010c215044a1d7451280830626069c1a540098012244a000c00101760e82004c02100362e4c04f839101022a6c53e8d0b08f611645d1845b00ce05f40d8847f0326001400482dc804300e4489802101022a6c5c9801b0782254449d893300ee247c10c875f0866025449e809b0b2a15b4150409b929a1a0c1d880110eb61d343128a3711ce23dc47e897b10ae275c46384170f0a1b8c78181c701761d541fd409595362e4c0678a2508fe019c78f873f036101de008893300362e4c54d838105aa2a5c0d2855108fe342c49e806b89b23c7c18d8117068e1f84035829e80430084040891300362e4c04f8a9b0e4a29f4685847b08b22e8c22d806702fa06c423f81dd03261a3473183268043008401cc9130102175c25b402180ee244c0088021153600e448f407780360f04499893b12a201dc48940818082251a03bc01b002225341358551127a01045c98947153603141c0847f0cce1362030c01b00ed0106020808c80bf208c426874f0022006c049838f040d0106020852700420042020c8150023004402089468023003c4a287a90036003c4a2805f063a006c007894500220184093893a80c3006c00789450022017c0dd893d01d62a5c49983b30ece08bc4a6844900c2254455780fb046a20fc422895d060625ec42b896d11fa2a4c27887a91a16120404087810d6a26fc04a834b0aea026a040c94d127a006c02f81bb126601844a880eb152e2abc4ae88fd108a25b4278883f12f62a4c42b844900220ecc3b3859d137e))) (q (q (ReplayFast.packedGroup 6 0xc4a383b10b4a000c0d2808d1a1612cc00d4045926625440018947146a244a018c003128e25442d281a705aa054c02f822b00ca01dc0188103127a011435a84870ec2244c3c0856501b623f444d8f5480bf25443ad893302a6000c4a385a51276069c1b4819f02ba28d45df884d122623dc2d18b9305de017c49e408180e6020c0c081b6808b000c0d980f105860afc7d3800b020206b40228b9d0256058a03bc0650355017e0a988e10866289444982a5133900a61d48153035a236c094401b822200460ce834e80071e6c02c8002801f35b433b40038f3600440408002801b0bbc47b400380c203843ab83ed001a25441d5879b1226003c00d802904c6000c0d387a9004606940ef851d007e1e741ec88450f8a0ba4152825080530fb41d582d50f360f540d381a5047a04240cd401b87da0eac3ab81a700361ad4555890310922b9c49e805f03bd006e1f683ab0ad200fc1f683ab04c6000c16a83d50eae069c0d2819b018a201c24380290016066416584a9039e132428d879d1675003e070800d12261e6c4a8801b011a003a01ec5950b0a175429984d90ee624f2007c3ed075600fc2b480030f36003c00b81a7034a030c0628255090e00f403b893d07662abc41f8847108a215c4eb887b0f8a1e141c18ec7071a0bb2084c0c50bee201c0fa40f3879e146c07981e0820f032c0848b6881e7002c23f8efd09762da2070c01100c301643cd40118f362544030800d07aa24ec008822f0f52006c19480e10ae206940d3851b02960a6412482450db2073c2c2807881c306940d3819b036a02ce0118078802300341d8875b00220954058ce7f10850046061824b120621245cf891f0752069c0d28107048e00440da810305f20c04472851d057e011c7d3800b010603cc091818b02ce1d042a08c4511c101860308950813b1ea40d281db0c36143c1c540978a3a061c17b88f480c30184006809704aa24ec489809d016202cc070802303dd02ce3d481a504aa2d1c42287c5016606943d48399105a069c06288b503fe16c4287813d010616ec1b340b3923e08f4001803f081a1c5204ec25512762d1c4ae88fd034a20fc4eb83b1002e069c293884315561ad4062809d087a02cc3d485750aee0e640e78b7d19fa10cc3cf409d8196257447e81a71c1218e449e81950309025e030800d1276244c04b82f312ba23f46ef82f3108a1f140d381a50336008c3d4809d123e000c131803f05d20a941c482518aba15ac38081da813b1ea40cd8023034e06940da81bf0ad60e7204bc00d00c224ec0cd86b5012e1c7c48f4097834e069408180cb036a11fc28e83a904b60afc17d8049013a025c16f825084b7069c0d28103019606d423f851d00160634128c93d034a1d6c0d3824b11ee215c4eb82ef0e6a0b12030c00d12a2030c0ea81a5034e023406281f50036095449d8551016224f477e8021013500360068061126500067058000849f1c4c000424b8a8a00020a7c14f0001091e16d800084870c3c00040a7814e0002105c20b000109064188000847f11e4000423d894a000211cc49f000108de29b8000846b0a2c00042338a020002116c535000108ae24e80008187030c000422990d2000207cc0f900010896296800084431a2c000406980d2000210ac321000108263868000840f0c440004203852a00020dec1bd000107e6144800083db35c400041df9f3e00020eec78900010766149800083af179400041d5850200020e8c7650001073e2fc80008397288400041c783be00020e1c241000106fe3508000836b102c00040f181e200020d9c825000106be29e8000835b12e400041ab840600020d3c52f000106962db8000833f18ec000419b8c5e00020ccc2090001065e2838000832b107c0004193845a00020c7c351000106265af800082ff1ed4000416982d200020bdc697000105c66c1800082db184c000415f89c600020adcf0b0001055e2fe800082a33034000414b832e000209ece27000104a61eb8000824f2474000412592560002090c7d10001045e72b800082271e4c0004111899e0002085cbf70001041e56280008207196400040fb84fa0002076c297000103ae141800081cb126c00040e18ca6000206bc6510001032e2508000818b195400040bd8cae000205dc65b000102b632e8000815718cc00040958c620002049c51900010236711800080d71a440004065851a0002030c0010b6e0f0c3b287570a5e149c745859305060b2c2fb825308de27f42dc832480bf147426140559a820002006c933001a244c082802a80a315b429c40338b5a24f422483b90e9e1d6c47b88ff10ae275c02a84eb082e10dc1c1840f0dc60c240ba888318960194361848d0fb100ae0008a070af100360068950802300042db80ec801b1e6c00889330002003401580511cae00ca028c00105aa19141d287a9000216dc2fc8f9f07320b3a015c0010a5e00ac0198283078e16dc317840b0cb21ad42a1810a8057000449d83890b5a07ec3a7875b00060b5409c852f007e0ffc02085b7005624f422482ef13e21fc44028821116e23dc2f18d7307ba303c36287830d76257a020c63d000100364798275000223cc322893b00060b5409c852f0b6e18f4015893d07120bbc3f88821116e00fc1ff8cef181e003442d8859109e24244a1836b086d003600084490772) (ReplayFast.packedGroup 6 0xd3c065834700ce15f402482fa809b000c3958be680970dd4295404580860b5a020c00307720abc3a887610b5a2efc22488f7120625ec42b89d7043615fc41c8e81038a105c1c18175023e1fa43f687ef0f5e10b40778265183500ae15782731bbd00a66ef89031092363a006c4530019009e00185a5055e04e43ad82730efd00960018751055e23dc481897b0f9a3d2407e401580be1d1405580990015003e04a84d8800f0f2407a83e48007001c00780690f36000c003800f0786053a001c00f000e0f0c0e88015004a010c16a8757034a013c00180ed02b6013458e82cd105a04bc28783ad0152085403a4003801e001c00181a71a7605440138102804b25443cd800f000e0f0c0e880150006251c2b185a500860fb40d38ddf034a23dc48188fd10ae275c3e6889b01a608dc07580ed02b62f9c29181330866114c22d893d038a07c401289131a920642012c56301b607ec01f80df155a051200acc5714fa03d40ad400f8f3601643cd893312a2005400780290056001c5d1822f034a013c1d6850f0e3a008c012402b801e24cc4a88015008200a623380070086098c001894707da244c39e8567007e31fc566883f108e211442b8aef113e1f1441b85dd0292087c08c81a50eb600cc00e802b05c610cc2298029127a1b0c1d989be806716cc32f86e10f2a03ba015c0070086000c00e82e3054a13840148d6d0d6a08e2014c337067e0d6c0438ca6803b0df4478400f8f36001c021893312a2005400189470b4a158c13180170052244c3ad8bbf001e05ac47b89010866114c5d180e701aa215c4eb88bd0dc624f404286cf07660b92007c0070eae003c00189470ac61694021826302d603240738b93000e0694096801d160100563cd802b00660052020c007045e1d5c007812d0ade39a2019c425000d00560038043122600fc00189470ace24cc39e8467005625441f6875b002a10cc2298ba3127a02141d98c9716b220fc423885715de227c20a84170bba052410f80b5005e16cc39080df1e620c2c655402f8ff6083a00ac9130006251c2b3893312a2285c4a8875b0006251c4898933000e00ac00b843d001a24f464b883f13ae00ca006c43d001a1ccc78f84d90b9e01bc0db80b7002a033a015c79b12a224cc02280070e4a24f43b083b30006251c2b185a5002e2efc47b88fd10ae275c44d83830f0a2484015843317461e643718aa1010a1a7c17280e71ab500ae02280070eae003c10180c28053000c51a8946804b027c096856f00da01fc21f401d8482058a00ac34f004a060c08a400d8796114c10b4007801a0ac43cd8015003a001c014800d045e000c0d387a9034a077c0cd816902ae03b40ad82151a92012a014c4d300061e6c003800d045e069c3d481a5016605a2004c1610055001e3cd802f09a6000c4a389130ace00a449e801d123e24ec4a8875b001a069c0d281690d6a001c2d980db0e4e04dc3c085a30bd2148442687f310ee0464481855f160a154c2548008800f003400a81a709a6000c0d281690046024c3cd87a90052007421e888d00fa1c3c3808481000e168c2ae400789a60dcc1678007010100a63cd8029005f003400181a70f5206940ef8169018a0e64285821509ea20b44474029802a0f1400181a7034a024c0b8818d02b5007600a801d0f3500564a8893300520184020893d123e01dc49d844907621d6c001894700f216cc073898f0a9202bc41f884512ba0aac153801510ae1f1427584170d3605d40bb802f0446309c244805b006e09a43e1402f84c618fc361832d005e0ff203cc1df034a003400181a700f2173c0b440798f3600343d481a503be0e640364077927611241d8875b0e9e000c4a389130e7a325c65d883f108e047408d897b10ae2bbc43d889f15e2250c20b80150ace2c1410f800909561f7c4368ccf19f100262b3800901163072036c82d0ade0272030c933008224f42698003128e1e6c00681a70f52069403680770b66039c03080ae80ef00343cd822f0b7e01e2036c93b0892247c0018947001a244c39e8c97197620fc4238119023a046c4bd8aef10f6168c2f485210abe250c10684a908e2005458280090996024460e40618d6a05a2020c79b001a08c2014c79b0052054c00687a90752085426c81df10e100a6006879b02a61ea41d482150006069c014802302d100a62d1879b005224f4499800d00821ea40df82d5065224ec2248003128e0034489820d111a317465d8503107e211c08c897b10ae21ec2f485210abe13ac0f884a9060a0adc2488035098900a62d18003128e24ec499800d02a60ca44898c5d108e227c106873d0f52088401485950046160c2c0853b03fe121c2878609015a020c2ac8131039500a64a88933001a06fc0a9893b0006251c0d38463039600a40818913041a121c0ce815505bd017e1e480f503d9007603281a702a6040c00183a902a200740c9401b811a006a020c1530006069c3d48112801312440044033834a1ea4685808d09022e9c38a403188aa01b2006c0610f36017c018891f0006251c4a885a5127601040068bbf12061f34019823f1642244a006c93b008206940018947034e168c03b893d001a139a03bc3c50006069c0d2817101d6056c0bd87a7031a060c3b981df09b2031427a81b880bf00c448f893b12660ec4001894712a21694458893b12a2)) (q (ReplayFast.packedGroup 6 0x10ba006c0031226010c01f89330d0e0004233801b128e1cf4106800d04c62ce45668847108a2bbc3e285dd003a0bb2006c0010f520234685802b001a116422d8ba30a1e019c1c9834b0d5a1b9a00dc0030b9610f43d483650eae15ac28d81ef057a24dc03d8621085604d405f85e90a1e020c44082c709b2077c23786f701ae1c52009c0010b56000c00089331276244c009891f004200fc1d887a9003608746b383db0eba20fc21a890c8043244c13b873c8037000c4898013123e00fc49d893300021ea46b387688027000c499893b0762244c00b800106ca00c400981eb087a0bcc06c883f108e25ec4678aef003600840118947041a0554390814d1cf20c64013872d097e12c405183ef0cd5008e2b5832f0aad00862f4860703be08ca00dc0230c2208ca009c00300621d6c499893b0762244c00982f301b220fc423895d12f62bbc44f88fd0036251c1068155141a087c0a38027090e1244244817f01461aec22789e68037000c1d4800100d6085449d83650ad6006c49e8a930f3e046407b855703ce17a423281df1e26136200dc0010ad6006c512850f0466008c310401b800600042b583a9042a0d9400d80230b7606a411984d90c021dcc3568bb90aae2734218401b8a3615ac15e862102da186c61e810f0a1e0a3c2f680c1063e1362009c2d5075200c43ad893312760ec448980170002119c0098021128e1cf41068c5d107e211c422897b10ae227c41b821f006a24f42248a930036336420b81f1023605e401787b11006014c047826f01de0cfa01ac00318ba211c577883f12f60ec4233843b086628943478cbb1126021473c811d056900860358020806300043d4402b9a1610ea014c0031a1602343d4806b031e004c04f81f90402085428782f900e20d22013c1f719d100862b5851b0b9630f430d81fd0bd202ac07d81b480271ea40c7850f00d6086426a8ba30025006e001893307560ec4489804506322d6441f811b007600d44bd833301461ecc1f7825d0c59004e02480128003071c00180010ac625442d2875b12661d34233801b177e23dc48188fd11fe240442b89d71092226c45e86cf124200a409c802119c2010c49e82630766086c1c18b8101ce03a459281e5039217ec3dd87d712be312c077848900ae1f62010c0030b4a2efc48188490ac600a447e889b1242240445e88f713ae233c42b875b0e9a24ec5cf891f00d60ea401080e702d604ec59e8f5504aa09bc12e872d09120be44af82a50dda19b425786688043000c1d881390e9a1b3c23381e5004224f422481f1082e13fc3d8826f07bd00860018b93006211ec16982fe803700042b189510b4a1d6c499808d00562efc47e889b0036018c010401b8a4e006c49d8027123d00ae000856312a21694499802996da244a010c00319c2342c04f8b9308f62e8c22c845b00ce1b9c168815f02422c74005401b800601ac1d481f902fe023417c819d0691004e1d4801a80031f944a3800100261be4001401380020fb449980290026244c42583aa8027000c009800112a22a2c1f683ab04c6146c3ab80210b2a175423f803d1086003c1d787488043146c48983ed07561d6c2b4803f008e0324010802b0415011e001826307c22ce4422895d040a07cc3e288fd05d203fc15687bc8057000c1318913007e15a43a68b69032e121c49e83b315ce14cc41f884712ba16642d4885713ae21ec47e8383076e3b1c71789e6804302fc0104029800224cc1f6895112260eac014836d0fe636f2014c00306ca1d5c01580bf0042175423f802909b100ae3ab851b011a342c05583cd046a07541058121040e0d3c3bb833b00ce16442c48ba3010631c40f44029801e029c079800a8043000c3ab851b06ca041c5b4800b01ca35b407981331da6003c2c680c6802712d4000c24d00060004009813900422544499893b0056247a010c0130002254449989471276247c01083b104c602c2010c021127a39fc11d4013800200a400989468053254448980291265004e0018951122624cc49d891f007e359c00182af004224f441e844904762954030884d10a617d431c8859130e2bbc0098e58804302340108235017e026a000c001128d006e0fc806b00350006001804f00d60ea40d6800112661d341b2895112761d6c6ef83b111ee25ec42b89d71d1615b4023893d089213ac2078417060617840b785550aae2ee447587370232072c00584d704a5011e001856d00d60ea402c81ad06ca011c02e87370e76091c03a80a10bb20e9c5128bba808f15b41d4806b0ce205b405580fb07a2297c0e080470dad0006027893300d621844a8875b00060ea40d68b931536238421984f9008e289449e80590002072c28f805b0b2a175451b807311ee1f3c0d8405b82fa153407280728003000c27c804715360be41b98001010606d423f821280b3000c04681f9068e15f417c404f9266013c4a8891300530364014404f80d624cc16a88610092254449d875b00b2016c02f804f1279017e489844900c218e402f804480c3000c3a686e314c2382202fc0cd01ba11243ad8639028204fc47b89030ffe215c0e98ce680b716542ea847f1086136412a822c80b30b5406480bf008a02ac07d895d114e02f2027c10716d2205c072804f09b208b47a281cb0676078a027c197030e0e5c04b404980060ea4046817f03f2) (q (ReplayFast.packedGroup 5 0x40eb8003000e24ec48980050462004a002c7a9000202340ec8d0b10b9000e007800700021ea448f806500d608b409383a90326000c26d80050032090411240038096000a003c0070012002c49d801102720b54000823f127a00340208946801b000429381051d1615b4092814b00a2056a004c0010012002e001800d0b5a001c005893b12260abc2b4801509e60bac2e18265066200943c1401592fa208a005c003001a001c000836503b224ec0468d0b068e0d3c0058573033a13a408580bb03da1d0c6db400b80020f040ec80f90452146c12789d1001602ec0f683170a86032449e87f9076a1fc2006c001000e24ec0068913022e14a4009c003055e24f441e8449109a21442c788590f8a13ac19582ea801b00040ec801500720234685800c800f003c003401183760002007c0030002247c078806500d6070c1278151001604140de83c70411001e003800f123e24ec489800303f60ffc2d6875b0e9a00041b28065045601ac09382a5127a11244f885e100223a0408c85570ae606bc2af87370e760822008c00303f61d343ad85ad089227c41dc884d10a6213c42c88bd121613ac1c181590581003e00081d9011a342c40c81d100aa0d3c1e4801f0015001e0008007022e056c12f83ea801b004405d4001801a003c0008424801f000c0008933001a003c49d83b1045e04e400b8467056225443ad80130652247c54582af07ea2e7c6b3838506fa20fc423895d005a00dc4bd87c911fa03f45de856f023211440b287c704221ef406487eb0346073405a80b9034226b42d0862b1115004e001800f056225443d4893b076208bc014808d1a16247c009893d0efa0294219845508ae143c5de8393109a14ac4ac831b07b209541a3401380061d6c1d8883d089221344ac885912d6310c55784eb082e038c06888af04b2095c0b981770bce11d2007c7a9001e004c044891e8027000c49d868707ea2e7c1bd883f12f62ef4219843a801f000c3d4893b076208bc014808d1a1600ac48f8433177a21344ac885907b209541a7834700ce0c0c0528d50801b00042d580031226004c021803f12661a1c1f68001001a03640078947041a11a43f985dd0292006c131810d0066211c44f821e8037000c01f80d908d21fcc0a681eb004e05242ee88d10b661b843d483ed002e229449e8f31044e1bc41568bd0801f000c499800d1226036400087a9008600fc1b2801d03d6003c131810d1672211c2b08aef02861d5c63a400f8006000410e888106ca1d5c2b5851b126e03dc12185e902661364007801a803b00043d48c98803717a40ef851b0eae029c0ee8d6d021e02ec0c482bd0d56) (ReplayFast.packedGroup 1 0x79b0006000462b800307da0eac16a800101d603b4026815a8007000c0e389508007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h56 h58 h60 h63 h64 h92 h94 h100 h107 h120 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,Z774,Z1384,Z2463⟩,⟨⟨(R u71 Z330 71),Z3661,(R u71 Z330 71),(R u71 Z330 71)⟩,Z897,(R Z1656 u94 94),Z2647⟩,⟨⟨Z480,Z3878,Z480,Z480⟩,(R Z1022 u92 92),Z1957,(R u120 Z2888 120)⟩,⟨Z629,Z1187,(R u101 Z2304 101),(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3508,(R u65 Z67 65),(R u65 Z67 65)⟩,Z796,Z1488,Z2487⟩,⟨⟨(R u71 Z367 71),Z3715,(R u71 Z367 71),(R u71 Z367 71)⟩,Z915,Z1758,(R u37 Z2719 37)⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4001,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,Z1067,(R u121 (R u107 Z2102 107) 121),(R u57 Z2920 57)⟩,⟨(R Z675 u30 30),Z1222,Z2339,(R u63 Z3237 63)⟩⟩,⟨⟨⟨Z178,Z3564,Z178,Z178⟩,(R u1 Z827 1),(R u63 Z1562 63),Z2548⟩,⟨⟨(R u65 Z418 65),Z3764,(R u65 Z418 65),(R u65 Z418 65)⟩,Z948,(R u36 Z1837 36),Z2772⟩,⟨⟨Z553,Z4073,Z553,Z553⟩,Z1105,Z2154,(R u121 Z2941 121)⟩,⟨(R u7 Z710 7),(R u57 Z1254 57),Z2361,Z3333⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3614,(R Z270 u5 5),(R Z270 u5 5)⟩,Z873,(R Z1603 u127 127),Z2601⟩,⟨⟨Z456,Z3824,Z456,Z456⟩,Z982,(R u37 Z1908 37),Z2796⟩,⟨Z590,(R u7 Z1148 7),Z2223,(R u57 Z3112 57)⟩,⟨(R u71 Z746 71),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2382,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3456,(R u65 Z31 65),(R u65 Z31 65)⟩,Z778,(R Z1389 u92 92),Z2472⟩,⟨⟨(R u7 Z337 7),Z3668,(R u7 Z337 7),(R u7 Z337 7)⟩,Z903,(R u36 Z1723 36),(R u36 Z2663 36)⟩,⟨⟨Z484,Z3882,Z484,Z484⟩,Z1032,(R u36 Z2029 36),(R u120 Z2897 120)⟩,⟨Z637,Z1199,(R u101 Z2313 101),(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3514,(R u65 Z71 65),(R u65 Z71 65)⟩,Z800,(R Z1495 u94 94),(R u57 Z2497 57)⟩,⟨⟨Z386,Z3746,Z386,Z386⟩,Z921,Z1765,(R u101 Z2736 101)⟩,⟨⟨Z525,Z4019,Z525,Z525⟩,Z1076,Z2122,(R u57 Z2924 57)⟩,⟨Z682,(R u120 Z1226 120),Z2343,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3570,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u65 Z845 65),(R u63 Z1566 63),(R Z2563 u58 58)⟩,⟨⟨Z440,Z3780,Z440,Z440⟩,Z956,(R u36 Z1842 36),(R u120 Z2780 120)⟩,⟨⟨(R Z570 u28 28),Z4147,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1125,(R Z2166 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u7 Z719 7),(R u121 Z1271 121),Z2367,Z3337⟩⟩,⟨⟨⟨Z288,Z3619,Z288,Z288⟩,Z878,Z1614,Z2616⟩,⟨⟨Z460,Z3835,Z460,Z460⟩,(R Z994 u28 28),(R u37 Z1913 37),Z2804⟩,⟨(R Z596 u92 92),(R u71 Z1163 71),(R u36 Z2241 36),(R u57 Z3123 57)⟩,⟨Z754,(R (R Z1339 u94 94) u122 122),(R u107 Z2409 107),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3469,(R u1 Z42 1),(R u1 Z42 1)⟩,Z783,Z1393,Z2476⟩,⟨⟨(R u7 Z343 7),Z3701,(R u7 Z343 7),(R u7 Z343 7)⟩,Z907,(R u36 Z1727 36),(R u120 Z2686 120)⟩,⟨⟨Z488,Z3886,Z488,Z488⟩,Z1050,(R (R Z2059 u100 100) u103 103),(R u120 Z2903 120)⟩,⟨(R Z649 u69 69),Z1210,(R u101 Z2322 101),(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3527,(R u36 Z154 36),(R u36 Z154 36)⟩,Z804,Z1499,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z395 1),Z3754,(R u1 Z395 1),(R u1 Z395 1)⟩,Z928,(R u36 Z1822 36),(R u101 Z2746 101)⟩,⟨⟨(R u107 Z532 107),Z4029,(R u107 Z532 107),(R u107 Z532 107)⟩,Z1089,Z2135,(R u57 Z2928 57)⟩,⟨(R Z699 u94 94),(R u57 Z1239 57),Z2347,Z3321⟩⟩,⟨⟨⟨Z258,Z3577,Z258,Z258⟩,(R u65 Z856 65),(R u63 Z1572 63),Z2583⟩,⟨⟨Z446,Z3786,Z446,Z446⟩,(R Z966 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2786⟩,⟨⟨Z574,(R (R Z4165 u60 60) u124 124),Z574,Z574⟩,Z1129,(R u107 Z2198 107),(R u57 Z3014 57)⟩,⟨(R u7 Z725 7),(R u121 Z1279 121),Z2371,Z3372⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3647,(R Z295 u69 69),(R Z295 u69 69)⟩,Z882,(R (R Z1630 u30 30) u64 64),Z2636⟩,⟨⟨Z469,Z3861,Z469,Z469⟩,Z999,(R u101 Z1933 101),(R u63 Z2824 63)⟩,⟨Z600,(R u71 Z1171 71),Z2262,(R u121 Z3138 121)⟩,⟨Z764,(R Z1362 u28 28),Z2435,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3500,(R u65 Z63 65),(R u65 Z63 65)⟩,Z790,(R Z1472 u30 30),Z2483⟩,⟨⟨(R u71 Z362 71),Z3708,(R u71 Z362 71),(R u71 Z362 71)⟩,Z911,Z1732,(R u37 Z2706 37)⟩,⟨⟨Z493,Z3982,Z493,Z493⟩,Z1056,(R (R Z2086 u33 33) u43 43),(R u120 Z2909 120)⟩,⟨Z657,(R u120 Z1217 120),Z2332,(R (R u63 Z3233 63) u64 64)⟩⟩,⟨⟨⟨Z158,Z3534,Z158,Z158⟩,Z811,Z1556,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z402 1),Z3759,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z943 u3 3),(R u36 Z1830 36),Z2760⟩,⟨⟨Z546,Z4043,Z546,Z546⟩,Z1099,(R Z2142 u58 58),(R u121 Z2937 121)⟩,⟨(R Z703 u94 94),(R u57 Z1248 57),Z2354,Z3325⟩⟩,⟨⟨⟨Z264,Z3591,Z264,Z264⟩,Z866,Z1584,(R Z2591 u122 122)⟩,⟨⟨Z452,Z3820,Z452,Z452⟩,Z974,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2792 120)⟩,⟨Z581,(R u7 Z1139 7),(R u107 Z2219 107),Z3105⟩,⟨(R u71 Z739 71),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2375,Z3385⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3654,(R u7 Z314 7),(R u7 Z314 7)⟩,Z891,Z1642,Z2643⟩,⟨⟨Z476,Z3874,Z476,Z476⟩,(R Z1018 u92 92),(R u101 Z1938 101),(R u120 Z2839 120)⟩,⟨(R Z621 u5 5),Z1177,(R u37 Z2281 37),Z3158⟩,⟨Z770,(R Z1366 u28 28),(R Z2456 u64 64),Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3449,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z775,Z1385,Z2465⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3663,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z899,(R Z1657 u92 92),(R u36 Z2650 36)⟩,⟨⟨Z481,Z3879,Z481,Z481⟩,Z1023,Z2011,(R u120 Z2889 120)⟩,⟨Z631,Z1193,(R u101 Z2307 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3509,(R u65 Z68 65),(R u65 Z68 65)⟩,Z797,Z1489,Z2488⟩,⟨⟨(R u71 Z368 71),Z3733,(R u71 Z368 71),(R u71 Z368 71)⟩,Z916,(R (R Z1759 u97 97) u100 100),(R u101 Z2729 101)⟩,⟨⟨Z520,Z4011,Z520,Z520⟩,(R Z1072 u69 69),(R u121 (R u107 Z2106 107) 121),(R u57 Z2921 57)⟩,⟨(R Z678 u30 30),(R u120 Z1223 120),Z2340,(R u120 Z3304 120)⟩⟩,⟨⟨⟨Z179,Z3566,Z179,Z179⟩,Z833,(R u63 Z1563 63),Z2554⟩,⟨⟨(R u65 Z422 65),Z3775,(R u65 Z422 65),(R u65 Z422 65)⟩,Z950,(R u36 Z1839 36),Z2773⟩,⟨⟨(R Z567 u28 28),Z4074,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1121,Z2158,(R u121 Z2942 121)⟩,⟨(R u7 Z713 7),(R u121 Z1265 121),Z2362,Z3334⟩⟩,⟨⟨⟨Z284,Z3615,Z284,Z284⟩,Z875,(R Z1604 u127 127),Z2607⟩,⟨⟨Z457,Z3825,Z457,Z457⟩,(R Z991 u28 28),(R u37 Z1909 37),Z2797⟩,⟨(R Z593 u92 92),(R u7 Z1149 7),(R u36 Z2234 36),(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u71 Z748 71),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u63 Z2385 63),Z3401⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3458,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z779,(R Z1390 u92 92),Z2473⟩,⟨⟨(R u7 Z339 7),Z3670,(R u7 Z339 7),(R u7 Z339 7)⟩,Z904,(R u36 Z1724 36),(R u120 Z2674 120)⟩,⟨⟨Z485,Z3883,Z485,Z485⟩,Z1034,(R u120 Z2051 120),(R u120 Z2898 120)⟩,⟨Z638,(R Z1205 u56 56),(R u101 Z2316 101),(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨⟨Z87,Z3515,Z87,Z87⟩,Z801,(R Z1496 u94 94),(R u57 Z2499 57)⟩,⟨⟨Z387,Z3749,Z387,Z387⟩,Z922,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u101 Z2740 101)⟩,⟨⟨(R u107 Z526 107),Z4025,(R u107 Z526 107),(R u107 Z526 107)⟩,Z1077,Z2124,(R u57 Z2925 57)⟩,⟨Z683,(R u120 Z1227 120),Z2344,Z3317⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3572,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,(R u65 Z847 65),(R u63 Z1568 63),(R Z2565 u58 58)⟩,⟨⟨Z441,Z3782,Z441,Z441⟩,Z958,(R u36 Z1843 36),(R u120 Z2781 120)⟩,⟨⟨(R Z571 u28 28),(R (R Z4150 u60 60) u124 124),(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1126 u94 94),(R Z2167 u122 122),Z2999⟩,⟨(R u7 Z720 7),(R u121 Z1274 121),Z2368,Z3338⟩⟩,⟨⟨⟨Z290,Z3620,Z290,Z290⟩,Z879,(R (R Z1627 u28 28) u30 30),Z2618⟩,⟨⟨Z461,Z3837,Z461,Z461⟩,(R Z995 u28 28),(R u37 Z1915 37),Z2806⟩,⟨(R Z597 u92 92),(R u71 Z1165 71),(R u107 Z2250 107),(R u57 Z3124 57)⟩,⟨Z758,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2412,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3472,(R u1 Z43 1),(R u1 Z43 1)⟩,Z785,Z1447,Z2477⟩,⟨⟨(R u7 Z344 7),Z3703,(R u7 Z344 7),(R u7 Z344 7)⟩,Z908,(R u36 Z1728 36),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨Z489,(R (R Z3957 u60 60) u124 124),Z489,Z489⟩,Z1051,Z2064,(R u120 Z2906 120)⟩,⟨(R Z651 u69 69),(R u120 Z1212 120),Z2325,(R u63 Z3225 63)⟩⟩,⟨⟨⟨Z155,Z3528,Z155,Z155⟩,Z806,Z1553,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z396 1),Z3756,(R u1 Z396 1),(R u1 Z396 1)⟩,Z932,(R u36 Z1824 36),Z2748⟩,⟨⟨(R u107 Z535 107),(R (R Z4031 u60 60) u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,Z1095,(R Z2138 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨Z700,(R u57 Z1242 57),Z2348,Z3322⟩⟩,⟨⟨⟨Z259,Z3578,Z259,Z259⟩,Z859,Z1580,Z2586⟩,⟨⟨Z447,Z3787,Z447,Z447⟩,(R Z969 u67 67),(R u101 Z1891 101),Z2788⟩,⟨Z576,(R u7 Z1132 7),(R u107 Z2205 107),(R u121 (R u107 Z3039 107) 121)⟩,⟨Z728,(R u121 Z1280 121),Z2372,Z3373⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3651,(R Z296 u69 69),(R Z296 u69 69)⟩,Z883,(R (R Z1631 u28 28) u64 64),Z2639⟩,⟨⟨Z470,Z3866,Z470,Z470⟩,Z1000,(R u101 Z1934 101),(R (R Z2829 u39 39) u56 56)⟩,⟨Z602,(R u71 Z1172 71),(R (R Z2275 u100 100) u124 124),(R u121 Z3149 121)⟩,⟨Z765,(R Z1363 u28 28),Z2437,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3501,(R u65 Z64 65),(R u65 Z64 65)⟩,Z791,Z1473,Z2484⟩,⟨⟨(R u71 Z364 71),Z3710,(R u71 Z364 71),(R u71 Z364 71)⟩,Z912,Z1755,(R u37 Z2710 37)⟩,⟨⟨Z496,Z3984,Z496,Z496⟩,Z1058,(R u121 (R u107 Z2093 107) 121),(R u120 Z2910 120)⟩,⟨Z665,Z1219,Z2333,(R (R u63 Z3234 63) u64 64)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3536,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u1 Z814 1),(R u63 Z1557 63),(R Z2537 u97 97)⟩,⟨⟨(R u1 Z405 1),Z3760,(R u1 Z405 1),(R u1 Z405 1)⟩,Z944,(R u36 Z1831 36),Z2762⟩,⟨⟨Z547,(R (R Z4047 u60 60) u124 124),Z547,Z547⟩,(R Z1100 u30 30),(R Z2143 u58 58),(R u121 Z2938 121)⟩,⟨(R Z704 u94 94),(R u57 Z1250 57),Z2356,Z3327⟩⟩,⟨⟨⟨Z265,Z3593,Z265,Z265⟩,Z868,Z1585,(R Z2592 u122 122)⟩,⟨⟨Z453,Z3821,Z453,Z453⟩,Z976,Z1905,(R u120 Z2793 120)⟩,⟨Z583,(R u7 Z1141 7),(R u107 Z2220 107),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u71 Z740 71),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2376,Z3386⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3656,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z892,(R (R Z1653 u92 92) u94 94),Z2644⟩,⟨⟨Z477,Z3875,Z477,Z477⟩,Z1019,(R u101 Z1939 101),(R (R Z2858 u103 103) u127 127)⟩,⟨(R Z623 u5 5),Z1182,(R u37 Z2285 37),(R (R Z3179 u58 58) u64 64)⟩,⟨Z771,Z1367,(R Z2458 u64 64),Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R u65 Z21 65),(R u65 Z21 65)⟩,Z776,Z1387,Z2466⟩,⟨⟨Z334,Z3665,Z334,Z334⟩,Z901,(R (R Z1658 u92 92) u94 94),Z2651⟩,⟨⟨Z482,Z3880,Z482,Z482⟩,Z1025,(R u36 Z2022 36),(R u120 Z2890 120)⟩,⟨Z632,Z1194,(R u101 Z2310 101),Z3186⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3510,(R u65 Z69 65),(R u65 Z69 65)⟩,Z798,Z1490,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z369 71),Z3735,(R u71 Z369 71),(R u71 Z369 71)⟩,Z917,(R (R Z1760 u97 97) u100 100),(R u101 Z2732 101)⟩,⟨⟨Z522,(R (R Z4014 u60 60) u124 124),Z522,Z522⟩,(R Z1073 u69 69),(R u121 Z2109 121),(R u57 Z2922 57)⟩,⟨Z679,(R u120 Z1224 120),Z2341,(R u120 Z3305 120)⟩⟩,⟨⟨⟨Z181,Z3568,Z181,Z181⟩,(R u65 Z840 65),Z1564,Z2560⟩,⟨⟨(R u65 Z424 65),Z3776,(R u65 Z424 65),(R u65 Z424 65)⟩,Z952,(R u36 Z1840 36),(R Z2776 u56 56)⟩,⟨⟨Z568,(R (R Z4076 u60 60) u124 124),Z568,Z568⟩,(R Z1123 u94 94),Z2161,(R u121 Z2943 121)⟩,⟨(R u7 Z714 7),(R u121 Z1268 121),Z2365,Z3335⟩⟩,⟨⟨⟨Z285,Z3616,Z285,Z285⟩,Z876,(R Z1605 u127 127),Z2613⟩,⟨⟨Z458,Z3830,Z458,Z458⟩,(R Z992 u28 28),(R u37 Z1910 37),Z2798⟩,⟨Z594,Z1151,Z2236,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u71 Z749 71),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u63 Z2392 63),Z3412⟩⟩⟩,⟨⟨⟨⟨Z35,Z3460,Z35,Z35⟩,Z780,(R Z1391 u92 92),Z2474⟩,⟨⟨(R u7 Z340 7),Z3674,(R u7 Z340 7),(R u7 Z340 7)⟩,Z905,(R u36 Z1725 36),Z2677⟩,⟨⟨Z486,Z3884,Z486,Z486⟩,Z1038,(R u120 Z2053 120),(R u120 Z2900 120)⟩,⟨Z644,(R Z1206 u56 56),(R u101 Z2317 101),(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨⟨Z141,Z3519,Z141,Z141⟩,Z802,(R Z1497 u94 94),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z389 1),Z3752,(R u1 Z389 1),(R u1 Z389 1)⟩,Z924,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u101 Z2742 101)⟩,⟨⟨(R u107 Z529 107),Z4027,(R u107 Z529 107),(R u107 Z529 107)⟩,Z1080,Z2126,(R u57 Z2926 57)⟩,⟨Z685,(R u120 Z1228 120),Z2345,Z3318⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3574,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,(R u65 Z849 65),(R u63 Z1569 63),(R Z2566 u58 58)⟩,⟨⟨Z443,Z3783,Z443,Z443⟩,Z961,(R u36 Z1844 36),(R u120 Z2783 120)⟩,⟨⟨(R Z572 u28 28),(R (R Z4155 u60 60) u124 124),(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1127 u94 94),(R Z2168 u122 122),(R u63 (R u57 Z3010 57) 63)⟩,⟨(R u7 Z722 7),(R u121 Z1276 121),Z2369,Z3339⟩⟩,⟨⟨⟨Z291,Z3644,Z291,Z291⟩,Z880,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2620⟩,⟨⟨Z462,Z3841,Z462,Z462⟩,(R Z996 u28 28),Z1931,(R u63 Z2817 63)⟩,⟨(R Z598 u92 92),(R u71 Z1167 71),(R u107 Z2253 107),(R u121 Z3136 121)⟩,⟨Z759,Z1341,(R u107 Z2415 107),Z3427⟩⟩⟩,⟨⟨⟨⟨Z61,Z3477,Z61,Z61⟩,Z787,(R Z1469 u30 30),Z2479⟩,⟨⟨Z360,Z3706,Z360,Z360⟩,Z909,Z1729,Z2700⟩,⟨⟨Z490,(R (R Z3977 u60 60) u124 124),Z490,Z490⟩,Z1053,(R u57 Z2070 57),(R u120 Z2907 120)⟩,⟨Z652,Z1213,Z2329,(R u63 Z3230 63)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3530,(R u36 Z156 36),(R u36 Z156 36)⟩,Z808,Z1554,(R u121 Z2525 121)⟩,⟨⟨(R u1 Z398 1),Z3757,(R u1 Z398 1),(R u1 Z398 1)⟩,Z935,(R u36 Z1825 36),Z2753⟩,⟨⟨(R u107 Z538 107),Z4034,(R u107 Z538 107),(R u107 Z538 107)⟩,(R Z1097 u30 30),(R Z2140 u58 58),(R u121 Z2935 121)⟩,⟨(R Z701 u94 94),(R u57 Z1244 57),Z2349,Z3323⟩⟩,⟨⟨⟨Z261,Z3579,Z261,Z261⟩,Z864,Z1581,(R Z2588 u122 122)⟩,⟨⟨Z450,Z3789,Z450,Z450⟩,Z970,(R u101 Z1892 101),(R u120 Z2790 120)⟩,⟨Z577,(R u7 Z1135 7),(R u107 Z2217 107),(R u121 Z3040 121)⟩,⟨(R u71 Z733 71),Z1288,Z2373,Z3382⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3652,(R Z298 u69 69),(R Z298 u69 69)⟩,Z884,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2641⟩,⟨⟨Z472,Z3868,Z472,Z472⟩,Z1006,(R u101 Z1936 101),(R u120 Z2833 120)⟩,⟨Z605,(R u71 Z1174 71),Z2276,(R u121 Z3150 121)⟩,⟨Z768,(R Z1364 u28 28),Z2439,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3505,(R u65 Z65 65),(R u65 Z65 65)⟩,Z794,Z1485,Z2485⟩,⟨⟨(R u71 Z365 71),Z3712,(R u71 Z365 71),(R u71 Z365 71)⟩,Z913,Z1756,(R u37 Z2712 37)⟩,⟨⟨Z499,Z3992,Z499,Z499⟩,Z1060,(R u121 Z2096 121),(R u120 Z2911 120)⟩,⟨Z670,Z1220,Z2335,(R (R u63 Z3235 63) u64 64)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3550,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u1 Z817 1),Z1559,Z2541⟩,⟨⟨Z410,Z3762,Z410,Z410⟩,Z945,(R u36 Z1833 36),Z2770⟩,⟨⟨Z548,(R (R Z4062 u60 60) u124 124),Z548,Z548⟩,(R Z1101 u30 30),Z2145,(R u121 Z2939 121)⟩,⟨Z705,(R u57 Z1251 57),Z2358,Z3328⟩⟩,⟨⟨⟨Z267,Z3596,Z267,Z267⟩,Z869,Z1590,(R Z2593 u122 122)⟩,⟨⟨Z454,Z3822,Z454,Z454⟩,Z977,(R u37 Z1906 37),(R u120 Z2794 120)⟩,⟨Z585,(R u7 Z1145 7),(R u107 Z2221 107),(R u57 Z3110 57)⟩,⟨(R u71 Z742 71),(R (R Z1312 u28 28) u58 58),Z2379,Z3388⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3658,(R u71 Z320 71),(R u71 Z320 71)⟩,Z894,(R (R Z1654 u92 92) u94 94),Z2645⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,(R Z1020 u92 92),(R u101 Z1940 101),(R u120 Z2886 120)⟩,⟨(R Z625 u5 5),Z1183,(R u37 Z2291 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z772,Z1378,(R Z2460 u64 64),Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R u65 Z22 65),(R u65 Z22 65)⟩,Z777,(R Z1388 u92 92),Z2470⟩,⟨⟨(R u7 Z336 7),Z3666,(R u7 Z336 7),(R u7 Z336 7)⟩,Z902,Z1712,(R u36 Z2657 36)⟩,⟨⟨Z483,Z3881,Z483,Z483⟩,Z1028,Z2026,(R u120 Z2896 120)⟩,⟨Z635,Z1196,(R u101 Z2311 101),Z3187⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3512,(R u65 Z70 65),(R u65 Z70 65)⟩,Z799,(R Z1494 u94 94),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z370 71),Z3742,(R u71 Z370 71),(R u71 Z370 71)⟩,Z919,(R (R Z1761 u97 97) u100 100),(R u101 Z2734 101)⟩,⟨⟨(R u107 Z523 107),Z4017,(R u107 Z523 107),(R u107 Z523 107)⟩,(R Z1075 u69 69),Z2117,(R u57 Z2923 57)⟩,⟨Z680,Z1225,Z2342,Z3306⟩⟩,⟨⟨⟨Z184,Z3569,Z184,Z184⟩,(R u65 Z843 65),Z1565,(R Z2562 u58 58)⟩,⟨⟨Z436,Z3778,Z436,Z436⟩,Z954,(R u36 Z1841 36),(R Z2777 u56 56)⟩,⟨⟨(R Z569 u28 28),(R (R Z4137 u60 60) u124 124),(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1124 u94 94),(R Z2164 u122 122),(R u121 Z2944 121)⟩,⟨(R u7 Z716 7),(R u121 Z1270 121),Z2366,Z3336⟩⟩,⟨⟨⟨Z287,Z3618,Z287,Z287⟩,Z877,Z1606,Z2615⟩,⟨⟨Z459,Z3833,Z459,Z459⟩,Z993,(R u37 Z1912 37),Z2799⟩,⟨(R Z595 u92 92),(R u71 Z1161 71),(R u36 Z2238 36),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u71 Z751 71),(R (R Z1338 u92 92) u122 122),(R (R Z2404 u39 39) u43 43),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3467,(R u1 Z38 1),(R u1 Z38 1)⟩,Z782,(R Z1392 u92 92),Z2475⟩,⟨⟨(R u7 Z342 7),Z3675,(R u7 Z342 7),(R u7 Z342 7)⟩,Z906,(R u36 Z1726 36),(R u120 Z2680 120)⟩,⟨⟨Z487,Z3885,Z487,Z487⟩,(R Z1046 u5 5),(R u120 Z2057 120),(R u120 Z2901 120)⟩,⟨(R Z647 u69 69),Z1209,(R u101 Z2320 101),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨Z153,Z3524,Z153,Z153⟩,Z803,(R Z1498 u94 94),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z392 1),Z3753,(R u1 Z392 1),(R u1 Z392 1)⟩,Z926,(R u36 Z1821 36),(R u101 Z2745 101)⟩,⟨⟨Z531,Z4028,Z531,Z531⟩,Z1083,Z2130,(R u57 Z2927 57)⟩,⟨Z687,Z1235,Z2346,Z3319⟩⟩,⟨⟨⟨Z247,Z3575,Z247,Z247⟩,(R u65 Z851 65),(R u63 Z1571 63),(R Z2567 u58 58)⟩,⟨⟨Z444,Z3784,Z444,Z444⟩,(R Z964 u67 67),(R u37 Z1885 37),Z2784⟩,⟨⟨Z573,(R (R Z4159 u60 60) u124 124),Z573,Z573⟩,(R Z1128 u94 94),(R Z2169 u122 122),(R u63 (R u57 Z3012 57) 63)⟩,⟨(R u7 Z723 7),(R u121 Z1277 121),Z2370,Z3341⟩⟩,⟨⟨⟨Z293,Z3645,Z293,Z293⟩,Z881,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2630⟩,⟨⟨Z467,Z3854,Z467,Z467⟩,Z997,(R u101 Z1932 101),(R u63 Z2821 63)⟩,⟨Z599,(R u71 Z1169 71),(R u107 Z2256 107),(R u121 Z3137 121)⟩,⟨Z761,Z1358,(R (R Z2432 u103 103) u127 127),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3488,(R u65 Z62 65),(R u65 Z62 65)⟩,Z788,(R Z1470 u30 30),Z2482⟩,⟨⟨(R u71 Z361 71),Z3707,(R u71 Z361 71),(R u71 Z361 71)⟩,Z910,Z1731,(R u37 Z2703 37)⟩,⟨⟨Z492,Z3981,Z492,Z492⟩,Z1054,(R u57 Z2074 57),(R u120 Z2908 120)⟩,⟨Z656,(R u120 Z1215 120),Z2330,(R (R u63 Z3232 63) u64 64)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3531,(R u36 Z157 36),(R u36 Z157 36)⟩,Z809,Z1555,(R u121 Z2529 121)⟩,⟨⟨(R u1 Z401 1),Z3758,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z940 u3 3),(R u36 Z1827 36),Z2758⟩,⟨⟨(R Z540 u67 67),Z4035,(R Z540 u67 67),(R Z540 u67 67)⟩,(R Z1098 u30 30),(R Z2141 u58 58),(R u121 Z2936 121)⟩,⟨(R Z702 u94 94),(R u57 Z1245 57),Z2351,Z3324⟩⟩,⟨⟨⟨Z263,Z3589,Z263,Z263⟩,Z865,Z1582,(R Z2589 u122 122)⟩,⟨⟨Z451,Z3816,Z451,Z451⟩,Z971,(R u101 Z1901 101),(R u120 Z2791 120)⟩,⟨Z579,(R u7 Z1137 7),(R u107 Z2218 107),(R u121 (R u107 Z3041 107) 121)⟩,⟨(R u71 Z736 71),(R (R Z1309 u28 28) u30 30),Z2374,Z3384⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3653,(R u7 Z304 7),(R u7 Z304 7)⟩,Z887,Z1641,Z2642⟩,⟨⟨Z473,Z3873,Z473,Z473⟩,(R Z1017 u92 92),(R u101 Z1937 101),(R u120 Z2836 120)⟩,⟨Z609,(R u71 Z1175 71),(R u37 Z2278 37),(R Z3155 u127 127)⟩,⟨Z769,(R Z1365 u28 28),Z2450,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3506,(R u65 Z66 65),(R u65 Z66 65)⟩,Z795,Z1487,Z2486⟩,⟨⟨(R u71 Z366 71),Z3713,(R u71 Z366 71),(R u71 Z366 71)⟩,Z914,Z1757,(R u37 Z2716 37)⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z3996 u60 60) u124 124),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,Z1064,(R u121 Z2100 121),(R u57 Z2919 57)⟩,⟨(R Z673 u30 30),(R u120 Z1221 120),Z2336,(R (R u63 Z3236 63) u64 64)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3563,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u1 Z823 1),(R u63 Z1560 63),Z2544⟩,⟨⟨(R u65 Z415 65),Z3763,(R u65 Z415 65),(R u65 Z415 65)⟩,Z947,(R u36 Z1834 36),Z2771⟩,⟨⟨Z551,Z4072,Z551,Z551⟩,(R Z1102 u30 30),Z2150,(R u121 Z2940 121)⟩,⟨(R u7 Z707 7),(R u57 Z1253 57),Z2359,Z3330⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3613,(R Z269 u5 5),(R Z269 u5 5)⟩,Z871,Z1591,Z2594⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,Z980,(R u37 Z1907 37),(R u120 Z2795 120)⟩,⟨Z587,(R u7 Z1146 7),(R u107 Z2222 107),(R u57 Z3111 57)⟩,⟨(R u71 Z745 71),(R (R Z1313 u30 30) u58 58),Z2380,Z3390⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3660,(R u71 Z321 71),(R u71 Z321 71)⟩,Z895,(R (R Z1655 u92 92) u94 94),Z2646⟩,⟨⟨Z479,Z3877,Z479,Z479⟩,(R Z1021 u92 92),(R u101 Z1941 101),(R u120 Z2887 120)⟩,⟨Z628,Z1184,Z2299,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z773,Z1381,(R Z2461 u64 64),Z3445⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
