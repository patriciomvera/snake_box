import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2479467 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659019165736) (lf 155653) (lf 155653)) (lf 106113677910173) (lf 96114251522628260181950494) (lf 9003074083391570215076)) (node (lf 112710479093893) (lf 127005875298467) (lf 128107668906183) (lf 131407344877742)) (node (lf 117108525670547) (lf 1433647) (lf 119311307530437) (lf 69826438225983)) (node (lf 102815008792731) (lf 531458844581478422) (lf 8389369885) (lf 3326251))) (node (node (node (lf 2483200005) (lf 2080894) (lf 2483200005) (lf 2483200005)) (lf 11208532131) (lf 140750441808032) (lf 1071984270166999206)) (node (lf 2214731785) (lf 128104984289447) (lf 6241787981) (lf 811059)) (node (lf 47832446984211) (lf 26941189365801) (lf 531476438915366934) (lf 3187075)) (node (lf 3394345040695296950284) (lf 1531963) (lf 6376087639) (lf 3227973))) (node (node (node (lf 40133852209157) (lf 125357748158536) (lf 40133852209157) (lf 40133852209157)) (lf 55528357404677) (lf 112713432342661) (lf 16040960235)) (node (lf 1204243) (lf 96218878664867) (lf 663629) (lf 974903)) (node (lf 963870386419851410) (lf 91880723694654925561987088) (lf 119311441666201) (lf 3244301)) (node (lf 4228128799) (lf 35738222026781) (lf 6241787937) (lf 3342675))) (node (node (lf 110511187435657) (lf 30239724216359) (lf 179227241136199) (lf 1135037413527748780)) (node (lf 12013756563) (lf 270242368941539364) (lf 14295916691) (lf 2072701)) (node (lf 119309428072601) (lf 3959840787) (lf 14967070931) (lf 3326231)) (node (lf 35736342749213) (lf 35738356244511) (lf 15772475619) (lf 109961363914776)))) (node (node (node (node (lf 1204357) (lf 109962706092076) (lf 1204357) (lf 1204357)) (lf 106113677893777) (lf 35738356162593) (lf 61029808136231)) (node (lf 918828891648401540) (lf 1035927981128999074) (lf 8560262138234951729288) (lf 901200)) (node (lf 117108525670533) (lf 7449468971) (lf 134705007206597) (lf 572024230268092478)) (node (lf 120409073885339) (lf 101167352135830) (lf 68725718491165) (lf 3195197))) (node (node (node (lf 10000343173) (lf 116560447045686) (lf 10000343173) (lf 10000343173)) (lf 12013854883) (lf 46734412161093) (lf 128108608659657)) (node (lf 5436088337) (lf 6789194545579406164104) (lf 414375151351136268) (lf 2007251)) (node (lf 10256777044239291965458) (lf 3288719401) (lf 122610110881991) (lf 3260675)) (node (lf 88521223397525) (lf 67624193466427) (lf 6376054815) (lf 3211591))) (node (node (node (lf 40134926016521) (lf 138552693194836) (lf 40134926016521) (lf 40134926016521)) (lf 125905424130211) (lf 125908377247941) (lf 15772442795)) (node (lf 5570207763) (lf 129204227498147) (lf 114912724066449) (lf 7986798679)) (node (lf 18143619768329) (lf 106114751766697) (lf 119311374549144) (lf 3244303)) (node (lf 6375596059) (lf 68723570860061) (lf 6308888608) (lf 3277151))) (node (node (lf 900812294115631236) (lf 56628540137507) (lf 15436792007) (lf 7449960495)) (node (lf 15944596496403) (lf 97318390292645) (lf 981902380739747986) (lf 8389361724)) (node (lf 7969822190145161576596) (lf 12282388627) (lf 1810525) (lf 3178789)) (node (lf 4362346527) (lf 69823350956087) (lf 1876069) (lf 100066027552796)))) (node (node (node (node (lf 1089541) (lf 1523770) (lf 1089541) (lf 1089541)) (lf 1335331) (lf 35738289045536) (lf 531485236082032678)) (node (lf 385055) (lf 22542605918217) (lf 876635) (lf 1007735)) (node (lf 1237015) (lf 11879702699) (lf 9003002018649834406036) (lf 17181958366)) (node (lf 837756402579759250) (lf 106115288719529) (lf 139103053717709) (lf 3326269))) (node (node (node (lf 11074117765) (lf 117660227125306) (lf 11074117765) (lf 11074117765)) (lf 8338730055520019054755) (lf 55530236715013) (lf 128108541542600)) (node (lf 10805715085) (lf 8560118009301034123400) (lf 15906480325) (lf 1728691)) (node (lf 100615985504407) (lf 3288703017) (lf 122609976533143) (lf 3350935)) (node (lf 121506572230797) (lf 4501275802401721630746) (lf 140202699612319) (lf 3162443))) (node (node (node (lf 9740205152083120300036) (lf 139652339056726) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 125905424130181) (lf 954875284611965060) (lf 139104127639725)) (node (lf 3025491222364862709779) (lf 129205167022243) (lf 5839167571) (lf 8389615723)) (node (lf 17593863946248) (lf 864788446912544936) (lf 6241869907) (lf 3195157)) (node (lf 3468267126628559306774) (lf 68723570745373) (lf 7181475939) (lf 3244399))) (node (node (lf 9887797121270329483268) (lf 10847144912193109418018) (lf 44535120453641) (lf 69826438324327)) (node (lf 46731190542357) (lf 130303739125901) (lf 46734814781461) (lf 139104664527069)) (node (lf 1269787) (lf 1499191) (lf 68725718605909) (lf 3326245)) (node (lf 2214830097) (lf 34638576148511) (lf 55531914428452) (lf 126454307012636)))) (node (node (node (node (lf 4630585349) (lf 1753174) (lf 4630585349) (lf 4630585349)) (lf 6644080675) (lf 141300197630113) (lf 128108608413863)) (node (lf 1433759) (lf 22542538801160) (lf 1925339) (lf 1007715)) (node (lf 30238650343447) (lf 16040452267) (lf 1761367) (lf 17249059068)) (node (lf 18143888236565) (lf 105565532897448) (lf 1135028616763703500) (lf 3326271))) (node (node (node (lf 13221798021) (lf 139650460008506) (lf 13221798021) (lf 13221798021)) (lf 55528357404707) (lf 11953940561512800755716) (lf 7449960547)) (node (lf 11879587985) (lf 58827831861283) (lf 15906480269) (lf 16443547861)) (node (lf 118209782145171) (lf 35737416572945) (lf 999917878962077846) (lf 3293449)) (node (lf 990878240020267148) (lf 12550815898) (lf 139652943757470) (lf 3293515))) (node (node (lf 92919001325701) (lf 1026915284316102788) (lf 1630279) (lf 139104127393965)) (node (lf 14161191059) (lf 1417261) (lf 5839151123) (lf 8523833435)) (node (lf 88520954929289) (lf 3959873587) (lf 4501428942933745877018) (lf 3162391)) (node (lf 10671579287) (lf 11658900734477227884572) (lf 7181459491) (lf 3252619))) (node (node (lf 95118293082253) (lf 100617059377319) (lf 40136872591368) (lf 140203773485287)) (node (lf 10182981046450943836164) (lf 1062946280693907620) (lf 46734747664404) (lf 140754468831452)) (node (lf 10404368998033204142098) (lf 279253416822489110) (lf 8389369941) (lf 3326247)) (node (lf 4362346521) (lf 69823216672815) (lf 9003074085041039229124) (lf 100066832859176))))) (node (node (node (node (node (lf 286725) (lf 138549740404776) (lf 286725) (lf 286725)) (lf 106113677910169) (lf 1581121) (lf 9003074085041038983332)) (node (lf 112711552835717) (lf 127005875364007) (lf 8560262142083443769540) (lf 139654017663150)) (node (lf 86321931657349) (lf 3288719399) (lf 121510330785989) (lf 572024230805094494)) (node (lf 120407194837147) (lf 100617327796375) (lf 68725718556749) (lf 3178801))) (node (node (node (lf 4630683653) (lf 102266795671606) (lf 4630683653) (lf 4630683653)) (lf 11476967587) (lf 1153027619828400288) (lf 1044962122311188646)) (node (lf 3288473609) (lf 128105521160357) (lf 5436448781) (lf 679987)) (node (lf 47832447049751) (lf 35737416622125) (lf 531472590289027094) (lf 3195139)) (node (lf 3394471143134332141588) (lf 34638710399027) (lf 8523604059) (lf 3293509))) (node (node (node (lf 40134925950981) (lf 139651399532616) (lf 40134925950981) (lf 40134925950981)) (lf 10773096719422698307588) (lf 125908377215173) (lf 15906726115)) (node (lf 1543675923) (lf 102816082665643) (lf 663625) (lf 8523800679)) (node (lf 1253401) (lf 97318524526761) (lf 119311307448473) (lf 3326221)) (node (lf 6375612447) (lf 68723839311931) (lf 6308986960) (lf 3162463))) (node (node (lf 110512261177481) (lf 56628003282983) (lf 127008023060679) (lf 1957999)) (node (lf 14161240211) (lf 216197523944275980) (lf 14698602707) (lf 8389607516)) (node (lf 119309428007049) (lf 11289668611578869858322) (lf 14967070875) (lf 3195163)) (node (lf 2214846493) (lf 69823350956091) (lf 15504007331) (lf 139648178307096)))) (node (node (node (node (lf 1335429) (lf 116559775957036) (lf 1335429) (lf 1335429)) (lf 106113677861009) (lf 35738221944865) (lf 531485236082262086)) (node (lf 918828892453707908) (lf 1035927981531652258) (lf 8560262142083443769480) (lf 901168)) (node (lf 702645114753925252) (lf 4228243495) (lf 121510330671253) (lf 572022031244836926)) (node (lf 102815008776339) (lf 828762948696850582) (lf 139103053766869) (lf 3244349))) (node (node (node (lf 11074084997) (lf 117659958689846) (lf 11074084997) (lf 11074084997)) (lf 15235080355) (lf 55530505183301) (lf 128108608659625)) (node (lf 5436219409) (lf 8560118009301034123428) (lf 14832771277) (lf 2007219)) (node (lf 87421443301523) (lf 4362477615) (lf 122610110881943) (lf 3285391)) (node (lf 88521223397517) (lf 34638576115755) (lf 8523603999) (lf 3227975))) (node (node (node (lf 40134926082057) (lf 125358687682646) (lf 40134926082057) (lf 40134926082057)) (lf 125905692565667) (lf 117111747289221) (lf 1071986469458690218)) (node (lf 1812127763) (lf 129205167038635) (lf 14027423944) (lf 7986798647)) (node (lf 18143619751945) (lf 97318390276241) (lf 119311240331416) (lf 3260687)) (node (lf 4228112407) (lf 35738221912093) (lf 6174670880) (lf 3318163))) (node (node (lf 1155085) (lf 56628540203047) (lf 1646665) (lf 8523735143)) (node (lf 46730922074131) (lf 97318390292621) (lf 1744981) (lf 141304224719085)) (node (lf 7969822186296669536392) (lf 12550824099) (lf 6241869909) (lf 3195173)) (node (lf 35736342732825) (lf 69823350956079) (lf 55531981545509) (lf 109961632350236)))) (node (node (node (node (lf 872488965) (lf 1572928) (lf 872488965) (lf 872488965)) (lf 2617548835) (lf 35738154827808) (lf 131407277777123)) (node (lf 148437157003280) (lf 26940786647049) (lf 181426532859980) (lf 974947)) (node (lf 17044108140563) (lf 11879702695) (lf 9002984002601856041108) (lf 140754603065566)) (node (lf 981871590655615122) (lf 106115288719513) (lf 121510330736797) (lf 3162431))) (node (node (node (lf 13221601413) (lf 125356808634426) (lf 13221601413) (lf 13221601413)) (lf 1351717) (lf 55531042086981) (lf 128108541313192)) (node (lf 11879456909) (lf 8560118009301034107016) (lf 13758931085) (lf 134155586912434)) (node (lf 118208171548823) (lf 35737416605713) (lf 999917878962176198) (lf 3178761)) (node (lf 720662262378037388) (lf 4501284809600976371738) (lf 140202699579551) (lf 3195211))) (node (node (node (lf 84122371432581) (lf 126459138850916) (lf 84122371432581) (lf 84122371432581)) (lf 125905692565637) (lf 1026932878649892996) (lf 139104127590605)) (node (lf 10134659219) (lf 837765199746654370) (lf 6107603027) (lf 8389615707)) (node (lf 17593863929864) (lf 797232803100295312) (lf 6241869851) (lf 3227925)) (node (lf 10805829787) (lf 11658630518499585654812) (lf 6778806307) (lf 3285391))) (node (node (lf 9887797121271134789636) (lf 96218610196643) (lf 44535120437257) (lf 69826438324271)) (node (lf 46730922074117) (lf 130304007577765) (lf 51132995510293) (lf 1153060609204256988)) (node (lf 32437673631771) (lf 34638307680279) (lf 51133398294557) (lf 3211559)) (node (lf 4362346525) (lf 69823216705591) (lf 6778552356) (lf 138548935098396)))) (node (node (node (node (lf 1409392645) (lf 1867876) (lf 1409392645) (lf 1409392645)) (lf 2886000675) (lf 106115221553312) (lf 131407143526599)) (node (lf 11678236816) (lf 26391030841352) (lf 15705260236) (lf 1007699)) (node (lf 47830836387863) (lf 16040452263) (lf 52232641470535) (lf 17249059008)) (node (lf 33537319477269) (lf 105565532897432) (lf 995415378645057692) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 117660629778496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 24741763391493) (lf 11953940565911115702276) (lf 8255299691)) (node (lf 14027071633) (lf 10994520702001000833058) (lf 8707854109071898083468) (lf 1040503)) (node (lf 118209782210711) (lf 4362477609) (lf 999917328870719638) (lf 3326217)) (node (lf 990879889489035404) (lf 12550750362) (lf 6376104017) (lf 3342667))) (node (node (lf 110511187370117) (lf 1368103) (lf 56630687899719) (lf 1135037413930598604)) (node (lf 10403111059) (lf 26941055131685) (lf 12470404365078758055954) (lf 8523833403)) (node (lf 119307817394327) (lf 3691405347) (lf 14967087323) (lf 3211543)) (node (lf 14966579355) (lf 11658900736126696652828) (lf 15504023779) (lf 3187075))) (node (node (lf 112710479126669) (lf 127005338443943) (lf 43985364631560) (lf 131407411994799)) (node (lf 10182981046451145187332) (lf 1062946280693907596) (lf 414377900465750036) (lf 139104597410012)) (node (lf 10404369013426501156891) (lf 531458844581576742) (lf 6241820701) (lf 3162411)) (node (lf 4362346513) (lf 69823216672799) (lf 9003074085041039229092) (lf 102265856147496))))) (node (node (node (node (node (lf 286739) (lf 1409068) (lf 286739) (lf 286739)) (lf 88521223381137) (lf 35738356260913) (lf 1892455)) (node (lf 112711552966797) (lf 819750800968704162) (lf 7969930299079227113608) (lf 139654017630382)) (node (lf 117108525703317) (lf 4228259887) (lf 121510599237829) (lf 572024230805094462)) (node (lf 102814874558611) (lf 828762948696850582) (lf 51132995575837) (lf 3309875))) (node (node (node (lf 4630814725) (lf 105565330604086) (lf 4630814725) (lf 4630814725)) (lf 12013838499) (lf 1153027619828400288) (lf 1071984270166769830)) (node (lf 5435957257) (lf 128105521225897) (lf 6241755205) (lf 549504032302579762)) (node (lf 10256632915856673923090) (lf 3288719405) (lf 531476438915268630) (lf 3227907)) (node (lf 3394471143134332141580) (lf 34638710399019) (lf 6376087583) (lf 3342661))) (node (node (node (lf 22541666230281) (lf 117661971955796) (lf 22541666230281) (lf 22541666230281)) (lf 10773348923200854310916) (lf 117111478853765) (lf 15906726059)) (node (lf 1812111379) (lf 129204361732267) (lf 5436416017) (lf 8523800663)) (node (lf 18143619768341) (lf 106114751783085) (lf 119311374647496) (lf 3162383)) (node (lf 2080595991) (lf 33539064438813) (lf 6308986912) (lf 3211615))) (node (node (lf 110512261243017) (lf 56628540153895) (lf 14362935495) (lf 7449960551)) (node (lf 7748434236364146507923) (lf 270242368941539340) (lf 14430134419) (lf 8389607484)) (node (lf 6789122479188201341064) (lf 12550856883) (lf 14698569883) (lf 3277083)) (node (lf 35736342749209) (lf 35738356211759) (lf 15772442787) (lf 92369446043676)))) (node (node (node (node (lf 1335443) (lf 117659287601196) (lf 1335443) (lf 1335443)) (lf 725166411895472272) (lf 35738289143856) (lf 531485236082262054)) (node (lf 253969) (lf 1384489) (lf 8560262142083443753096) (lf 7382630448)) (node (lf 954846693886673028) (lf 7449468967) (lf 9003002018649834406084) (lf 141304358887647)) (node (lf 120409073901723) (lf 101167352037526) (lf 121510733455517) (lf 3277117))) (node (node (node (lf 13221568645) (lf 109963645616186) (lf 13221568645) (lf 13221568645)) (lf 12013887651) (lf 55531042054213) (lf 128108608430249)) (node (lf 2951695242168969035784) (lf 8560081976655523119240) (lf 15906513101) (lf 1859795)) (node (lf 100615582834835) (lf 35737416605737) (lf 119311441649815) (lf 3293443)) (node (lf 121506840682651) (lf 4501284810151336230954) (lf 12913288357382577635358) (lf 3260743))) (node (node (node (lf 9740061028098951421956) (lf 126458199326806) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 95119098552453) (lf 125908377182341) (lf 139104127639781)) (node (lf 3422740499) (lf 102816082649251) (lf 14027423888) (lf 7986667575)) (node (lf 17593863946260) (lf 106114751766673) (lf 1794139) (lf 3293455)) (node (lf 6375596055) (lf 68723839311917) (lf 1859683) (lf 3342687))) (node (node (lf 42334217805837) (lf 10846928735012546469922) (lf 44535120453701) (lf 7449927727)) (node (lf 46731190509587) (lf 95119232770189) (lf 51132995625029) (lf 141304224719069)) (node (lf 7969822190145161576584) (lf 12550824083) (lf 8389369947) (lf 3227941)) (node (lf 2214830105) (lf 69823350956063) (lf 6778798148) (lf 116558702215196)))) (node (node (node (node (lf 1409359877) (lf 1638472) (lf 1409359877) (lf 1409359877)) (lf 2885984291) (lf 141300197695665) (lf 131407277777095)) (node (lf 1302673) (lf 26391030841380) (lf 1794253) (lf 974931)) (node (lf 30238247673875) (lf 16040468655) (lf 9003002017000365523092) (lf 17114710238)) (node (lf 981886983952621714) (lf 101717107875993) (lf 139103053717661) (lf 3211583))) (node (node (node (lf 11074183301) (lf 126456320278586) (lf 11074183301) (lf 11074183301)) (lf 24741763391523) (lf 55531042021381) (lf 128108407095464)) (node (lf 10805715081) (lf 1400875) (lf 15906611405) (lf 16980549861)) (node (lf 118209782161559) (lf 4362477613) (lf 999917878962176150) (lf 3211529)) (node (lf 990879889489084564) (lf 102816351084699) (lf 122610177982622) (lf 3244363))) (node (node (lf 92918464454789) (lf 774711505958748292) (lf 1026937276696404100) (lf 139104127590573)) (node (lf 10403094675) (lf 1053937981860438178) (lf 5704933395) (lf 8389615675)) (node (lf 88520954929301) (lf 864788446778294416) (lf 6376087635) (lf 3277077)) (node (lf 10805829783) (lf 11658900736126696767532) (lf 7181492323) (lf 3309935))) (node (node (lf 86321394720901) (lf 100616656707747) (lf 43985364631620) (lf 69826438291503)) (node (lf 46731190509573) (lf 130303739076749) (lf 50583239802948) (lf 140754468897004)) (node (lf 50031738724379) (lf 30239992635415) (lf 68725718605853) (lf 3227943)) (node (lf 35736342700049) (lf 69823216705583) (lf 130307497681093) (lf 139648446742556)))) (node (node (node (node (lf 2483134469) (lf 1884262) (lf 2483134469) (lf 2483134469)) (lf 6644097059) (lf 140750441873584) (lf 131407143526567)) (node (lf 1187857) (lf 26391030824968) (lf 1679437) (lf 1007667)) (node (lf 47832447000599) (lf 1071953480082866342) (lf 52232641372183) (lf 17249042624)) (node (lf 51131384602653) (lf 101717040758936) (lf 1135028616763637916) (lf 3178821))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (lf 55528357437477) (lf 117111747322053) (lf 7449960491)) (node (lf 14027202705) (lf 10994736874783114616866) (lf 1712209) (lf 974951)) (node (lf 819742003801809042) (lf 3288670225) (lf 119311441764553) (lf 3178765)) (node (lf 1302559) (lf 102816283967642) (lf 6376103969) (lf 3227987))) (node (node (lf 110512261111941) (lf 30239321546787) (lf 179226167279687) (lf 1135037413930598572)) (node (lf 12013723795) (lf 33538393350181) (lf 14430150867) (lf 8255266875)) (node (lf 88520954912905) (lf 3691405331) (lf 14832853203) (lf 3227927)) (node (lf 14966579351) (lf 35738356244535) (lf 15772459235) (lf 3219847))) (node (node (lf 112711552868493) (lf 127005875314855) (lf 43985364615176) (lf 140203773485231)) (node (lf 86321931657363) (lf 1062944631225090188) (lf 50583239688212) (lf 2089087)) (node (lf 10404369013426501148690) (lf 531458844581576726) (lf 8389369933) (lf 3260715)) (node (lf 87045020344130017658339344) (lf 96111964126363120197550110) (lf 8707908163813707907236) (lf 109962437656616))))) (node (node (node (node (node (lf 141839281831940) (lf 102266124582956) (lf 141839281831940) (lf 141839281831940)) (lf 106113677893785) (lf 35738356260897) (lf 61029808365639)) (node (lf 918820095555379332) (lf 1035923583082487970) (lf 8560226109437932765320) (lf 7449747505)) (node (lf 117108257235077) (lf 7449485359) (lf 119311307415701) (lf 572024230804963390)) (node (lf 120407060603027) (lf 101167352135846) (lf 68725718556701) (lf 3178813))) (node (node (node (lf 9463472261) (lf 109963377180726) (lf 9463472261) (lf 9463472261)) (lf 11476983971) (lf 1613893) (lf 1071983720075411622)) (node (lf 3288604689) (lf 128105521160329) (lf 6241755149) (lf 2007267)) (node (lf 10256777031044749778962) (lf 35737416622121) (lf 122610110882003) (lf 3252619)) (node (lf 3394471143134332092428) (lf 34638710399003) (lf 8523604055) (lf 3162439))) (node (node (node (lf 40133852274697) (lf 126458065109076) (lf 40133852274697) (lf 40133852274697)) (lf 95119098552483) (lf 125907571875973) (lf 16040943787)) (node (lf 3422724115) (lf 102815948431523) (lf 663569) (lf 8523800631)) (node (lf 13745439023113) (lf 106114751783081) (lf 119311374647448) (lf 3211535)) (node (lf 4228112411) (lf 68723570860077) (lf 51683221176352) (lf 3244383))) (node (node (lf 900803498022609028) (lf 30239724199971) (lf 15436677319) (lf 8523735147)) (node (lf 1220629) (lf 270240719472721932) (lf 14698569875) (lf 68727664771132)) (node (lf 7969714099905612644488) (lf 12282388643) (lf 999920078253867162) (lf 3178785)) (node (lf 2214846489) (lf 35738356211743) (lf 1053968771944571042) (lf 1277980)))) (node (node (node (node (lf 10872832132) (lf 1490998) (lf 10872832132) (lf 10872832132)) (lf 864779649745617040) (lf 35738289143840) (lf 531481387455791142)) (node (lf 385041) (lf 26940786663461) (lf 745549) (lf 655408)) (node (lf 954848892909928580) (lf 7449600047) (lf 8117540287063797563540) (lf 17181958382)) (node (lf 120409073868947) (lf 100617260679318) (lf 139103053766813) (lf 3309885))) (node (node (node (lf 10000375941) (lf 116560715481146) (lf 10000375941) (lf 10000375941)) (lf 15235113123) (lf 46734143692805) (lf 128108474212521)) (node (lf 9731940489) (lf 8560118005452542083208) (lf 14832738501) (lf 1859763)) (node (lf 118207768879251) (lf 26941055115281) (lf 122609976631447) (lf 3326211)) (node (lf 121506572230805) (lf 4501284810151336230938) (lf 140202699612375) (lf 3342663))) (node (node (node (lf 9740205143287027277828) (lf 138552827412566) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 125905692598437) (lf 1026937276964864197) (lf 130307900350637)) (node (lf 5570224147) (lf 129205167055019) (lf 1728595) (lf 8523849851)) (node (lf 13745371906056) (lf 106114751733905) (lf 6376104027) (lf 3326223)) (node (lf 6375858207) (lf 68723839311901) (lf 6913040483) (lf 3211631))) (node (node (lf 9887797112474236461060) (lf 10847144907794660253730) (lf 40136939708425) (lf 8523735087)) (node (lf 15944596496389) (lf 130303739125925) (lf 51132995624981) (lf 141304224653533)) (node (lf 7969822190145161560200) (lf 837769598262853778) (lf 6241869853) (lf 3309861)) (node (lf 35736342732817) (lf 34638576148527) (lf 6778798116) (lf 117658213859356)))) (node (node (node (node (lf 2483101701) (lf 1736788) (lf 2483101701) (lf 2483101701)) (lf 3422855203) (lf 141300197695649) (lf 131407277777063)) (node (lf 1433745) (lf 216195324652584968) (lf 1925325) (lf 974899)) (node (lf 47830433718291) (lf 11745452199) (lf 9003002018649834291348) (lf 141304359002305)) (node (lf 1286173) (lf 106115288604825) (lf 139103053652125) (lf 3277119))) (node (node (node (lf 13221666949) (lf 138550948364346) (lf 13221666949) (lf 13221666949)) (lf 55528088969251) (lf 11953868503918762827780) (lf 1925227)) (node (lf 14026940553) (lf 58827831877675) (lf 14832738445) (lf 16980549845)) (node (lf 100615985488019) (lf 3288702993) (lf 972895731106496662) (lf 3227913)) (node (lf 990879889489084556) (lf 12550815914) (lf 139652943790238) (lf 3260747))) (node (node (lf 110510650499205) (lf 1026915284316102818) (lf 1026937276964839556) (lf 130307497500845)) (node (lf 12013707411) (lf 1053944579064422562) (lf 6107619411) (lf 8523833451)) (node (lf 101715094462613) (lf 1466419) (lf 6376087579) (lf 3326229)) (node (lf 14966595743) (lf 11658900736126696767516) (lf 6913024035) (lf 3342703))) (node (node (lf 95117487743109) (lf 127004935774371) (lf 360328107062231048) (lf 13503584176538450182190)) (node (lf 10182728842672787832836) (lf 792728653582860428) (lf 50583239802900) (lf 140754468896988)) (node (lf 10404224882845128286226) (lf 34638307581975) (lf 6241820749) (lf 3309863)) (node (lf 2214797329) (lf 69823216705567) (lf 130307766132933) (lf 1376296)))) (node (node (node (node (lf 4630618117) (lf 2064508) (lf 4630618117) (lf 4630618117)) (lf 3615787041520735256611) (lf 140750441873568) (lf 1071984270166999238)) (node (lf 1140957193) (lf 97318121824421) (lf 5436448837) (lf 811091)) (node (lf 30238650327059) (lf 1450033) (lf 531476438915366982) (lf 3162371)) (node (lf 51131384569877) (lf 105565532782744) (lf 1826911) (lf 3195205))) (node (node (node (lf 22541666164741) (lf 116561655005256) (lf 22541666164741) (lf 22541666164741)) (lf 55528088969221) (lf 125907840344261) (lf 549499634860179498)) (node (lf 7674638256168252833928) (lf 10994736881380318601250) (lf 5436448841) (lf 974935)) (node (lf 963857191877664914) (lf 4362477585) (lf 119311441764505) (lf 3195149)) (node (lf 2214846487) (lf 35738222026797) (lf 6376005665) (lf 3277139))) (node (node (lf 92919001391241) (lf 56627600613411) (lf 179227241021511) (lf 1067481769849749676)) (node (lf 14161207443) (lf 26941055082509) (lf 14698586323) (lf 8255135803)) (node (lf 119309428007061) (lf 3959840803) (lf 14832853147) (lf 3277079)) (node (lf 1318945) (lf 35738356244527) (lf 15369789603) (lf 1245208))) (node (node (lf 95118293049477) (lf 100617059360931) (lf 110514274869385) (lf 140203773452463)) (node (lf 117108257235091) (lf 1062946280693858444) (lf 121510599237843) (lf 69827243663455)) (node (lf 87421711769747) (lf 531454995955236886) (lf 6241755165) (lf 3309867)) (node (lf 88521357631641) (lf 96114251527134608856825886) (lf 9003056068993060733092) (lf 116559507521576))))))
set_option maxRecDepth 524288 in
private def p2479467 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x290e02a82a8948319ac3824a3f8b3e1c5251ec5790dc528ee2ef823094731a842f74a3782720e2251ac2c7076d28ce16482309463167c3834a2f82760e22516c4b5096e0bea515c36514530b2c1db4a278c821c3a512c2290d65288e0c983b8944313c427a4a1f8cc61a2250ec5c308da147a10fc25d043d1d9e331862683fb024c0fe87450fb61d9a153c2a70909286e132866b0c2128662138a028ed71f743b54a1788c614e250ac7210f39284e194833d14230ffc3cbc79701251d2e3e9874a941f14743074a0d898e0cf43464a0b873a106a504c55f077120e641c85a71061281e03c81b2940b04441bf4a0389a213d2500c69b0dc513c634f84f10be127fe09785348bfb093c2ed85fc93fb00b42ff49fb87120e1c09888da93f309e41c349f78aba156c29949f5822214824f9c6b10a69231e1a788c693e304d40b649ef89a2116c29149ed80be02fa4f5c6e713d31a6c27a46038c061a9c2fe49e78d2a13da4f2c4d10a45278e24c859893c3130c347494780ba251a4efc6cf0dcd2776088859f0a69276e32382d493b31ad412885fa93af091c16382f693ab0b1c11849d389ae168428f49d18d9e1c1a4e7c079040a06ea38fc7db0e3e001a3d0c7d90f41273608e814e9397019415847378fb21cda4e4c5e30d65271e0da81b30aba12dc2cc49c5872223224e1c5370a72138c2db49c1869210724dfc6d5137b160437347bb8f76124a4ddc5950a2126e626e853d0a2126de2c58566936b131423d45178d62144a287c50f0d52145a4d9c111029926c6268842d09f126be0328488935b17542eb886a935715e427b49a98d3613da4d3c119022a1c9a4d2c42d130d268e261847c93430474366837c933f116c3074783869a0d1404d434186821e0c049499d83da172a4cdc33508251d1e3a3809293330cd44c849978b9e182a4cac08505f925a632c8968932709f41c3499183e6104a4c7c4d109ed25d60788974931b130c2e5498b82720e2a4c4c3c113111ed63da8492931307ac20749878b9e17b24c2c1350a6d260e21685f2930307e40a6497f8372258e06d896292fb17c44bdc69f09f125e621684fc92ef04d41c4497583da25ce025815292e318ac2fd415982b20aa24b7c275070d25b6224860092d708ec14e47b7877e1032395c4930e561eda4b4c08505fd259e13083ef06f5259618b822705ad258e0ec819492c3012c0a7495f888e17fa4aec6990bdd256e16582fc926f176c315893692b324f412882af0bf617fc258802d08a1255e261847a92ab176c23186290c452206365888092a717bc34c86e492a3099414a494f84ca0a623d8c4c1098e124c03787b10fb61cf24a0c58b128109661b283b884af095c0058258929b157c0c9494b84160d3c1cb84229293085c1224401812610043cbc74b0fa61e5a4a3c251055d25160eb89438172026a4a0c4df0a2924fe2ed84430c5217fa49ec6b904a211342ff493b8262026a49cc4df0a1924de12485fa926b0fa438349338d9e1b8a498c5dd0bf124be0838512925b016c2228488925700bc01981670a621212494c0b9062a026a390c7210f62124a493c13511a1249633585a70e11248e2e785ee92430df41bd812104d6247e1348726923b1f74391491b867e2466263868e922f11a43168464922b0ee4489c5630e292446320868306320eda487c0a301421042486c6390bd9242e0ed85630b6d1c2e26885208e131c2c348870892131a5c34e8706920f0c6c18a82b0920b1b1c1f9837c9207133c29a49018d3a1b9a47fc8fb11fb23a404d48fb85860eda47cc347083523de22185f891eb19ac34448f38e2e1bd2478c4630a7522c60c288b08f671ecc24948ef848e08c2476c1050b2a1adc26e851091d70d94474c1810771239e2d3870691cb0d0c04d48e38a8604140b348e18d6e22a246fc2b104420aca46ec5790b95236e13c809a91b3092415748d78caa17ea46ac4b1095e1bca469c27d055d1eb63e987ac91a3118c29b48cf8d9e1b92466c3cb0825232e35c84430bfd232613c838c870b09d41b38384918f0d1c04d48c589be144245ac6b90d5a177c45a85129187118c31148c18eb61d8e3ee8762917f1ad432a86f4917b150c07f816a917715ec27e48b9872e204a45bc5cf0be122d607f800e9167134427c48b189c203923bec7d30ef91d663ed8758915f0fcc38348ad8cda1994455c09309261d1c3ee87b28a031ab428085fe9153165437b48a789ba14da452c57b114707cc2e248a18bb618ac310489f83b2036c09e489d8cd61a2a44dc1eb0825226626e8534912f165437d489584ca1832449c4dd0a65224607f84e10a21223e2c386e6911b08cc159488b807a0542444c09300a21d143ed8732910f1b2c30686a106fd221603c82fe8e9f1ebc398c0930e621d3a441c5810b892206132837a90c31b2c430487f85fe0bec11182d690fb07e4207487b83e6103a43cc4e70d6521de2e78875847a17ba393c00701261c8c3ee87468e4b001c393872490e7138c29d48718b1621be2c8849a90db10cc435c00709261c943ec87b490d31b54372472f800e1cc439748678daa0f0c37247838e8a1f6c3c14833905a20cc4178865885a13d2431c223001d2186132860d0d420dea42fc26b0cda183242ec1230b520f9c42dc5210d460df242cc4c10afe172a42bc56f0b42171242ac4430a19) (q (ReplayFast.packedGroup 6 0x2b43ef4b4d83e2172a5a5c23305292d263478abf098e1d1a5a3c3c110f52d1614a801705352d0e39187250e8e19a43da47b787c61eda5a0c04b05312cfe2b585c4967b175c3074b3b8f4210e259cc329166f0c3c3454b35800e1e3a599c7bb0e421cbc3ce8b3186be294421c4b018cd21a2a57fc03f004a0a72564c4c10aee170a549c4f7094a13e2489c19d09ed17ae0a9803f12e61d143ce87470db61aec2f58a931602263c57f88b2828b18a456440ad828a244c07380f101d603cc4108aef0fce1c5c1cf81f90676104c1df81bb036a2014208806b00fe0f741ef83e1015a203c3a387230422003c1b480db0711244e5778403073e20840fc833b029a104c08883bf078220143f3841107ba203c1c486ab06d20d9c37d800f0ca2196403f868b093606dc3318912965f0794596c3e1081d2c6e19383df08192bbe41087171025279e32a86b50df5051658d89e701ce03c4079880f0fce24145498145037601ac05649e7955e1aec4f38ab38db62c54577814c93cf1aec36d880f06b20fcc4828a930e0e1c141bd811500062c94333826113ce2acc586874696570cec2084b29867207d42084b2783ca07340a64b2589a6153c27b4b238dfa1c6a58dc3710d761b6c58d86b510362c445858b1f0eb61d1c02281f7098e2abc0a885c901d6169c0944b1f8bd603ac0798b0f0e4517ae57985ea96371aec5888b0b1636039c07880eb01e61f9c0dd806b163e1d1c590c1f701592c7e36d80e7036a05c458e8723161a2c3c4028b0310352c76269856b0b46156258dc6bb16162c4436d8af3155e1d1c2f5881b161a2c0c4024b198b4e206258bc4d109aa247648e812895df1b6c0e68aee962b07040e187069627255440e40ad808a0cf426380ac961f0d7c5874b01829a054c5798aaf007e1d1c3a5879f0bd61d7c580812896231b6c2d58aee961f08dc2e984f10d492c361988abf8d1e1a2c2608abe96171b6c1fa8b098cde1c122f5c5eb0d460d7c1b084f9160f10d43914b038caa1bea2f5c5eb15ea2c0c4be45eb846e08fc39184d50d4a17ac27c4b0595ea17cc581c4330f652c0626a84f709f22bfe2bb843895fb198c310476784b61d9a57dc3e30e0d2b2e1f18aca95f319ac361870295ef1724343870895eb17442f74af389a615ac27b4af18cce1a2a577c3f70e0d2bb621384ba95d710fc31485f895d3193437d4ae787c62622572c1e702992b8e390873c95c3096c56fc111071d2b7622c86630c3d2b6e1f583ed0e592b66329864d09352b5e36d83e311cd2b56320868095a7034c09f4ad181e215ec27b4acf81be1aca566c6db11cd2b2e36d8a409593118c2ed89550c3e0c6c34182850c8208842fd4ac786622782562c56b0aee1eea561c6630d152b0626284bf15612afe33387b2957b109c55dc45908e9239e36288e694831b0c5204ab98e5a1eac22f4ab78d96099455ac5cf0c1d2ace049874b0efe1d9415e817907652ac62d185ab11552abe0228aad83ee054a555c1f701592aa6025829c954f054c0a68045134d2a9601f82989547135408a80d093cf07b44f34aa189aa13da54fc6590ca2126a54ec6c704c20dea54dc4c111552a662cf8a9788b214e2460c0cb02f223040934a958d5a14ca3dbc32d0f6d2a4e1f986c706b22414547837a93cf03c40a9814d007e01142bd8a8f13ce0dea481c59f1205255e0258956951f09845474a91897a1232547c25d134d2a36198868e9517097411a829895131d3c2304a87866a1a3a1a9c09506a52a16363837a950716040f981a29503076406d814094ff1cc43e64a7d8cf2178432548e58696239253dc05f013529e61c9841b0f0604c453a4a7786920e5c20d4a7586ca0e22539c36d14e328a424d4a6f8d72177435947bd86da1ef242ac6b910a929b617882ef007529ae0c4825894d312d4258851494cf1f041dc4a6586ca0eda531c055017d29861a2834d0fb9297e2e886a494a3174c352492b8d7218023eec09b0fb706041dd47d98dd21b942ba85890da21ed23e9c36b07791f2e0b781650a7e05023e1c6ab0d6214523e0c18f001d1efe165849a8f7b0dac00747b98a8224aa3cdc6cd14a11e663cd87988f231e6c3c847818f361e023bcc79b0ef11dc63cd87708ec31e6c3b047578f361d5a3a1c79b0e851cee3cd873a89271f2c24940938f96024a003c7cb000d1e8e3e587a28e731f2c39c47298fa61ca226dc7d909b51dd63ec87748edb1f643b6475d8fb21d723a9c7d90ea51eae3ec87aa8f671f743d947238fba1c8a3cfc7dd0f3d1e263ee87888ea31f743a8473f8fba1cfa3a2c7db0e891e4e3ed87928ef71f6c3bd47a78fb61f0a3c2c7db0f4d136e3de84da8e9b1f0426d47498f7e136a249c7b909250d8e3c2836281271d3404947458e8a024a396c7490125001e39680068e531ca400349218d922482509c33b142527ee1ca89fa9257009c49548ff86ca23fa42ec6cd10b926661e5899890bf1b2c42f45fd8c5617f24dbc4df136d24b62a1892c92b719444ad4a5d86ca23ea482c359120924fe35c893e92831adc4a049db8632276a52dc4bd0d1929663358a578b9e183252ac9a90dcd294e231861e94a3134408e8520935f118c4d74a4f8ebe1d2e3a58092949b049c48ec007123a1d6a525c68d0cc61c52524c4d50d491e5e3cb83fc948f09ec18e4a458fba0094391c723000d) (ReplayFast.packedGroup 6 0x33ba684c66b17c1341e36183eb0cea1c12682c05d04a20aca681c4ad099934063678a4099ff0f3446744578962115a67ec6c716a61d1c67dc5ab0e0d33e63618a5899ef0da404d8137071133d603182b299e72a6c343863e99e31d2c3b288ab02f21b741d74cef83b204fa240c6210902189a676c1050a86143a675c36705020e2a674c06902d9339e0b4802902d93396005828699c7161c4c74ce186ce003a4c5c3691315337e1288cdd8492003a66dc33b0819336622d86c50b4e182c34c8702926b1aec49a494383a6250a312c62d08c618921e2c3c5075d0a46148837e99af26a43714cd589f21a7c2f64cd38ade168c2e24cd18986170a5d5c5d11755333e1cb834f068e026c666c1310719323e09a853f114d15d62ba8c8e9997066c0cf85ca999315bc2d185c2943b168450e471f8e3e1e7421b48d3872a234a663c25b05593316083800e99870e54098816c998305bc0ea816a997f1dd43964cbd8bb632ee35a85f89973082465c4c818b1e320265cc201013525562ed895517ba294a65bc6b50ded32d605180a50d1d32062cb849a9253107c20e8c811251320e64186e497e7118c5f948f78d7223da659c0a501421722658cbb30a3d32be0c18566995b116c2924cab83ee0542654c26104ba1c9a148c291029d329e1bf860f0222116429b4ca58d96047422d8c9e994707e42bc85c499432fb43a34c9f86fe327635185229937039c0a94c99823a054264bc14f192b03ac0798722992703ac0a74ba397460542648c56d191f1b4c3734c8d83be106a645c40d082630441f281fb1155322619c81fb0825321e0ee8140990b16a42d088aa99071a642f64c8183ae1c4263fcc5d0bd931f61f688aa98f70cac4558c798da21b9263bc50f0a22111463ac4e1001d31ce3378667115531c60168039055d31be26188f498db0404084800e910707b44414c6b8ad2039c5fd4c698cda1a32633c0c30249319622d847a98c71364630c75d0249317e361866b132d317634c86e298b718ec3524c59879a103262bc36705020e3a62ac4c30b91314e0738512827b14dc29981dd01a604f2628c5bf0d19313e52086990c1531363438a9b0dae1c12625c4110e12239c0f4866f18931b645a44c478a6e270c3588a2e985330a42fc4c458e8a1cf40374c398dae30e2621c4d10a3d31061f58c3f86561042066c0cd024930f626e850c987719ac52087090dae2ac261cc6d9115530de2158474986b17843594c33820e144c016816a9863162c2884c2f8db21c0a616c445125d2a6e2638a9a985704744d086a30a4130a601c8450984f130c3464c2583f21042611c69b17c130861988aa8983f217c4d34c1d895e180a60dc33b155130661258253001d305e2ed8622982b1ac42884c138a86144a608c3e7181f07a42074c0d86fe0dec39481cb0ebe049a605c3c3102130263918c078f521172601c317180528d61b58a34980b0db40c283b89807089c16a4c0188ba2ffe3d587b497fb183430582630e9d2fee0a689dd0b891d3e3a7845c97f31434288803708a5037606e814097ef00fc077815297eb1a74382493b87260e1c1c4828312752fce09a88a697e30d9c1b4800e97df046c08b872692a308f4198895097db0d6c1ae872297d710dc3cf873497d304741c04be78d72110c2ff86a70d5a144a5f2c67d0e1d2f8e132829a97c31b142d3870295bb1b1428f8add0e052f7e19789a697bb0c6c1424bdb885a2f662f6869f09e92f5e2b886e697ab04e427288d097a70cec44d4bd1898e07dc46e4bcf8c721a925e6c68f0d1622b626384c111592f2e1f98acc9793161c4ef4bc7878e277a5e2c6d5178715e43734bc18ba221d25dfc1bf039a1712528c35f14a129261b08a48977b0c341838294911f1b541e4888e9777091414c4bb98ba217b25dbc5d50d49259e1ac8966976b0d6408c8b6097671a7c3074b778e3e2dda580c32916012ec614a8baf84b60e1a5d6c0f30e492eae3da8ba98ba61c925d3c4590a7502b60568810974b15e44ef4ba386ee0a6a584c7b316a62c244554ba1864e0fac2064b9f886a08fc4be429784e20a5a5cac359172902b60568817173b1b5451e4b9b86b222025ccc3e313a12e5e1f98704972b0fcc1d946738ce61c125c9c339172307d42094b8f863e1a2a5c6c1e7023205425c5c59f0c8e1c525c4c32904c20a6a5c3c6670e092e16025847a9707160c3714b81839607141d94aff95fe10e25a8c5d316a12dfe2ed86290bf502b605687f696fb19943054b7b96f21c944b5c03f12d52de611a825d05292a3e1bd8a8f06f92dde3b4824496eb0d641be4b7388ba183a5b8c5df0c012dbe01f823f05392db634d86dd0dbe2a4c3dd4b6b80fe00ea0f2c1e5081d2da614e821305352d9e0f6814c96cb0c3414d4b6384e20a6a056c0ad103d2d861f8837c96b303ac089814c8bd71f3c33b40ad902e1f7c05685eb10212c7e35a881a957f1afc38545eb96b22afc2f54b0d8f6e201255fc0f101ce1aec36d8b0b16221f9c0dd81b50df201ac0b88b21163a1d1c58f8b0d10362ace32a88048bd71aec5858ab3155e1d1c57985eb03f22afc18f842110252d7e19d8b5d83f2104a5adca9f10092d665ad881316b20c7c2104b5b86762d665618b5496af1b044074b558e1e2082056c0ad10212d4e1fd83f90e8d2d4611b85ee969f079c0e5814c815b))) (q (q (ReplayFast.packedGroup 6 0x39be0ad83889cdb0d9451a88ff1c7201e410289cf0366163c2cb818509d230d661a849a9c7303f471c49c786ca04b40c280e51cbe271a735c4df1ab522c61b2812d1161399e1028e669cd3398c47e4e6780a601d4732c1bb0076165c2274e6385060e3a730cc810369397e0b083889cbb139409c80e5121634a26f7c36909ca04e46f780e49c6f178c71b4d9d9b3a2082727c18501c9252e4a58e4f0e2130ce09a853f1866003a4a3c6ab0d5e09f44a38bf09cb72a2423a4e5989ba1adc29a859f0a22395e2b485c49cab040c0298e53840a059a497c6b9125d38461b48e10925f11344974e5184fa333a727c5b30135393613e8ccf0561392e2d787149c931134129892a9c8f082c101809a9c8b04d453a4b6b82062daa46bc6b5049e235a721c53f11d929ee0b4816f026629ea720c3e50656103271fc205013538f61658a7c9c57198c7154e3b8cfe389271cc103001d38de140862291b309d446c4e3584a201d401d4e33820638c6029816e9c5b01847164e2f80c2026a716c20502dd38ae19d8c269c530e5413e838c928f18ac4a34e27939e23fa712c627122e1882711c6790bc2189a494c717125122161a5865911092a660888a989c4319343004e1f8d7a1afc4264e1d8c56176c49e8e1b97e21aca70cc365071d385e27588710fe5385670785fe9c2706d40dc81d50162083a6c3c4dd0a7a361a708c4e50d65383e224849a9c1b07b40a94e0b8e2e22a2704c5df0d65381e22486570c05381614083869c0711142874e0186ca1aca494c9290e1d37fe3ad81289bfb072c0a84dfb8bb6093c2ff4df984b60e32439c5af10e537de2b4850e8eb301c409487590e79140e35685030c0137d62e5854f0b5937ce19d841290ab137442a48658af221924e4c36b139137c60d981bb0abe06526f7c90b0a6937b604282f7145a00d40dd4d8989ba36226f5ca09093537a628680370a2102de05b80bd0561379e20b838890ab14f442a4de58ad21bea6f1c4e31ab5378638d86f89093110c28744a18b8a12842e447f3909234543f94ddf86ca0e2a6eec335077e376e1ee840c9bb307e44cd4dd783e626326eac427090d2e4619f8b909ba70cfc2084dd183f60cfc2094b4d898e2d326e7c1110719373639787ae9b97001c3b782429b93019c1544dc780fe06e22c4c5890dd12966394875501f1067e1328a588337067c0cd85c49b8b1d845624dc3898e07c42e44dc183da171265fccbf04e1244e0cd89129b7f1a6c57c4dbd844e0a126ddc1110a4936e62c083d113bd36de096838a9b6b0f745a34db3809e1cdc3964a95952a189a6d8c1fb0e6136be13283789ae709346b94dad8a7e224a6d5c6d5078e1b926d4c0c306fd369e19988aa9b4b0d7408a837e950b0d645424da38d1633cc3444da189861a226a9c5790dd10e061328d5286f30e0434b83789b3f0a0462b8157070d367636288189b371a84349837a9b33164c0dd49d584ee27526cbc9231035365619d87f692db092c32b896c9b271b3c4734d919b2210426c6c64f1b1936460fc87de9b1f2a7c37d4d8d8cae126a6c5ca411039362628681af0a25361e21e85930a19361637a84b50ded26d602489b49b0706d40dc80b101112a161f98a8493c7125c4f14d8181e62e7a550c0eb154102b620b80ac9aff1c8c3b982709afb133c27b47b18f620b8a6bdcc010c1535e622687c28fa70b443e94d77885a33526bac189036d35ce03f82fe9ae31c1c18787029adf0b3c1db4d6d85860bda6b5c189077135a632283b69acf030c0a849ff89ca27fa6b2c74b0ebe04a26b1c57d0dd135861c983889abf242444049d586d6178c12389d49abb34542884afd84b62bf26adc1890acd348e35b858b0de52c263638b08954701146554661808e26d232ec0eb15450d5632e84970cc10d461a8809706a9312e2d38c4a98f70cfc63d4a1d89ae2872681c6c51a45216e366885a98571b346154be98d9a2fa24acc2511a05230e1c888c2928f251c4ac49278a82249a686c6b91a1926fe1e489be98d30ca46344d59878e20424aac62912a92f5e3698bd695470d745514a83879e2a0a521c34b148534de35c8d369a1718bc6854d058c5e341258ec6d916392bae2ed8aea95d31ad45744d57881a104c1ef81fb0e592df626984d50e5e2df26aac227050d2df63d787bb08ba2df26a9c33b05293286022803f1941354605a80689a9f0b2c1de4d4d8886144a6a5c6510de92d9e08e8b669a93130c23a4d47902a34ac40c42ef80ee002401c802b05d20bbc1dc80bf097606b40c94d458a6214ac2424d4386da00340048a669a0718bc2238d0b1a06180a6a0c27d182d33d61a78cf49a7f195417f4d3d86ca0e1a521c24d1485230e13e862d1a7a230a600c5a70b4630024a3c62f128d34f635789929a7718bc2fc4d39864a1a2a69bc443126318bc4984d358202003a60bc62b182d34ce32686f487071ac41c1853a9a6328bc04d4d2f86ca27e2696c6b10a6534ae3358cd89a53139409c853a898b13140fd85ca9a4f13142e44d258b9e267a691c5a711ce1a6c28f4d21806e114268fc6cf0e05347633282b70c7d346e01682a89a3313a43594d1786d204fa686c93d089a34342ee8d158b26163424d4d138a26144425784529a2307b42c085ca9a1f0d9c4b74d0d927a0424356851497672ecc2914d0b80ba111c2434cef81b6) (ReplayFast.packedGroup 6 0x28c40f987e6946320642d38a3091d7049429d80651bc20f8c4088395071a23ac60288c9040a05940818e5c9bc3033440e853b0a82249440c4a319cbe171229dc4eb0a8a04d406681251bc2396c0738e6f06ca3a34233853b1cbe13da29dc4cf0d3628c429d4e5b819a04946f084eb0a8a04d423383951cde1ac41b483670a76167c72f8e5a9cf71c146838671156139ce34c86ff0c1939be09283951ce5397e2bd87e69bc313ac2a28135072a378407e8ce1820633841c58e5d84ea003a6f0c4eb0a8a04d42338de106d20d9c007839500b2059410281ff1193232404d4835906a2bee36d8afa9cb717140ef8dc49bc304d41ca838b1cde397413a8dc582ca01640074d558b7a103a4e7cba50af2273a630c365076e0e1c18b8d5484570d941154125824a204a5dbc0a903f904960928e93024a03341b88143104220743fb881f176e20642d38d9307da371440b8543102a116c28f89b50a4a13646308ada9b8b15e43784bb7903a207c3678d07032e050c09a853f0a82205c2338815174a15e460589e3098a28d44e7859f0b4616ac29d8d290e8e133c0078751135613d400880f70852031c5db88aa939f27444e3c4070b8922a661c86a4824b0494409483983fe06ca419c6b51c551fee2d48524824b208409281350222033440e88190b4e149455f845b102e150c40a4125824a2082115c2271d3d049606683710456049435583650ff63a22403c81915ae20423fdc1430ff61c6c45447fb9d020f8c4188833105d04963fb8125019a1ede3db8e89146a3a7a3dbc8051cf61f9a092cb0d0249057e35b8e2a824b08ac4e381251cb61fea092c0cd06e2050c3db88071d020f8c1f68839106220bc55f86f10ad2397c1c7838902be04944e781b504fe026c0c18a9f1bc104962b4814302be05840dd81b500fe021400780c1030e126c09286371b893a0640c85a715ae1c2433588348f6f1edc40849c7844e271a730cc4b103137c61c68317076d312e19d8c4a940f0614503809a98cf249442349c7819a3a7a419ce790de30fb42d3898f157e171463381fb0eba2b6a115c0cd0a82119c11586f10d561ac41b383650a763a241c68287013216dc2c78e2a8de30e24115c0cd0a82119c0af816104561ac41b4836706ca14ec4e38e8912163a840d9422b9be208ac1138e88845737c40b0815f019a1504233853f044e271c11586a70d521ad429d859f121606d473085690de20b2432586630e121c0c1f1869b106508ae1c7822b0d66138c54f8e809d5f19545b84227871e089c1db4df1819a37c474f8e889d5b17142bd88169d573a34754cb4710213a9e38d88be9d4b0f2c3f34df182be03342a084671cba3a7c6f84ea38b1e06d26f8c16102be37c44e38ea180fe003a6f8cdf1071e02641434e9f871e0edc18b82869d3b19447404e9b8b4e2afa41bc83719fe201a74ac3c31789033606688129a4f315440a40cd819a0e5413e8d271041377e1ca827d1a4f2e8440c85a715ae07c4408869b13ea377a5d0c1351c5107c62d3827d0e06198c1c386af1c490336066881282c707c469340cd8c0a0dc40a1816308d615042a188210fee206440b85a709a23a6455f845f0f521ebc3d58761019a18e40f481fb1d2a2e8455c46398b8a12842b587b2819b1b5c5f088e70c720fb406686a4981f0fb46074e998b4e310a74bc5a711ce340c50185c30dae1b6422f849f17fd3a5626881e9080e319c4738af3152613fe36b87b482c7058c27f8e9390423a4640f87e71d1f16041e789de9d1b0f8c40844ff82c613fc4108e8990221f9c1f18b4689ff058c1b284ff0fcd39ee1e5832d132113fe61a88170d6e13fc7154c35902a07cc2bd898c89ff1adc2c5859109fe30d273cc5691c571c6c37b4b658b4e13142e185c5097e102c0f4840711ce340c3848c3908e22d920b1c1631c5639e44104837909e2b5c41b4e2b9c56058c410881f102e14fc40c85a71b26389c4674e579ba222aa713c9e3080e395c406c1051c4d201e4068ad7100d39e640888170a7e2b5c40c4e5b95ae2002715c1631a93205c586c71b11c1202e41f809b1016273c2c7859709361efc2f086511c56192a4e3c7f7161a20420b1c82109d6151409a8d491d1239e46a484eb0a8a04d473d86ab1cbe39cc0b189c69a9313ac2a281351d1239ec2758545026a1aac1c48c571d1a1ad42758545026a1aac72f81631cb6397422c8815103610b46a44e5b801e1ad428c84eb0c0a3a3c3fb8ba11cb53a3e35a86ab0fee3a1403f81bb0b2e113c1c7803b04b608cc6ca82949d1b13ac2a281350d56397c744813518ae04d47334e8b830a003a733cc05001e1ad435584eb1cd201d473381bb04ae163c2cb8a2b093539ee2758545026a39ec744c15f01fa040c675800e9cf739ec0b0816317b639e44e3c4eb0a8a04d462b89c693c7207c1e68804938f39d427589c70a8a04d41b284eb102a003c40f8579079a39a44028075139e06cc4f1855f093612bc01d823304a6288440d4e878936165c0dd84b90df53a1640883bf1009396e40d8815102210b436d83e316221c1c206840f014e16fc72d4e838b2e02040dd4a21885a28844bc4e818e361bd273fc42f09e939f60f485c49cf72f6c73983651cf339d473bcc0b103d39d65d2881e9ce713ac4bb85449ce3014c0074bdb902a1c6c37b86f50ad2163c5ed8ad91035)) (q (ReplayFast.packedGroup 6 0xe5406688471036261409a89f30716116412d8852908f1fc405a80cd02ae20642d386b7072a22c40888abf0a421a6c57c884691631aac1c44157872a055c07e88b089130194221862f091120c66df8520900f04144dd47f1816a0e544188945103a201c1b287f0928b02d41ca8135019a0e3412d883113e61164429cab51039210629d800e906302d406688411062214c234881b00ca0e5431788d90912111c0078bf1025a0e22429c0cd10360e54032813502da0e241c686b117e209e429a89451a0920c605a8395019a119c4f988190b4e20c2420c0b5019a2104429881a91630e5409a8ce102ad214e1ca8065173218bc46c800f10a6040c23488b0973304b407e816a90a738e40ab4841816a0e54066846713e62d9442588531082169c41ac45b10692d9638d86f70dea163c56c4a318bba192a41acdbb10691fc63358baf14ad1fae3f88d2b0fd527ce09a8c46939f0f3c5e440b5816a204a29cc1cb0a41057e2b284e8816b057c05a85391cee362c73a88eb8fce041440b45399b1614e4406c1050fcd14e66c587e7020603f440b800f146a270a05ac0b50a72201a05ac53902be02d408288ea816b14e40af80b5101a26165188816907322943f3480d820603f440e83651b3e003a29cc15f016a14e408380ff09ba2fc40078d031017178c40e4539826a057c05a85391d12040c07e800f0de3315c40e4539902e04d405a80cd0de2207429c87e68de30d9409a89f302bd08ae27c84f7085a15a4419881a82bf1fdc0af8eab02be1f9c403815f019a04d41158e771cea205c26e85350b3e20445cc881e84570334476881702be3a2409a80b5019a207440886db07c61c1c2cf8535142e1aa45ed415f816a08ac0f980cd1b161bc42d385c5114a15a40af88168e9f363c40246f183e6207440c81350a72396440b453983e622942bd859f142e263440a422b8fce08ac29c881f139e205c3788a2b1a2a2032378c81f13c6233a29cc5a706ca02d4066837102862c3440e8539102e1c2c4028111065a39a4102874f02ce103405781bb0ad21bc23a7c20502ce01840578815037615a45b24539816a2c3440e85a7019a14e40888abf1a9114e652e82d906ca23a429c874f101514e651a85191cda23fc102816700c2399a115c7e7019a08ac40c447f830220e2115c36511d204d46f7822b1cc6026c102816700a6315c0074157826a311c4bb816b0a72119a05ac813130a02d40ab847f020e303c4034d1f87822042607c13515972fc41c4447f930a02d40ab8605019a2b2c23f8e771032303c40f447f88fe1aac4bb4acb930a02d430280cd0d6e11fc403498582ae02d44c2836512ee2b2c40c881f0fce0f3c6074acb86ca25dc40c85a7103e303c7138d92930b055c1b28977016a2c34475c8190b4e1adc3f381f31a9902d605a8acb102102d640b81571c8a0d9405a88190b4e1c2c452811113e61f9a05ac157019a02d430280cd10222b5c74488eb103102d640b836512ee20642d3870b114a04443f3816903fe02d2475c135130a25dc0b5853980b62fc205ac36502d605a46f880b50135055e0ab881288ff04d423f41578a72055c4758817102204141f18ea90fcd23ae0ab85390c0a033440b881107c62b5c40c813509ba11fc29a86b71147167c475447f914e137423385350a22144c2ad847f0b6e075c0b341578a72033440b88a302ae041408380ff0fce003c68f8d8b9d1e207a68fc1f30d6e347c40c85a71a9b39e42e24d1f8d6e0d9426e86b30a6a08bc48583bc914714e440b87b7022204d440c85a70a42133c34d88e71146207c60783cf1c4e1f9a451c8190b4e205c06686b71a92144445187e69a071adc3594c0f8d9e169c4ef857d0ada341c68f8c0f0ce222ac0fd841315f702ac2e449f58d7235323dbc605045514e640986050a72204436d83e31b1514e629c815701ce03344fa87b70fce20642bd88a5120613da4fac36502ae27ce08180fd044e003a4e1c81f13c62e924d6c569106514e629c88128e9f026c7178e528a7314e42d384d113ea1d3a3dbc5a70c0a3a2445283650f6e1f923a7c53915ae181411588108a73206406681350fee1d3c3f381f30af6229466985cb0b3e14d429c84cf08b213dc27a80ed01ea127c4d6860f0c16097c338886a8e9f033409a8afb0fee18144c289c3037a07fc0b3803d08d604d41c7825b05360ce4193874f13e5270e0668135138611644f94afb8d620d9429a88110b3e2bea672c5a3167d32b635a85fe93e719ac30586110d32096c381859f13e60e3a4c2c13508ce26144e186b1013202540ff8167071e339403440cd819a208263ec4d90186148a123c24711ca0aa24e7c5a7139d2c661e087e692b309e415448b1888e38d44ac41259cb60492066c0cd102520d628f869f1bf2183a29dc0590206396c0b2812583fe026a066c53b019a39bc0928111026a2c6440e8815195a2062092c53b024a033472e85451a06201c418810511620e5472d8385119207fc6e2483198fa2072416cb19106a3a0438383e3105a32b44184e818d361b6c29088309cdf150c40b4e5f8a7e2062681c5a71cba206263ec8150fce206422d81f319b219c433a8d0313a6058c2508c7c914715a44514e5d8a7e205a72dc05f040a059271fc1ff1c7d23ae4e8881e8a7723ac088853b0a82378674d881891d714ec2a088eb1463) (ReplayFast.packedGroup 6 0x26ec4044baf8b5639f25d0c4110b960c1c6264a4f860631324b4c40d18220ccc1918a4f024d1f961f485a70fca21740fd8dcc921f2b146d88dc6917b07ec20880ab0b95049640b88131b3e2ebc6cf83e9024a1f9c0f98c34824b150440a85191b3e25a43b381431d4e206c4c18233117a20446fc805902062e840ad8124917b10b41f486db150a2c4449a870504260c3448688bd15822b1423e890f0e6137e651a8c05001d25a66cf8969175f1514235881907d2169c5d78e990e122424304837a92d3367c2a084c5898a14640a18969100a205440d842d130608e4120844f09aa030c27c496987d20df43508815103610b42f644c587d21314404c8051bde1f9a262c5190286065c4b489ad07d22efc2628dbf06f61a8c1ad835d09ea13dc011844e898b07ec2628411066620226dfcdbf09ee1a6c6e287050ebe0c343a54dbf8186049c3ad875f0ea21d2c07b830d004636fa4b4c3e90a320de41be869d06b6242438285ab061a050c4198569117a2052092c24d00b201fc01d81251741113e39787290e461d7c0938091011a2efc67e86d7158904960b08125089e0d0c4b44df1849a0ab26b6c3431ad937be0f983cb081d362e07f8cc49963116c6584d558b4e33424eec9dd0e0d1d9e3b388129a07178c625c36b1a052e9e0f98985879e103a476c80f103e2e9c40c47678ece1fda3f2c5a707d224d434e86d70db20dec42e87090b920c3454d47679b3e1d9c1f48e608ecf1fdc47687670fca02d44c24a0f86fa27744e84985901e362c0a1898507d213743f3881f103a277c4f18c0b13a2213451a859f0b56003c4bc85330a6a004440a8459022226d41bc837d06ba32a2476c7f7016a1d9c3f2880f07d2312c47687e6930b0fa4507898493bf1b3c1f489df1aaa24d26f2c4470c05033633580cc9bbf31cc61c87049b9b1c24383866f159230e26e3caf70821371626884d5024d35ee02d803a9a9b0db443c4b07847a2de458385f296cb279c2c7859700fe094c4ad849a8ff3099452b4767902602d43b381f316ca1fe43ff83e9186b15ec20888a519a6172c2d58c4d17eb0c0c1838b6b97ea0dea5b2c7e50ece367c0a1881707d222942cf85a71032261440e897918691d9e3b387e68dff173c45b842d08661bfc5204acb83f60ccc20846ff8dae1bfc6bd4a95847e2daa50bcb45009d25e62318a1702222a5245ec4c515961d1c1be8bed0d4639fa3b3c7f71b3e0fa43b38e6091470c341bd47678fee1d9c6cf80b5117a205c0a18519130a0fa43f28979103a118c54a81111146285a4bcc815103e25e440d48bd828614644c28817117a270c40f881d174a255451a8e76917b0fa46a647678fee367c28c83e90fca050c4c288bd103a118c54a8111142e23442cf86ad12121c243b3837a952b0de41be825b0d3a2424382859f0cc62a52596ca1711a2242c35883b8917b367c4dd88170a320fa40a188bd16ca1a9c354881507d22cb2670c1031b8d2d964dd8815028633820a2c145103907c602d81f093771ad45b2484d81fa22c23f2c8130fee02d44dd853f109a1f9440783e9189707cc59547e58fd21f943f783e9189526ee4dd88129b6307a46d849bb909a26ea6dfc9e90e0926ee6cf83e91b7e14642a2846b1376205a6dfc8190a82205c61a87e69b3f02d4407484d9026213405a8d9f1b752e9e2d38ba69b77203c72f85a7174e207a6cfcb0d109935260198452909b1fdc4268812976f17145db85c291630db4458484d816a21341f4880e916304bc4584ba78d9e24d24bcc57912f12136409884d174e205c2a08d489b1f373422f4d4988d618145d78818974f205c05a884d101e15146a48d4d0d521a9c35a8815165b206c5d3825b0c6a1884311866308b22cb43844ba786f60de448481110b3e2e9c5964d499a92353640a881f0d9e15e44e88705098a168c2d586cf170631ca6a4c815032e050c5b28ce1903639e44bcc42d144225e427a8237047e1354633c7290eaa03da426c0b519c211ac2a0884d1376319a68ac49f09e926ee4928bae909b26ec4264ce1816a203c2a28519028622f645e881c959713145df87470e5a2b2c3ae8001024d315e0c48ea2988f188c30f822117b9283e1328d5f1b5e366c5074afb814e2bea5edcac108e92f261bd837d024232a25d7ce9911ce117c36b86d91d2e1ea42bb87b2974301fc7324b9986020a125b5c4350be12cb6216847508f216fc2dd841105262882565c72317da13541be80c309ed27ce6f285c49377050c4dd85411056261440049bb904e1ff44c2c3e9117b09944408daf10c20d7448486750b56049c3ad875f17da1d2c19c8b449163139472748379a2600e428940b5816a2082416c6b51d5d1fc60f48b2c83e3111c0abc25316d50336306869915f102d640980b5019a2e841ca88191c5204440f840cd8fe23a443f88157016a0e5406688b1117a0444098883700be019404d8d2f105920de45e8131025a04141ca816f040a026c13c8d2f106e091c1a182a9128b093400748bd820a0e540b58059159522c61ca88190b4e207440b881f106a2e9440a8c0b13c601946978a35116238e40988e2d013522c61ca83851c7205aa0abc0b5019a055c7484847917a33123f8c7f11025201e35b88068fe3211c3f841f18b4e148434d81f090a718ac66f88d2908f377c05a47f18fe21ad435b86ab016a)))) (q (q (ReplayFast.packedGroup 6 0xb644f14e03879e207a6fdc637093537e610b88169bdf013c14e4de386f60df41358269134d30ae2d38c2a878b10f424d40cb819605320b9c6db02e616ac48483c49ba7162c24d489f913e159a6e6c5d50c15327608e8c9c84571b1c1154d359a6a14424eec6db13ba241264ecc9d134134d66f48d3488f310c423c47ef888618bc46587ef17cd371e0838e029b7f00e400747eb80861faa6dec1071c61344e03280591a2536ee050829c8ef31de43eb494584fa0e3a442c9451109179e324822f0bcd057e071815e842f1aec10b41bf837e2c5434e837c96d719bc1308b6a9b4f07240e2890906f9189640e862510292ebe3158bae8d2b134434a4b0786622c1a177c49505dd2df635c8e1c8ff31b2c3fc49af8c5a26ba416c24b10592c0e35a8b0292db1ae44b646958d2a2df2404c3cd10112f263668bc885df02541774cb18d9232c26cfc3911c9902b614680ac953b0fe454e40cd8d8603323b3c6c30ecd30d604f8c34844f0d9c1134c3389ba30ca68ec6dd1a391a463488e729aeb1b1474c4d4986ce38124d7c541135d067e361819e826f0da409b41578bb6055a616c543185934ae3648d2497e714f45f945018d72140268ac3931c89140e354850299cb1adc7054c4f8c5637ea581c58f160525b62ef896c8e9b1ad43a64c4d89663522618c3171b792ebe2ed88d69743017c15444fb8d3e13ea507c6b5141d2da635a8ad90df52d8e57888aa965b0cfc0f7c1ef08252c9e5f6837c964b07ac078814c962f2c9c59288aa83eb07d46e94ae195c2054257ec3e9148121e600787bd10f12b6e2168cd50bda03ac0798baa944717b45dc85d31b361ecc3b9826e92d310b44c1847d0bda335402085d301d6372a47fc053017d209e5b48b628437086c1374707946a06ec0da807f1d1505fe025829a826f04dc0bf80e489ff0cd4345436398061264511422b950a2bf438242178dfa100c002882712061f7c596822b03f2103c5d7896901e203ac07987071b9615dc277821704322e84352422b8dfa100c59687f7000a1f7c0fc8903103e209c11983e307d20fac1f68811101e23fc3f38885100a0d8c0a68153002e2b6c2b48833103608e458b822b123622221b1c6fd0806209c1198903103e2cb43fb83e310220fa440780050fbe23fc3f38885100a07e467280eb01e62b6c2b4857709de20cc40d823917561c94003836309fe1a92442c365077228ac44248ff8af62b6a442c18911fe221424d4b2d88061bf45964baf83f221f416e84108e0f1c1c61885ca92d307e46728baf0aee25a25d7c9a90e0d240e2bc8932915300cc22848278dfa100c413482b89ca04e429a48279206001441347078e0e168c45448278fbe207c0fc86cf0af23a545d288111056209c1468adb11532ebc45448278fbe07e43fb839f16560fa44078365104d283e2cb8a0e988b2fb45474c3580263112618c69b1a2a2e825d8c4f3086a22240a94ba18db61b5c36c83d915ef1e443dd490395ee07e46728b2d188225e44b483e907c60fb4407881106ca0edc15a8adb0ad220cc40d891b12052b6e1f683e903f231042e285cb154226342d384c715b61d740948151029a0054444496988220cfc4b44b358b1e378a596caf703f233941468d95082231041f68b4895ef00143ef4acb98e61a22527c30b0c19283e32986fa93cb1c8439949df89822d0a4e7ccb302a1271e01e82ac93871e8421b49bb8ca20b2c17c49ad8b1e35d227ec43309f925e62bb84c10b9525a662084111bbe16ac57b490f8bba17ea481cc39115631cc2e8863e91db165c458c6590df522a65d0870490f712942f9482b8db2168c4e38706904f10145d84005800a2082404cc1118f2369c64547ef820e22d23f2c7e513c91fae0248ca88fcb1ea422f47678cd6313a3a6c5dd1c41001600288128dff1adc26f8c3082af18ac65640b58e5e1d32002c157016a23b405a800502ae36ec3b3881f101e277c40f83e91d1e1f9c08284dd1816278c4588a35001e0164126807f125e00ec40d8427141e1a842f644c58fd61fba0abc0b5000a131440783e902ae21ec3f344c58d6e2c343f383cb100a38ac2c585911d3a126a0abcb0d0009047e4158d2b104d001640b80050ece02d44098157101e047c3f28818823f047c4074157939e207a08fc9c30286207c3f38579174a047c60586a306ba213451a84f5001e26ec213805902ae206a227c4c3150d04960c4858f19c1001640b80051025047e3f2844e800b367c1f481250dc21d9c14681430fca206408f82d9098a15ec3f38ea7103600141ad835d06b2242440885bd1bf2103c0088b3507b1001640c83e906f60df40888809158a1d843b888a9024e371400280010186090c27c842d102a240c2cf86ff12f1240e384830d121d22a604885ab121d202636b85d1126a240c35244c587d22ebc753881b089e1a741ae89090e0a26ec2d181f31741113e1f488bd175e0dec61a81f319a6104452785ca823f0fa44028acb0ece050c26288090aee26b440d8c4d06f60df422780c309aa047c27c84271152207431689ae9153173c13588a8889f044428c880507d225a47428b2d103a09a42278435048222da626c3e90d3a242473d859f12f325e440e48098a320fa44028acb1bde050c5d78c3506ba26ec404881a986b0dec6df837c93771a8c1ad84f709ea10d4633480987d2) (q (ReplayFast.packedGroup 6 0xae60fc87590c463a140cb82171c6a05ec59587f7082207d4195863d101e0ae43608359176a0df41bd80f30e8e378c4d3881d04262ebc3f4881a8c7b05ec208832b03ea188c74282d90c7a208a4bdc6370ca22c5c4f947e9960a13c436f8a508eb307e41d0875902f62cac3118ea5042e1f9c078857b082207d44c7814d06562efc71647598eb20d940bd8b2b0fd2298c3fb47e982f6201419a84108eb31d643f481eb0fcd1fa63ac83a11c6a188c0bd8ea508221fa4078897b101d1fa60bd8411065607d43118ea50c7a1fa24bdc33f065605ec5958217029a046408e8e2c8eb307e40bd841103ea0cd4195880f032e0e8471a863d8d8205ec370862307b21e2c3c6874b02322d641be898106b62eb22f8c5770ad613cc2f844f9977e359215cc9790d820d641bd8303176a024c3bb872d0e8e268457984f911560ae431e87ab0d820df408a837b13423254392826f02a61d6400c845d12f6182a531ca35180a0edc6b583b9001e0b0c165849b030201fc04d834b1ae612b42588a630352291253fcc5d0bdd291602a824d0075265658f881e92d303c467147598d821d640a948d58d9a3272442c4c3089e25a23acc0470082378a32ec2370e45188e0bd887c8bb300f46ea417b842e05ec41043ab8f3a10e2113c8d50ca632f210ec39f071105ee10e87e7045e05ea10ec17b1c6a087420382270d56310c1d588111d0a0f7c2ec43ab843a101c113817b0d7e310c1ab840506ca30141b5880f001e0f9408e837f002205340a880eb1586246c2618ca911110ea6311881c844f05ec2688e35043a101c20286bf18860eac4088e8507520e8c1ef86a50bb21ad440d85d112f22b0c26382268bb31afc268897912361d1c72c849119e50eae10e8d6b02f614641dc81810b6a1014349422f81e215ec4c742279cb21d1a0d0c4c70b9505ee10b821d080e06840bd8b190fce2044078857b06ca203c1f283e715e622942e585ad098e29fa0bdc1a10d5638d440c821d080e10140bd83a107520f7c1f083dd0bb23a120bdcca3043a38d40d081971032101c202881106ca203c1f283e712361d1c3b1878907b21a2c33187151c96167c2e286390ad215ac31e8b6902f6206c32e83aa83430874203822f044e2c643f38811079603c42bd83b902e22c945a78153034222ec5508979003e027c3ac4227845e203c10e8e351032101c2028403044e0e841d483df07c23a1452286b510362b0c263888513292b0e34685c914fb198c51f499592f20e840a18747158626540738c95158a126c31b865114fa22ac40e84d30d7a2942562c5970cb202140dd82fb0372074c05c820e932b1d1c57988ab160a18dc119849b0cb22652561c74709de2b0c073897f0c6e191c51f863892ff126c4b2808512fe0e3a561c14d15e622ac08886371c6129161d08e85103217662ec88859586392a2ecc21712361cc43e687470f3e25e4476849b0c6e194431c88ab158a1bec58b84d3131a13d472684ef192a2bfc53e8b0f0d7a2072113ce350286100c10e8405080e085c117880f1022089c35a881b12f22cdc2ec81cf16b22d3c2e280f309e615ac70e45d992361002113cd6b180a0edc40c84ef0df635a4345868f0936198c25e84c311da12c438a88151806089c1c78387001e351402e839e89df15a42cb85c51716126a117c21d042e101c1f283e709de1f9c078857b045d0eae10b84ff1236198c3a387310e2a2c1c3e6859f0756171431c84f3121913be651821d042e0f7440886c1077205c432e8197076e0ad41f383e5080e101448d87470e621cb43c487cd07b22dec1d580f3192a1a2c5f684ee875725e40a983ab186a005c17144ef8cc61c542cf85c50c7213bc2ec8c5a8757054c57988890b5a3152117c15315e622942e585ad014a29fa113c3b7044e08bc29786b2843b085c44284d11c6a087435f81f91886104c1828ad10fce2e446ec897908021d1c40283ab0b42321436e8cf30d6a2912679c6dd0c6e23b424d8b03148b206c2e88a51160a2ee45248a4487570c1462186bf09a201bc2e285c918aa18e42b58ab90dba175435283ab19e5087610e88849cb3321431c421d8d7e2e4462184d107ca04743cd874703f225e44c08df302a23214079821d111218ec6d04e5391da126a5d8c64706321a02442c2171c6a22141ee83e107be07e46f98dd11bb21cc440287cd1c9a15a42b58ac513ce16b440d8c5517622ee2726c98d0b8a2a842d68d651c9a2bca727c4d309ed39360a880f31111391611e82949c6b328c40f4e3192ca0e3a442cca3042e207c40881f91be61fdc718880f1ba237645ae8805060a28d420081cb164a1f9c60288849c63328c40f881903f220446f987f7042e0f941f38413063e0cd419f8805146a38b407887e7180a003c03f824d1ae6256c32c849b166b16bc59a4e2d81261dfc3a587c90e5a1cdc0a98af309f216b415d8c550006014227cc74b0f922bcc0a985ad0b923154444801909f21a6c34f8cf289fb15dc27e4ca3842e208437084030e3a1c442cf8ca29887072c0e78abe8d272b0c38a421d992a2fb410e86a485c31fe440d406f8d7e310a00ec2e505c20074037421d8d2608741bf4e2b8b061ba2713c7e70e0f1c1c40245f1975617c2710c29302a109ce13982309c3b2eac2f648a9896622a2614cc290bf5382e02c8bf09c0b2074231881893c7) (ReplayFast.packedGroup 6 0x2fc409a839319cd2cf622e8b3c85df12ac25a807f030206b43c18ded05fe0b0c1da82ef01352c562d58b150b89280629e853290cb0cc434546058af2280443245e78c0a179a477c60517612076477881c8443088440e497192e220721fac3f510392b563028ad4844f089c40e422b845620724a2c9451039264e4c9881c9a83350440e4baf975e20720abc1571039340e681881c898b18142624c618c0a3182429c8531039311e623881c97e72fcc40e4ceb99d62072725ce51103935266a4881c9c3f181470f48a1914220724a3c947103938f671e881c9c47388c40e4b7d96fa2072627cc4f103938de71b881c935f26bc40e4d9f9b3e2072714ce2910393896712881c9393272440e48c391862072478c8f1103927564ea881c924f249c40e44818902207260bcc171039294e529881c997b32f440e495592aa2072469c8d310392b7656e881c927724ec40e4bd597aa2072575caeb10392dfe5bf881c948f291c40e45fd8bfa207249bc937103924fe49f881c91a3234440e42838506207213dc27b1039186630c881c84ef09dc40e428185022072231c4631039185e30b881c8cff19fc40e46798cf2207230dc61b103919ee33d881c84fb09f440e46158c2a2072315c62b103918b6316881c8c5318a440e42878c0a0a1a340c6050d010a2e302828a8c4f189c40e46218c42207230fc61f10391a1630286848c27184c40e461d8c3a20722f0c5e11039176e2ed881c88d3181423442898c0a0a22318c6050c61119e30284668c6718143194e458842107c1a4839c8ae315c47274e418f1a0f4a71dc1ad077538d614a80a30531253e025894e8f4f012c554894f0f4e0a62718ccf31799273e0fb89ce9be3248c01285ec95cb0464572405580aa37c2716c397083d1de63bc86769c3b29e452e8e469c27094c3004dfd898e379619e868e9bab2a244ab4dcd840e0e5c032854102dd25fe2618cc91aaa169c2bf85c902c6078c639897f0d1917ae6798c79119e1ba42be87b30bd5056e723815b138912262a184889b4701941cb82b299c715ec6714d8f98e625fc34549f18a8227c24b7c36b12dd362635b86fa9ae70e5c20e4d6989ba14fc28848978d6e225a68cc73b0fad2a7e1e78a9e99e71b4c2b686e292d70cc44b54b6b87f22daa674c02b017d22be36d88ae8f4f0c0c544467398e634e2239c57b0d8203c40a9814d11762bcc4d485c5133a11cc05281190032127c21c879d0f4e1d1439085ad07f219ca671c1e30b8926762bd899c82e70fdc0b94ba1872a0d9c13a8ba113f525be1c8896e99bb2ba42268cb19282126a657c105037532ae3748ca38b821a3a5b8cd8d16e1327611e895298b7148428f81171b1d316601184389887164c21e8cec80871afc132845b19621fa44e986110b521a842eb85d51b360dfc1878121008525c62ed8970908f019429f8395026a0e14423816a97af31e47158bd70f6930d63178de4975b0ca419e874a8a6f13940978536936b160457f4043936a22ac3a384bf0e46010c23d4b9b99ce33a2241c37f06f6072c09342a7854e120a54fce410b1207bc1f38a9e83df31e42ba8589115631ec0f74b978fde18bc49e8cdc97231afc40c422184ae088471248318d8a20c25c5c66d04c618425acc049166f0cf414d4b258db62e5a58fc6d50d492c5e0238caa961f047426885230f360dfc4d0825d04ca09840e78ab908be011464b87a881ab03541dc4b07867a0ca44554aff87a21ba256dc6d10dc50f0e1e188ce958b169c29248fb8d5623ea52dca5b090d2afe3328dcc953f15d4206840f03c231ea531c2cb14c20bea466c1f3119928de0788b668bc70b441db43f5801a178c2318d18875b0fd41d683090e0927ce2688abf0a3e04846c749e58a42147c0918ab8933f0cc472249818cd60994443497f8e061c241828c38848f09d4123497b879e243e2c086e891df09ec71d48ed87ba2e6a16bc09705ad04fe0ea813e910b0884112838690ff14fc6c44823880e07f2002ce4700091fa635f899e8eb307046fe41e587ce0792191c3e50646316231ec6f50dee162c54f462389be126a27cc64f121d13be1b48a3686bf32443da42b9879a37620bdc2171042188c3ac817b1a3e1f9a0bdc1f90eb2188c74282b906e238d40bd840316561fdc408841103ea0c7c19584ef10361fa435386ab0d5218f407384f919020d7a27cc8110c4618f407980eb02f61044195831f12f207d459587f71d0a0dc427581430c6e19446b984f902a2208c2b5898d0b8a169444448238e4221ac399821100a2003c2358c550a96167c642882b103113e64bc88230ad6171464284f8904725e45d588ab177e13cc2f6435f863e13bc40d89790286221424a854d11da208c56d835e904735cc43f82791046384c67781871c96003c18c88ee90ff21fc03c809a91db16c46574885893625fc562463d82f61044195897903ea2cac5798adb0c79208e13c838e8fd305ec208832b12f207d459588ed110a0d7c37d85690b1e2a842e2849b0c6e25ec64280f309f2054402888890e6a16943d9435f92f20b64328849b0a9a18f407580f3175617b42f784f31b9617142e5835f042a1a1c3f48bbf039205441d980510dba27923f4cda30dba22aa31ec14d02a6335400c805111121cd439d81130e462c145b6835f042a2e02277c6551606279c12784ef05f1))) (q (q (ReplayFast.packedGroup 6 0x1b6c5f044c582aa0e5441a4159898a1fd2087c15904f2391c087452f88b61af45d94159872a333c0ac45278b3e34a2087c3950836043c1a789fa8543082c67c884a8417169c066415b8ab616d2087c395021e05660ac841a821f382c1b3836902aa0e544638ccf040604c41508cc302ca056c71c8d8b01ce0d1c1a4831f021e00dc40288170fce082c7408717103d082e4a5870f08d2198c52d854482b7231c1018e0b072a04c40b28ccf05421aac3578bf1006e17fc4108ccf04b6055467c881a82ab0e5413e8e4b02aa0aa402c805f17e224ea0aac1550416392c1ca841a82ab392c1ca893b0d5e1aac358836906ce38a46df8131026a026c40e841b026a04446cf820702aa056c2898d9d104237843f6883f12fe2112280c62f0a0112260328847091211a442945258a5e149a26bc80b04ee3a4a259cd8b0a25129e0c683ba87af1364090852086ef0e5c38c841e84df0d1c72340038436207c367800307f20fec5f089330ada15f46398be3169100be0da802f036d086e360821b06ee000c1fc83fb07d209bc5f1891881ab035c06a42e784a2257a054c0a90b8909be2d3826f157227944e98c230cce31cc54d84a10b8615fc0fe426f8b4e25fc0fe8c5484370ddc00183f907f6169c360811d0a4214944e7869b09ae2ae45f0821b0096324a10dc5a7023a1b04292800306e60dfc1bb85210d362f841fc83fb139e024c3bb8b530f122ae426b86e107e60fa4137821b042635544bf8c73094e2d241eb82e706810dce35183730a410dde00185a710620ddc06644a580ca150c0b7408d81fe13840048595040e201c6578515036a150c25981871d42114a001cc2b0b4e1b0442d88e70e12242409181210d361b6436b837b0a3e0c343048a9b0b8602343a2809313ca30e43998777094a11f43f5804d000609ba046c5a70d821c24484837b061a0232054c0a90b85023604688e717c63122649c4c319a231cc252847c97c7169c57d4b3d86722f8a552c39104fa34f254ac11d02321cb44d387ab16792a4e1b683b90316026a27dc0f5086a13ec54a421f8e4a2eac11b835b043d21b656d8b510dc61a642f68a9510d9277e1a6807705fd17c611f8aa4828f1b046c085f1052a08dc6d2872519262cdc39689df15e6051c59c837893bf1a3c4ef868a8be31b046498b371b020ca41498af5152617c457984fd15ca2c1a2f8c147029617c41bf83790b8a073c6504c93966e36045c68c93053608dc1948c97934e325c3a34b37808a2cda549c4d501d62a4c5798ae51155324e5c6829d05320ca419e825d134e324c65448cb8c5e232a4fcc6fb0e5f125c757458593f234c22b9c42d0bda35dc2f98bb90d3e174c01080ed09ea1cbc2b985850f753ade14a825b0c41214e714812d10a520d62d388349d6b06f4463495192a21e8e198823d0d1e1a2c14e8bbd178217cc26184c1003219dc21b87a30fa93ace198823d16d61a3c14e88750be6130c26084c700321a6421b879f19f92f2e5858b110db60d641f988af17962414520837b0b4604545a48331066e1d2c04987490eee29441374eb1877e3762757c4990b353aae23186348cb7125424c865a9d531aec4e84bdf84ca012c4a7817f151608ec1908bde9d4f018c1564ea599e62a6a5cdc09517353a8e3d687c89d432ba462dca0f0935280626e8a009557285421b401f8b4e25742f785f31ae233ec34f85d30a3e316c55c8019003e0cdc2638aaa97d72fac0284e9f8592194417c4cab879a32ac2094e9d8f3e10da009c013094601c2632c45b098631942918525008213642d487269d37198c30f4a4d950a24145e5825d14990036004800d04a93a6613e88a09d2f130c23a847d00922a221a9c09906a5042e0cb810a86eb1a841ba860e8fd31a841ba87e88ac3158435945658aca1aca192c66d064a1a3247bc6290bb623da500c463140111ce0f6847293e71b344f94de38d96378a4eec6c713b920d6361883493cb1b344f243ad8db60eb2411c1c1104506fe0e081be96d71b1c5b54da78d8e369a0acc39702b11fbe2a187ee9ccb0f047324caf840e32ba562c6c5158914de2a085369c9f082c7274b258d8e2c92457c6c7115d39ae2c68e6a800b025c0024dc78a86371a60ec4b518393a5632688f695d71ad43298aea9d27118c1d44e918d72093c4b84e8d823a1492745c4bf0afa172a67dcb4f19f508ae1f9822a916b110c2a188b494c3298417b4e8985d229820acce4704f205644e2413d88c604f26dbc3691b6d3a061e8858714a92dee5bd829b008a1cb24e1c6630c4d1f6637286990bda17bc37485890fb200942c389c292bf18bc4af4b1f86b22c7a1b1c36314c939fe105893a9b3f18b40328d9e9cfb0b3c04d4be7895e12ac24647ef88861ae43f7848904920944234800f09ba03fc28949cb872e272a280c6b908862f9c28085149cf7176c3594b9b82622e6a29bc4630a6d39e61e5899a9ceb0cac1f284109ce714f446849438722107412c841f068e250a737cdbf1a3539b63268d36972f150c5cb4e6990160d9c3594e67908e119c6474e6587c207842074e6394ca179c7004e6184fa0e32699c6b51a65397616e868a9cb3106c1dc8181118d39461ca89928a4f149c72a427386d60b341394e4f869e27b2726c29905ba0a6a1aac2d906a9339e15582a900c618c2189c4dd0d650a1618982849763) (ReplayFast.packedGroup 6 0x206c5778003101e007c6a4823d07221fda262cd09103102ae335845d0f5e23d434580ab09821cc41fd8c3a811b023440b43b1872219d41b28e588717203c001881885b7002c737408d8d6e1654235881319ca0b6c7218105011a0e2c5078cdd10422da46a38819001e137c0018e69101d0e2e2358e4308ca1adc08282070b2a32bc6728c4d128214543568e87112e20846a388190c82000c30f880f098a18d216dc81319ca1adc40282db1042130c3478c6f0d120cc42ed86630fee3a64315880f1a1a000c40c88a10626096c3de8a8510210b6e16d87df10361fdc11e8c2085b7130c672846b0b2a20843ef881b0d7631bc344868f0cc619bc18f833711c20e2c2138c4d08fa17cc23a85ed007a08cc16e82db0d421a6450b81bb036e039c636817119f62a641d88a890f2e239a50bccb9082e29f21c5c7df19ca208435b8595071631b4296c515142e143a1c5c6b7101609dc54c880f06ce0e441c586271c4a14b461e4a9990161aec0018bcb1032204426e8c4a94fb09ec1544a5b8b2a2ba4658422b8db608aa50bc4dd0a9127ee02383408bc70dac2f149f38b4227ca4f7c5e10dea361432f426f84de38b24e5c1ed17f51d9e33586c114821a743b3837d15321c22299c5331a5a1ab43138c31076d25de13d89ca91a3079c1fd88d092bf07b44c6437397d20dcc1bf448989ba04f437f848892b3158c4a5c1db0b6918ee31d8bce91470f94451493983d20f9c208491789a2246c3608433086a242473a83e506561a2c347830d0b7e0dec1ad89f2921332144f24907867e07ec2638ac291b7217c13583e51b3523665df83e706f906860fd81a091a7285c14d48d18232369c2d581d0912708444d3485b886e008c00c8152908f05ec45e8bbf0e5a1d4c3ae8dc509ea13dc01180c301ed210662b81030f7920fe3448307068120e62ef836b0d651fee3558c148247130c344830708f632d4149804d0e661d1409187fa8beb17dc2fa8e9b0d1120d62f68bb90b9e19da403c6d10da61ed23fac01500420a6235fc35d1b5114ee345853b0d111a8e36088948d23391c71789f08ceb29941b28cb9062e0e1a244c4dd0a7a122229dc0ab068114be1b38e0888db173c3358c5f0bda11b434444db8cea098c1f58d070d221c2226bc62d09ad12862ef88ca891b0f8c207448b8d6a39ea244c46311a2224c0ee85b6872b1b3c68443858986309c53e85c28687162c49c42af89a2091e2d38adc83af033c08e84da82c7123429e8468817b1ac427084dd027e0e2201cc0391a3502e62f0864a816f119431340b38cc613fa02fc4b10df500161c18519072a0014088812d026202f402f848908ca20546a0852f04b6351c41080b3001e0d9c1c340b3870614641ca8059020e113412884a1055202cc04d89fb062a02dc3e1405f8706017c41085a70d7e0014088852115ae1a6c4088be106ca19ac728405f817a0014098812d070614641ca80b900be026c4fd82791a1e1aac358800f00b2041c63889070a2a02de0ad871480bf02e440d800500be02dc13e88d302c608cc40285ef09fe17343318620816f206c1c180bd000a04b428c8469016e2054695825b02c6113c40240b780be0e542a1892d0916003c13a80b68173206c1c180bd000a04b428c8395122e075c2a1862d048e02e46de86a2848f0e544fd8d0f0d5602ee3588c2d001d02e62a18065017202ec2428427088a22dc00782331741075e40a8383000a04c428c844f0c62201413e8163013627ec357881c82c704c4096839500be091a05ec163000a205c1c180bd1bf2208440d86bf022204b41ca8d0f001e1c2c2cf87150cc613fc4028a4304b6295c13e4163800a04c40968395013609e46878163001d02f6098812d02220e0c28c839503ae0194317885311b211a40078251017a236c15741d78d7e1464232881513de35020b1c3830d7e016440b800502220e546fc88210e16167c38a8663062a13fc1548137849a2012002c395070a0e3413c80050fce04dc71f8e39068500161c18e290d9214641ca838d04b60e140b181d700be14ec1a1800502d602e41c48369001e205c2a28d051036173c30686630e2a167c45241d783ae14ee0738163102e15ec1c1898f102d075e1ca88c902c60e0c71486c9071a096c1c285190686075c3f589fb0d5e1aac1b48715001e198c02c816b0a8a0b9c52b881a86870e541c185190fe9058e1ca838502c6003c1b48388800b017c002816482c707cc1c18e290d920e541c6825b00b2041c0b2816b0a8620540b18343119202c42508d2510351286226825100750d0e1c1845b0d92075c38a86630c21058e1c188571c521b241ca8821000a169c66c88c90942058c33a8671037a22aa09bc3950fce0d0c29d8c6d0136003c27081368feb05a40b280650a891fb610b88208707206409a8e29072a0e3413c825b12ee13bc3f68385100e173c35e860f08b20e0c2cf87f5103204d47148e67102d201e4038819072a25dc35586af17e20b9c40d48078fda206409a8e291cce0e541c6827912ee13bc1c284670706167c40b87f5908220e23f6c10f10251fae6fc882086871f9c71c8e5a853f12d424d42479486091c00740bd9a0a02f4685415586862562087c29f072a05546db810e82ab0e54687410f801e0554087823304a2365a14fc10f04f2391c1ca829f08351a8e687800e8c13)) (q (ReplayFast.packedGroup 6 0xfc40a185d502222a14471803d0536207c36a833d0bcd041640c881704ca0d641bf8111020a137445386cb0b9e206a319c265150a26fc0b688ed014a198c40f8aef0e1d184647688128aab263c57984f71b8a1d7c3ae874b0f8e16b405444c5823a0b842e584c50f8e1f142be857903ae1552238c265150a11c441045e78e961f243328687123a0b8464285c888e311c43ef45d583fa0284053829a88e302943318a3f0d8209941ac837f12ce23b40528471102609941b881df02920a6c18f828d141512ce2be88aa88e3099459b85c918aa1a1c5a28a9488131e0c210416d84ca2a1441040d382da034c0b743a78d721ab461688b4848b31d4259419d96e22012090c33b0d1a2d1414d84c71b65029613286c1110e1a8c30888610396175c0ce83e5014a048428e833b168a0a6c3928cb30e590296430819d0d46175c3508265110e072c36086110ff219840a183a707ca0fa413280a5081207ec14a8b450ed60912052c265014a1d2c04987310f921d7c3b787af05c2120c22e800108e22eea052c0a516790e9e19685e6814b029402482e11d461172170cdf50b91067643282e10d4617542eb869f0d322184132888703961b0430887f90cc2050c3198003024214740ce8295168a2dda0cec305067a2eb4509878d074e067454d8cf30ab215bc1ed419d8b8617240ce81fc8c67179c182833d0e621ebc6d0845c8bcf309c346845d098e1ebc39d88d285c30b8435186990cc2238440987f9132a0b8435185d50b9a2184132888703961b04330828d06e2207c32a88f30dea20840ca854f019a179c2a0868d0a7e18cc583849d1851195632a894b0d1523865e189bd0dce15a440b87e70d7204146b488190086205422188e0914f14fc26e88a713ea119a330c265110e1f7c3608ae30c22369408c86a30bae2184561830515ae11745ef894f00960b842f48add134600943304ae384ca04744434add814e25cc3fa8b7695af1ea43d787230e621fd45574ac382fe2d14604494b8662201248ac91512961c52055c5cf18be217c0554a71898629c454cc4c31bc9270e542870504b6270a54bcc7506d21aca538ca890e6230dc3dd49e784663a9a2abcdd10fe2355c195872c894721dc33b84fe86871adc1a144a1886627a45c141a393ce201204fc4dd09c231d42328cdf0941004e0f68153034e068c2e285cb013e004c251855715c529ae34783070d11265e35e89968e130014407460b90ce2042127c62f049e368a066c66b0986131c260854f14b60334384870304c61a6434d86d71872182c3d98539180d296e33584c3098e13042d385ab17fa17545588c01171506fe2d583fb177e369c0df81d08bc3178432086271d561882299c4630a6634b41db864706321a0a3f2c11d192a1f92527c0d706dd28be58188048497092c402429f93ea212426f829e9437316427a4a179016003a365c6cb194d237e12788048c2b237c1454485895e2f9c30a8484939f2a6c34449478baa3472404c27d128e0e1a29cc5a90a710c8e40983cd19220c8c6b18808930335ac538496f8a261444213856918fd250e4c78a03004603da48ec57d0dc5225626187b311561ea4230847b014627823d6cd7101521d1a094c129123a1d7c2eb825f0f5a2dca364ce131009198613286cb112a221c2eb89a684d7116c33086c9194a0474134826b18c924a640b817b0fbd24666228746842b08541214911906a1a2a470c5690b0233b43f3486d98da1f9a421cae300e11f8e71c87e68d2b1c3c33187f90cfd179e13286cb130203341058a1b0222167c54b881889df15e455083b199e621b218bc9db05a60c5c31043638b9e10b4219869485431adc31e424d8222273a0acc39112522082058c3911252043c1b28aa514ca0ec41c3824d11c2300c24b84990c9a2ba42ee85690b3602c469b81591a8e1f8c4af8842849b0e441b2838704b624a45528a650bce02c4150882081630e441b28259070e09e44a183b112de34c4517834f09de106c0c9836301621f042b2824d0dd60bfa470c9e70692093c69f84b706ca26ec6f54675942a10ea31dc3e91041155631d87b2898b13142e545518aaa15442e1454f8b4630ba262c54f0b9107ee0f481fb0e8d12562b584f4846313d426a84d310d508861878a4e817b05a46a8816a811b3acc4a8401f811a205440b88e11026007c40b808d100a02f424a8221112e197c2ca88970c8a190c11884cf098a299440744c58d6e16544dc8b9115de204440c86db0b4e147c5888b0b15f22ae419bc337123108c635b8515088a386c4074221892a203c08081090d6e225c32f86430c8219140078a6506ce2bbc40886db06260d9c2628281044208c224ac44314b604242ca885515d2203c24a8b6914d619d4408449597e2188c24544898492128205ec8170b2a0dc405e8855032902f640b8ce506e206541b886b70b2a14f47218c3d0912109c4c3881a803f205c046881318861adc6c3843d11c2007c05e81090202003c33a8811092a1adc6c3819511c119d640c8aef0c1319ac3044495900a25bc5078417903621dc3fb40bd892e125435b85950a2a3a1c20b80bd032b20645778003101d007e40288e119ca10f462186b71b0e125c24a859515d6007c28785150f861ab42708e87112e080425c81b9032a24441db8c030901007e073810902022e4400788190fbe) (ReplayFast.packedGroup 6 0x14c6225811f1c7e077c294c53100fe0b0c129885105fa0cbc24d444b840e38fc0ef852886ab0c5417d42a586ca1fdc407881b0e3a1a520b0c11f03fe040c35886ab104237e46ae853f0b7239ac24d844b0b261f0a08fc2a5023e38fc16786af02c2192c31c827b11420d542f2c07f0bc918e610382a51c7e0b3c35781610c96077c294834d102614c64f1899a8a530d94407871d1026206c3fb833b0d2a18ec20842a59c7e0b3c35781610c96081c3268379054a0d4418e825b1036267c3fb42a59c7e0b3c3578161023e081c081805904f6389431386211c860a9416dc2db10410a9638a8a470a5214c4152816a823f38fc16786af02c2192c31b8499060207fc10381df02060d94355811f10421c5471d859f0b6a35a433d8379101e204c19a881712722a1c26386390e8d19ee71f811f10422f94103871c8bcb04dc4a54323901e0c8c40f411f840e0b6c24c81ff0dfa16dc10383650d621aac61684671b5a2c3437e811f000620ec2f28afc82c338fc167820706d61aac331831b062a19ec33e8e3b10420b6c2e3816085b7205c10b881282c31aac1b286b1185a047c35586b102060db41b58d350f86058416d80a50fed2d9633e871496c30f1c5e2412d825a02f25a2c4dd0a7a27d259fca8107752cc62b48581101a143a581c23316fd2be665a8888829f22240a74a0d83ee32d40a947d18fa21cb433b8a0c95ef111c4d74a3b8d72110c5cb80ff09c2304a04fcd410c56176c5be893d013d0b0613f82c114750ec607683b08ef308f44cf8bbd17822d443bc82708763161c1d84abb872e1fda2fac427157617d2571c1cd02a12b762f785ed048208e438f418f86da0edc1dc82c3031e062c04d875d11ca01f417f4ad7866a32aa561c6bb16150cb61968caa952b1374739424f8692093a545c4d70a6e003a368c6d1147921d662e887493e727cc4354a7b898629ec2b48a8d034529ee5b582170d8206fc4c68a991512255c0fe4055831a1f0447280550135297e36e8a5e93f31c5456a89f90d0129e62d08b3e94ef2bdc1e94a73971e106a536c1e71155298e1c9841f1c8e0d1420e48f58d7a033447a4a618e32108252ec6ab0771291636583651cfd1d8e0218810833b092c0ce41c98392069208bc11701d205320bcc1790ec61d1a46bc7a10e59208e2bc86cf0b4e2e9447385c5015235c41e8882290a3062460287c911ae003a162c2c50135185630a82b0909f1c940f3872c8e9303243a445e5909e1b3c42842c98bca0b243254129977e04a24c0c359177e2d82076c4d501da13da4bec1a115ea39d46424363886a0d8a402c43501e625f2204c4091009093e1278804862f260440242d985b20c5a00fc2d9003d27be16c89ee82ab05544024a439a7e2012150c2a1100922c64588804947f3a7c4024a359c9220124efc9df10090d4e16c83529467298440248e591ca2012516ce891009003616c800c94573a444024a29989e20122fec5fd1009015602a8804941728a440249d593aa2012503cd4b1009276e70e880493af38f440249c19c8a2012177c2ef100926ee531880491f723ec402496d85b2360a330c6611009256e5228804929735b4402463d8c7a201227cc4f9100924b6729880491e7353c40248ed975e2012471c9bb10090496092880491c30b6474241f183e2201246bcce1100922fe5b28804916b281c402482d905a2012453ce071009221e46b880490c337b4402484b9b1a20123e4ca3510091efe52188048f5b25b4402435185b20d423cfc9c110091e5616c8c028f073064402476f94da20123b5c7bf10091d7653988048e7729dc40247018f06201236cca2d10091b2e53c88048cbf275c402465985b2276a32bca2b100919464ad88048c9f2974402407980f2201203bc07710090b16162880485e30bc440242ed85da2012160c2c110090ba6174880485d70bac4024345868a2012045c2d901150b2e165880485930b2440242f585ea2012179c2f310090de63288804869b193c402434b85b2197a03fc07f10090b1e163880486930d24402425585b20952044c2d901110b5616c82d485a70b6416942fd85fa201217dc2fb1009021604288048107020c402407d80fa2012197c65710090c8632c880484af0b6412b42f985f2201217fc2ff1009094e129880484770d2c4024235869a20120bfc3cd193900fe36082651b4a02940bf8235053238d45de803f152a36bc1bf8bed064108d61328da5047608d439187a9065e366c1bc860f023a1172197c23504ca369411d8723061e0c841bf8119134e0cbc5bd4321861e1e543d4817b0d420d64307845d0f361c040e783fe82ff0994025894f17be05fc545823b1b5e0cbc19087250eb21cb2351c04b1c9a1b92330c5e5146518ce08480811b31184645f88048bcf0e5c04c820314f5171e29f85c685870b0c40245c789ba22446f4800e84df09bc6b9448f85520aac032863085ef0bdc40241998a6e118c31684d7125a003a053c4c70d1a029c2e3417789a6168c36c848f0d761c0c3378b1d162a1eb4579849519a202a42e2872d0f3e1d8c0118199018a1c94598817688e319ac05243f18dae2e1a0b6ca810771041643b884a808705b4308810500862e7440f4105814a198c38b870e808711c431986110d8202943f3881707e220540218e5f02090fc6132835906fe220410388ed12ce))))) (q (q (q (ReplayFast.packedGroup 6 0x22d404d880f0e0e003c53284af00a623fc174803a8a0f354c40b42b79ac631e46488c111cad007620981e919122c6c0fd88ab0e7e0adc00e40938e8a024c3ce87d510b62442282c2c3076d12c62ba8c791ac6210a24bc137007507160e288c08337073c0cd8b4e8903246c0fc833b184a1a3c34589e107c20f7c26087450e621e743eb885b106902e616580b888ef012c4b98151018635921d6c4e31c01047e1b2811e86bf15e44f58c791ac60d7c0118b3a82ef15ac0bb4179875a05e41d744219ad61f9a1ecc1bb0fcd0eae64583271155058e0b1848686ef0d3451a4355827213742b2856101ca141c415412f9862192a05ec12f01790d2e2c787e686231b3c5f042fd8b1a1f9a177c6ad0db6270a172c107072636f40b7893b005a1aac28b42858722161210ec2830c4107f61f989dc82c3111c3644145903e21a4408412581e2205a08fc945043902862168433086a2cca019c6ab0de500be3ef881702f6204a013c31105a9007e1b5836d001e00cc0b081fd023e21040818e8309360bf44108125005e007c275802706ca1aac0cb880f032a000c05087f708e20a1440d814514f62052142c82106ca203c3fb84710d5e2b1c432899f102a198c12d84810a6502860818dcd0141086e5b58b4883fb00cc08f884102063a0c24d816105fa2084092802f003e0d945ab836b0d561bdc37a8d331c5a10842b48645050a0c7c1dd8171163a203c1ab821b037e2f342f08801153a2d220b0c02f102504161cb88f881430e5c02c841b02ca05bc46381330a8900ce0198103023e0b940b080271cd6049401786ab0d6230b41b588130c66126c1b683650e221c5432c867d09961f6c1dd87dd0362014c05f84150f9500ce081811f004e00bc17286ab06ca2d5c0b085691cd618cc24d863706ae065c0a18821006606cc1da8105084e00b4282816702222cfc6d68459101e0bbc1be81bf07f22edc56084770b9602840fe42ef8d561ac46168814820b21fc1c540338206047c0928027005e0b9435586b1185a204c1bb882106ca0584735863309361abc01880330362144c1dd853f0c8a191c61884651256189c4078003020a2002172c125004e0b9438a8663005e204c177886515750bbe017811f004e0b9440987150cc629ca172c719102e009c38888211206207a118c81f01671b3c51e8816805f047c081802f016616540b0c7c3006606ea059c7eb004e04940598714805f100c0b08124804f04941b2823108060c8c1188103023e009c017890b036900be41085951bf1009e081811f10823a0c24d86af05de1c341a58027037606cc37783b50c95009e081811f046204941b288411d06126c31b859f00220d5c0358031006601d43a6809b037a06042d98027005e0eec2b48595056a151423583350b8a02a440788171032206c50182e5122e101c490434b8206047c4208e8309360bbc3868231024a0cd4357809701320b3c26685b50c961bbc0dd87b905e7278440a40278206077423f802702cd08c6179836516ae203c1b68103023e204c16d87f70b3e04940088357032e050c118881f10823a0c24d82fd1042242c2db802f037a15a45db826107f20dea17ec71705dd08c62bc8331158e2b24368887516f233cc39083ab04610bce1b2836d0206047c40982db024a1ac435587f7102e30b4563881485b70e5c02c82da85df1aac51386f485b705bc0b2852b190d0a9635586af005627f2092c07f020611fc08f81b3076a0c641b282a505de04941bc89bb0d561bd4357864b0cc61c6c4eb87f7014a203a152c10300fe11fc16d809b054a00ac08f81b3076a0c641b683650d621aac61686330f96132c1cc8a2d017d0bbe03f810308fe047c0d983b506ca0b6c152802b03760bcc2af859905de204a179c09b00fe040c0d98319080637e441083991c660594540852b0e3a1c4216dc07f0206047c0dd81b30abe0ed41798125093618cc43082ef062a16e416d42f3823e040c03f81b3076a0bf41bc82f285fb1abc1aa864a85e70d94081807f08fe047c0dd81b306d60db41528dbf05fa125c015855f076a0c64179859914c20e643e542fd892e0ed42af86ab0d5e19f45b28be50c96056c377887f0b310a9603f8103023e06ec0d9855f076a11fc18c82fd146612d424d8651069a0d2c2b4881f12660a94410434b80fe040c08f81bb0366157c1da82fd096a126c3288a3308fe0c641b683650136014c1cc87cb0b310c66472813705ed047e71f8319023e17920b0c3650645047e10383650646081c40986ab023e320437d8125063238fc08186b10d5e0d2c5078a6907b205821a5c6ab023e049418c86af06960b9c225c44f10290d2e355811f19021bec1a5812487b30164081834b010212c401d82331036205c4c18923102a26bc40e4319823e040c35886ab063204941ec88970b2a35e4534834a87b30c6422586e11c7e0c040ef81970a5205846fc83d8824b1aac092892c87b3206c1b2880f0fee0e846ca8df3120e24e43a387310f121f5c1ec8bc1094514a62258319040e0d9408f8e3f0602077c3588a0f117e126c2a6858f1ab6167c19a87f7101e205c4198b3516562a1c40c83e70986131c2688bcd13c9112e10388128633081c409844b023e38fc0ef83191042085c29481970ad21fcc29882c31c7514c64f186e88633081c71f85311c760c642dcc71d0e1d) (q (ReplayFast.packedGroup 6 0x1f9c2bd81f1103e22940188df91042375c40a81f310b2206c07686fb0e5e020424d807d010e0c7c6ca82ff000a203c03a865f0466003c4be89230a6e2062043c7e70af6375c40a81f310b2206c04e88a50b3e03b40bd87df0822073c3e48087001e0db41dc80db01c602544078e750e8a1ccc04b87f7031e08cc4be88190a8227fa04bc4fb1952234a04ac7151c023864731861c810f025404e87e703e600240088075129a1fdc1dc83650e2a203c3318e7519520482040c09d103615342af80810822073c1dc83bb06ca1ef415a880f002201d473a87f7043e1cb2040cd9500ea0202041c81700a61f9c2bd81f1103e22942cf817b1bf220846eb881503e601ac2e584bd0fbe020c37686eb010e1aac3e48a5d076e1c5400787c1059623bc29b849b103201f450c84ba810f01d46ca869280eb025447280748107205c02987e7114a167c6fc852a80eb01dc09b82fe80d707c440f881702f637e441087c900d6026c02987e70af607cc2e584bd114a167c3ef8dd7102a01d41db83b90e220b2c0c5818d001e126c02d80830642110425d86ed0e2a27e4242854109d21acc30d8613090d01d640b80530fce07cc42c857b034200c440d81f1103e05ec6fc88210f9201ac04d81bd114a167c07683a10d5e0d5c355836d06ca27e438a800f16ae203c33180111cea1d2c3a2872d0ebe1d9439e872500e201d41bd848310ae05f40d284050d1501d63f3857b1bae20540f98859114a096c12e82130fee25f43168e93103101ae40b80311bf2208440d80530fce22942cf857b01da0c04282864f0f920d5c1b68b57101e236438a800f0cc619fc00881a1123e295a018c81700a61f9c452859f03e2207c20180af00d60b0c55981a30c22025c01883150e2a1c6a018c2fb0db20be4018808680d707c440f86b5102e014c3f388a50b3e15ec0578ab303461844035825300ea166c2af83b90d5e058403d40af93321f9a035c81700a61f9c452859f03e2207c0d1861100d601d42cd80818f7a282203dcdd7102901d60d18ab30d6a100c25786010bb627e438d406b80a607c440f881703461cbc30887e7114a07cc2bd83a10466092c46f800f0fee01ac24d80750dfa36540d08dd716560a5440a830b039e2bac1c0840080eb100c38d406b86da2822029c81703e2207c0bd87df00a601ac03a807b141e38fc4d6849b0bba2da42b486b515b2007c29484270c020edc602886280f7283c0bd87df003e0edc6b582cf093501d6029881702f61f7c00f807503e2207c40b817b0fbe007c47e809500d638fc4d68053076e301400787c905a2320424d81bb01ce020403d8e2f0895020640b881b089e205466a84c915d901ee03d881703e2207c0bd87df1c7e01ac00f83b700a6301400782d1190206ec0738af3135a126c3e488fd0806115c25680bf066a113c1a88815000a203c4d78939179901ee40b81f1103e05ec3ef8e3f00d6007c1db80531bf22084602800f05a232040dd80e715e626b424d87c911fa025440d84030b6a206427489b11166205421384c9017e12ec18f83510e22001440786eb09fe1a3c49c88ad139101ae029881702f61f7c00f807b11d201aa03dc81702f61f7c00f8075876e3014166800e80d7205c0bd87df003e07c440f809b00f201ec057806b00ea0ef40c481b116d101d60f8881f0d6a205c0bd87df1c7e014c00f8075001e0b546b5884d15b23a842ee88190ad2280c213874d0bf2095469d82a30a8a034a03ac81702f61f7c00f82d100e901ae04d807b102e05ec3ef801f00d601d66b5849a80d7205c0bd809b00f601e43ef806b003e0edc40b817b0fbe0b4471c881702f6206c02981970fbe0ad4168800f018221340c2881912da13442b484f709ea14cc0118755066a1ca411c82e280a7205c0bd87df003e35ac029808100ea126c1dc83b7030239f2029c8170fda205c0bd87df020607c440f82e9003e35ac02981bb16d238fc40d83b7059e126c227881500b6110401d823304ae2bd400283cd101d014e40b817b0fbe040c0f8881f08fe0ba4005801f1902014c53283b90cb21924167870f122a026c376852480a707c440f8c810c6e15a440b817b0fbe040c23f82e9003e002c0048403101e0ee41db81ad0cb21924167870f01361bb40298529084e00ec1198525028239540b2854507320b9c28345258e2a1494359452989ea133c359450790360f3619a89830d1e248c2f98815097a245c31683179c0a121a174c81702f61f7c00f81030a0a38fc741831683e3205c2838c0b079e0f343e48517001e07c43688cf305d1145e60287e683e3141c40b85790942206c1e787e702f61f7c1e681f1102a3a2c20589e085d3141c1e787e7102e05ec3ef8c0b079a1f2471c85790f761d5c1748533001e01fc23f851700fe007c6d885cb082212f418f85051c7e23fc04d45178a0e302c1e683cf0fce205c2bc82e90f661cd418085170a5214c42e145338fbe1f9c060884d12862062298c59f0dc2100c10b871d0a571c4441045298a0e102c1e787e7102e05ec3ef8c0b079a1f2471c8e3f0e0e15e445e86e1097a3014007801100fe11fc0d9809b0312014c47f8599047612bc3fb803b098608cc6f74517902e15e42838c0b079a0f3c3f38c3f05d3205c0bd87df0f9238e400f84071ad6282c2e585c5093612f40e7808508fe2a6c18083e51c7e) (ReplayFast.packedGroup 6 0x1d9a2c1c1111529144635b840106650f8e6fc881107c6150c35b8583168e1374200880d0a21163e4868bdb1512181c2f6450b82221bc2199cb230ded04f629e819902790b7e2858d20834f0f2c491840f082608e412083eb07da0ccc16f872d034a069c06287248b1b03fc4a045858a7a04f21b7c00b06dd160e4088acd1031129e4c7881885ab126404c82d5094d15fe4058a2489531f7c0928e0c89432a542508a0080db15fc036842b095115ae14182d28abf062412c4425872e081c212455987ae1be22abc5690df114ce21588aa8a4b1ae446f88a709f2126c292858b0345149646f88a70d7213e424d852513aa176c49e88788a4b207c46f88a70d7213e424d86cf09be1aec3358a4107da0fac38181ef0b3e0bf4292445588062c8c308405f989a06e401b845508a61adc02f45318d762c441988b0b02ee2d22294c59f022223c2292c1890acd0bae0db82eb0775141e0118015134513b64068d6889d3042400744bb85fa2312256c38111de0eda251c9590771077633a88ab0082008c556413d89ba2a54500813d03ba1bfc1e043778cc6167c1bb44a183ba0f0224ac185001d124603f803a890f0f5c10641c383861752242c18511e5057e359815f077111fe02d810302dd117e2cf852a88af0d542954441810a0bfa106c34b093503f607e800e82471b340914197832e0832206c1970b35101e0cb859c8117065c0454193832e064a0c8c197032106ce0d987e6836f06dc3f341b983721f9a0dac1b50fcd07fe0ff87e6840308043f3407980f21f9a03fc07f0fcd06be0d787e68207040c3f3410982121f9a0d4c1a90fcd082610487e6840b08143f34207840e1f9a200c5950fcd03f607e87e6820304043f34085810a1f9a1f0c5930fcd0f5e2cb87e6831306243f341ad835a1f9a0d8c1b10fcd060e0c187e6830306043f341ab83561f9a0c3c1870fcd06160c287e6879b1bf438c43c18dfa16da1d5c6fd0d090e1637e868287031c5441043778e2620821bac67910410dce2d8882086ab16bc41043518b66208219fc67f10410cae3868820862b1c5c41042e98a7a2262171c6cd0fc907be1e781ee859f1b1441141bf8d8e06fa166c6cd161d033636180cc85831b0c52d42b58b9e37c2043c6cd010d0a8e1b4835484d31aec381425787f22fd2037c00900dd089e2c184a0843f1a9c4f7421783d639e20fdc6bd0c1907361c88d0e83770e4c34841a189a612520c7c01917d5062e367870482fb1a5c1ba41418d6a089a096c24b058104861c8880881ef1b341eb40dd8bba3a5206dc07712b5034e2ee8376815f0e4c666409584a230d2043c11d06e5020e3268a308103050406e8ace80fb0e9c51d40758706350428c846480df03fc096404980922cf2035c17b102e212c51a403198f2304401840538d6e1644458401f98160f3c00f87e68063358c64883aa803b07c440b881f0062204400e805300d605ec3ef8005101e0f745ab835906f60df46da806f060639d44518c5080df07340bd88470ad215ac2bb85bd0346104440d833f0e9622ac3af8dc514bd01ae00e81f1103e00c4408881702f61f7c0298005101e36d41ee8b5706b20df41468ac900d60cac57d88470ad215ac0d1881b00ea01f40f4806f0ba222aa03ec17b0fbe001440783dd16ae0d646da837d0656211c2b58afb15920a3462a88151446109c27689af14be242440c407587ba0d641bd85cf04d2248c2f68df1048613cc276877116da1a92037c40b03d233c445586dd149101ae0bd87df000a203c1ee841116ae0d641be8db500d6328c423406b82f61f7c002880f16ae0d64451868a80a700740188811102e07c4029807d1b2a020440f87f716320f0456480830b8a02a42e1840709862054035881b132a2acc03a8637010e01bc345408782f60252037cbbd0cda2c0a035c5c3098602a410b8821159205ec5a8868b00d619b4334830d00de234c3da80870e6901ae2e184c301521714040817b03f61d143a8873300d6234c5e68847197e1b045ba409583f622ac043c75100d501be40a87df0f561cdc22f88d300de096c13088191c0a203c09a89271c4621cc354892c810702043fb817b0ad215ac0d1881b0106328c595408387be0f7420385c918aa131c3a2873316a22f3465f88d280fb365403e8816810307a41f0841080fb085c410859f0d25014e3fb801d0062204440b81f1103e05ec3f587f119122c6c0298d951be6376c4c88ca300fa167c2df8a4a80fb1f9c3a287330e961d541c288d300d622ac31b807510362d445e68cbe80eb28bc62d406b89a61b7c57984f50ab2008c06280f680a70cec035401d8062204440b817b0fbe238410b87eb1bba0cd440780050fee014c1c2801d00d71304347401d80a61fc46e88335081a0f7c39887d70aae1e8400e849109a62bcc2518a1a803b0cd4466801c80a70cd4466856b0aee0072018c0530fce266440b80311036014c3f388a503e615ec07681f1103e01ac04e885900ea0c841bc849b0a9a01f43fb8d95165613ec5a8868b039e2d0a03ec1f1103e01d41bc83210936153440b817b0fbe01ac02987e70af600c46fc81f310b2206c0768005101e2d5c73a807d0f7a299c146821113aa173c4918df11b9501f6146817b002201dc5d585ef0bda372c213835b0426256c46c837f01ce155203ac083102e05ec3ef806b00a6))) (q (q (ReplayFast.packedGroup 6 0x2c0a185b518c20e2432b8111077205440c48cef007a012c24d8815099210f46a28a008437086c407449f831206e210dc33b0e3a086a1f2ccf30b962b6c24f8c7e83c333cc53f85f30bde15f42e881c7942a216a014c1f902f6012c4b98151022a00a411f8a5880371fdc00d881e828b1ab426e80b6806317cc53f84270ad21f0a00dc8130c66206c01887df1036078400d81451cee20446448c791ac6324458d87f11155006e2c081f3079e2e9c2ba8adb082632246b183271156071c54181a5003612c20f0c9e31939051640683650c72195c1dc837b028900c61cc860b0fbe00c40f0817f0c7218f20f0c581079e203c5d38adb0b1232242ba81e107ca22aa018c01f191200c4407463d901a05fc3e482d70b6a01e40d981851ce21f2a31dc5cd0d6518e610285b48c670074409461b870e345c1c6460d867e2d5222fc81908be1e6a303c57110c917962c385e181e2335a143c131015e0a1c1b38d608baf36ac40845bf86ea2d522dcc393063116de3318380800b001419145b585ae141404d4227844e2a845ec8a7f15b61b8c21a82390da621aa1f3cb1b115507860f083e7130906a60d4809a8b5b198c19f868b0d7a0a3c52b42f785ee1ba22b8c66316a9144607383d889a70dd43254243885a35dc2f985ed177200842e987210ed2090a25fc7c909290aa616b850505520f6217bcc7f0dc62b6c21986d30daa29da163c1b3077206b603f87bc83531f24161850507760db40d681ab03521f0c6df82f680ef01e41ec81b3031206142cc86d900ee0b1c00744b586920e4420d42eb83020baa23cc4010d6e13744dc81090a21110603c820907ae0bc401a83d8881f190c3208a5285e30c8422041b7831206dc17883ba8813062452e43df86e610221e5c8ab10d60454551421b8d16198c6798b5511a2086a1bdc3e1010a0f6210cc0430d8215e43688bd111561f443a381a115e6134c3d08c95163e0dec10c8957143a1e9a1dfc20908350ed61dc818101350dee5e888ab034231642b843339b9e054218cc41f04021c0420e42e98412026a16bc18107710aa603c809a83cb203c74687de83a7099435f87f503a6117430786a10bae30320e9c7a90f5e2fb43b084828233206c40a84c31aaa206426e8cd11992172c2cf85ab03da1f7c29f8535026a203c0cf8b6b14e1028e2ee824b146a2a5c3c1406d82e62b0c5a440298096045408c811d05321e9c23c8ca8802312fc036400b801607940148811014605ec40b81d303d6262468f8b2d1cca12d41ef84130e8e203c42c873f06d2003c0088071055215a42c8858b0b96069424d868702ea18dc4e742a9801600a440881d3131212d44078369001e00441ef8d1f165a399439887cd15ce2f4c0f5817b102e1ac435581431bd2083c23584451112326c3e1420f902a1524261851905c1074e005840303ca00a440880a30dc205ec40b86ab028610040d188b10df6206c0d38379093612043fb82a9001e042403f85b50372074c10782d706310aa635880d701c206e42b381b500f20dcc107400b80520d9c40784b50015079601488e11bb100a6051817b102e1ef4014833503ca042420087c3088a112a0f2c3cb113500a60bd881701461ef40f281eb00a60d9440786af00520f941f483e7055215a42c58b4d131a171442c806b09361cb42cf881b0c6e1eac1c08c850cc60dd422e899685530d9440780a300520f9c1f483e502f6205c3de81e503d6014c35586fb03460de440d849b10b2153448d872d0e6222ac3d087cd1772109c42d89410986039c5b382e083cb014c3558109080201fc37d81b906f205160c4849a814705ec40b8357103e028c7018e7706ca203c5ab81450ad20bf41f088d9093607e431b8e751d4a172a0a2c81f028a028c73b8365101e278c701807f02f6205c08483d903721f0c0ef81d3076a111418c88150fee36540258ba3165505163de860a8147207c43e814506ca203c1f283e903ca07e46488b5d18f2358c3d988ab0f8a2bec0518c990b5900a643e86e100160db400784030d561abc01481a7066605ec40b858b08020f2c035402980160db4007801106e20d5c5ab837b04b6100c0a1839b02f6205c35781f9082200a42b485910b16100445e849b0796378c1ba82cb06f2192a014c31f1b2a0cd409b82a9007200a43e1400b880605ec40b837106ae050c005836b045208941168b57073620441be89a1022220640fc8db50822103c18f8c0b1cee0efc51f887100a6068c17b849b034e01e41aa8d9505d2372225ac3dd102112ae02589a2825f0dd4097862680ef01dc25a84ab19d20bfa2dac1091c2e0f6205fc253065e277a02bc057099202fa2d9c77910c916c603f810307b116be28088cb0bba385a2cecaf71515166e0c283b88b2f28dc23943e392ee391a0d3c81f034e0f8a2cac4011b110f8e20188151bf2113c1f1411f88060fa408f880e8b271adc20086f68a2339a400743838d6e203437f874e834f37e41c187df1036100c28881a707c5127e24f8aaa834f07e435b85930ad2162c20081a70941164e29e89b9187a039c213814d0222261c54a451183f21adc201859287c71adc591863c870737e435b840307c614440f983830b2720642d385c50ad20cca1c1cdf90d6e146429b8593070604d43db453789ba30b42508a010a6e1ef450b85608b2737e440783e90a86) (ReplayFast.packedGroup 6 0x2d5c00d8239048201c4216809d1aee052c4d14071866e1fdc40a862d00aa29ac69c84c10cc60c343348a531b4a27cc40c401b866e28e44c185f30bde20142e9801b1a720c341878d9a8037269c038801b06fa070427981cf0b8907fe3ff810f1051053e66088c707c5018e2bc8226802b053c009881b002a1f7c40f8923136a36ac119823d0472090440887f7066e0604031880e83030e44697825906ca06041da88c7077d018e40d85cf0bda1af4009840310be307c031826f037a079c5c688c703fe00f4235846f0c62331c55a426f94222c9c3a341ff87ca05442be818e80c7173c3028062802b206c43b8013062a206c0a781ff0fbe07b404e801483ff0c542e787df0fee05644078923066e0ad411c8593102e2694031414f829e004c40d81ff102a207c4f08877136a0c7c55d8207083507fe40d814f00260c543188815098621dc49187f7157608cc347831f0556096c69581ff1031090e09187f6841f344c41b82b2829f053c20b41a5936a207a0a7c81b0026053c23581a5103e0f443ec41ff80260e5c40d85cf16aa14ac331835103f6231c12d848e834b004c0bdc31504dd053e1cb8207024605d440f814f102d05d640684a4829f15e451e89230dd21b4c16e8bcd1d6a106a091c207072e024e18a841e802b173c0f68923047217b442c8337002a2b740c780e902a500561b18ad08027204c00a89990025005600a881280ab269c02a40719112325a031c85f183e015600d8c950e6a1d1c0288b8c80372b940a7401580aa206c009801b051a007427583350fbe07e454384c3098e130420884ff061e024c3ac8b4f031e005402fc9111a32014202ac81300aa004c00d801d0d6e100440687091bba113c40888150a86143c63b85e3101a150c25d83c480ab004c02a881313c637643ef40558026006c00288128027204c031801b1036017c0918709101e00740f988590fbe002c35b84eb00a601544088d1f168e39942098b2d060a1cb43a387310f421cfc3e680130c6e2ee457a849b084e009421b834308d6083a009c7bb0ade05d400981a501de01c202ac6570f92193c1dc849b0ac615941c084ad0c26187402a412380be204c031801b10361c2449486b70802014c3ef86fb101e002c0fc83790936137c31d85ed084e2504073886d029a09d456f405f9026017c031801b1036048c00e80530d6e36d40f98e750fbe2044005817b0936137c31d891b0bda109c4a0834301ce2b945b3873110321f3429e820e82f7002c50541239b6a07cc73a8143003a1adc029881102f6173c0ff8dd30936137c49182b50bda109c286853f0a86206440a89e108b6048a0ffc6b703e618dc1bc82cb0df615a44c6881503fe206426e8c2d0f7a0eda0ffc1f310ae217454d85ca82f7014c6da817b123607cc6e98db50d6e39d4408849b13aa15342e3881910ba21644558bb9084e1634662894082f702ec408405f9026018c40d805f02f6002c0fc88170d6e100402986fb06f2246c24d8e7509be18ec2f685ef084e00944a080e710da224c0a641ad80fe04dc328405f80c60dc431987df0d6e100437d837900a6206c40681ad0936137c37f8941084e17b431d854300be114c0c3836e835b20340d6849a8373138c1aa88f0834310b40d08bd90aee090a0c1c1ff030606d20d6c189043606b40dc42998a922fe2023c42d0986268c23a804714d62a22138cbbf0b521c2a102c20503fe026a0f4c43317b102ee1bc80b880c7207c409881b017605ec0fc800b003625ec38e886710221f2416b85b50a0a23940318b550cae0274340881503c209f431689e680c7050c00d881b0736018c491828b0466339a031c09d102a07843168063111902ee40f88130036206c3ef871d003a07a44bd80ba83630f3c37440bb901a2054433854300ca204414c87c907c20bf405d849b0d56142424288f3001e06c424b41e999e6278404e81e9081609c214cc80d0ff6086a138cd6318f507266798c7f14fe2b6c0128aab07ca13040fb81e7033720fc347418d898633cc2e58c7f15b607dc0f3853281b71abc2da40bb8f9220342a1896f0d6231d42da844501b502762618c5500770ddc344403980fe04dc01c803a8037006c3fb409780fe35ea00dc81b0176025c40d801b102605ec0fc8b2b0676104c40b81c910b2066c02986b7067607e4005817b1a3e14141db83b90596126c26f818d0c76026c2f6809d13c22ce446b885a8393006c04b881302f6205c40d80530d6e002c20086fb06f2120424d84211021025e40d80970177204c00e84eb047a254449185b2812f006c04b881710261f7c0e481f30d6e0cec13889911a3e014c37d85690b1626343e4849b102a0b2c3ae80bb076d09c619083790936162c19d81f30d6e104c68f87c913c220542a18dc71122003a0e4c7df0d6e100402986fb06f20cec35b880d13c2126c40a85430975025e2758632800f08dc00387230e4a1e3c39a87410af62d3427d80ed0d8215cc5ec843300e207243968329012d07262bd81e31302338c1ea81c8809f15ec27d80ed0be610cc57a8a21169a248c5a880070e4621ac3bb8735009e0a7414c832904e232a42d28ce281730dd405c421b8c720aa200dc01b0fed05fe0258ae11681006e40f881312f6006c409881b03f205fc0bd881702860e7c10d843d1cee20445c98c9118f2358c59783e6887b)) (q (ReplayFast.packedGroup 6 0x25cc0bf80e7006103163318459160e2d0c33280c1151238dc30f800f0a321a9c35685491bd1015e07784ef102e2054062881106ca108432b82590b6a126c25f823500f2082402b40c599e62d4427786d5123a1b8c2b480c503ce078411f80fb0ba22ee4213871f06c2044c0a680e70192143c352853d172103ee11f809116a21ecc4358aab0f9e044c71089108197079c34785c905262b8a062c6d50dc624746fe8cf316a213bc0c9823f01f603dc1948b010d1621ac184830f06c20ecc06280ca81f707dc2e08a6b01ef22ac3a38e9d177103be277881719e62d445ab880f01f61b54021835912ce2ed4077891d13c212ac2618957067a2c1c21886891512297c5a1851b01ed03ee1468143073a203c5ab84031022056418f82350e022dbc345868f0b6a06f42638357151e0c3c07d40ef902a203c5ab84ef102e33cc36a804306b2259c5da891d02f6064c551837f047e0a444558ca90192297a01cc81b0026005400380970fee0d240a180ef0722343c25a81df0402082404d88c904f2044430d898b029a054401c800e81df1fdc1a484030336204407781a9098629ac0c640ef8f9215a42bc881701de389c06a84e883530bdc0e4419b901e2d5c36a8359176a1b8c0cd81a913c2130c5358689098a2c5c1a041a9901e2d5c5da86d50dc6066c51e8817123a0d646798815032606a40bd837d029a05441f7802115f106a62e7885f056a17b429d86651555066e0fb85c10335064e67981e1044e2bd40fb8a6b1155053e0d583ba81f7269c1374097800e0054009881b029e03ec3ef8097137e20443e4858114fe08fc3708cf315b606a463f4097851a025c034c2070ad215e40c9881700f201fc40681b508361c040ec816902ca150c0344097880629fc119823f046e025a07dc7df029e206c00386e1002a03ec2c089bf15b620443e48a7f18fe33cc11f81a98352205c6c581fb102a27844c6842b03c62c1a0fdc42708d6150c555850f093a130420386890ab616da0d4c581076103ee40d8007029e004c1c98b57002a100c103880f16a233cc0d48233047e025c2b485790afa064c40b807f101a06d40b884bf10221b541ac896701f6109c59885430a7e20544ac84c30383287c1c040fb96a217b45dc869f17561ecc3da87bb0f9e1d4c3c0891101f60af45838b8101a1025e6798adb0dc60bdc3748c7f0daa205c213881107a620343e4878b0f1a1c9439580c10856003c04b8814835333cc53f85f315ea248c4a985790afa109c3d987bb102e1f3c3c88b3107a6150c4b388150cee36820c9c5690af223ac1ec414f829e1f7c00386e1002a004c3fb83490352204439d8e470406141416187bd06da0eec09b81930cb60be20d4c9bf000d053e00a8013029e1f7a0acc0ef0835053e103873b0fed03be1008209035101c655784fd15e622ac4d3829115e9001e0038071103d00e6073803d007101c600a8013062a0a82003c81f00e2001c40b8013062a15ec3ef852b0b3e3702027c55b0a55001e00a8013062a01c4201881b0286298c0778817101e15ec27d80ed000e205c0a1804e81df004c00a87f7072e0c543cf407180e2207a053c349084901c600a8013062a01c429585bf0c1a029c18a80ee814f2d6c2ac849a80e3053c03888171036173c00983150fbe36045aa852b0cc6167c0fd826304be029c2ab8ad50b5a248a053caa1014e213c2e2414f829e004c18a82430026081c18a80150df20c841bc849b07be14aa0a7c013062a00545318071101e15c405240718026005440d814f03821fdc40b831502b201c4121c3d7069608362df849a834b011c12d862480e3203c18a86f906f20c840d286a90fbe126c0d0881500e2117a0e0c14f0026005440d87f7102e05644078159062a07042b4820d0b3e17140ef89c0841b0c5429541c1862a173c37c832106f226942f6852b084e167c0e0879b09360d5440c41c18692107424d87e107be0d5410484690a8e133415341a5940e36140c7c20d0ded053e121801281df0f7c1b982e880e30d5444f81b880bf106c1c0835312b2056c0da40518a7e20dc68985e702de231c53e8e4680370194316814f02dd005600d881b00260054028881f07a23272028c3150c0d005600d81a50fee006c00a801310360c5402f87df03da216419b809d102a18b4038881700a204440bd880f07223982028c14d02a203bc074805115ba1cd42e9872282f7044408e8a95103101c60f6857b01e226741178bd902a612f470285d880bf05ec3fb401b802a206c00d881f00be08f453f85790f45017e00d881f1036005402f801280c7081c038405f8fee100c0e087df1b5633cc19b88110302203c5ab805f098627843448a6b0cc606342f583810afa0b742cf8af514da315202fc063066e33cc6d58275053a08e412082a905ba1a3c260805f01220c346d28b4280bf1a3c26089a704de2e340c7805e8553320c63c8d6315550a76031833719e6257457a81e1044e24743d981e714d61d1a13accf30d12130411382411cba320c63c8aaa844f29fc2e081e0843f080417441c18fee081c55d8071821e36ac408810508360c7c1a7868b15260ed433187bd0702040c16d401b802a004c40d8315043e006c5638815047a21945468337133e2f042f786630ef22ef4260825b0d3e189c4848e0480370c542c988170fee048c0ac87df101e) (ReplayFast.packedGroup 6 0x11c40c88c31029028604880eb000e1b6c40d81770d76028209bc01101aa01c40a28007079a200c1c8831881ab001c2758df91026024400386bb01aa15ec0f680f1169a26a442c8b15101e001c35d817718e61c1403884eb1bf2004458483f906822bc206ac0d5000e1aec40d8b1100e2024440787f700062c9454288190cc619ac0d240d5802205240388091000e203c3fb88110006234440c87c900fe052c09b80d5001d052e40d80070d76004403887f700fe039c27e8349012205dc17888e309360d2c0c484e30ace28342cf8d8e80ff0d240a3807f026e06b4178849b0696127a0a3c7c9012f003c3de859a80e3001c2758df9102601c41b88007103602446c0801102ee025c0a480c70af603b40f680f1045e37040a5814d0b5637fa063c81106ca193c32b825905ae1f242af83b5030a1c0400784410935025e00386bb1036024447a81771b022c2c5888097008a052c26a80eb06c237f452f84fd115501163b98747008a0cf44134097800e1aec40d8b11012236045428905022a025a038c0070d76206c0488d81101e23445b5814704ba025c075835d00e1025e6fe8ca881231f7c00384eb1bf2204c04880c7021e1fda048c7df000e13ac6fc8813018e024400889db1022001c35d881b16222c2c04b857b169a03b40bb87470297197458240c78fbe001c2758df91026052c063880e8297001c35d881b012215ec0bb8097169a03b4407800302b206fc5b587268123001c2758df910261f7c00386bb002202441c982070d9620445888b0b02ee106c18f8b488123001c2758df91026024440787df018f031c40d80110341031e0038003103613ac6fc80ab00371fdc40c801b102902464078091000e1aec58586db028a13ac6fc801100060d645428b25115e0fcc482825d0cce168c0e28b95075e0af41ed877b0f0d024600384eb1bf2204c00386bb103600443ef80c7173e13f4579814b101e000c048815982b208dc582875a82b309741ad84828297081c06084d509ee15a42d888110f92003a063c14b101e001c35d881b16d608dc11f817718ce031c06186bf06fa0a3c1fd8b488297203c40d85f3000e206c5b5817715ea10cc27987bb037e1cc454d8b071b76172a050caf509e202842f94149903e051648180068227206468a881082171aac47d83b481eb0bac38040d180223904008800710361df439585d10cce18fc58082ba8167206c00880070f161e343b6872b0ba22bd45dc86670c7e009410a409781ea2e7a048c00710d61c8c1f88af1067a2d4a046c7c910d9015e1ec81b500fe1252026cafd0e1100de161831c8033204c4088e770919004e04d82c30775004602b84eb103600dc009801110ea08f443d85f317822d4443b8331011a2b1c6798aab0f6600643b98296806f1fdc048804d000e00446d58933006e2044552880f012e1f7c2b6857d066e130c4688aca812f024402680110dc2001c1e689e1063e35ca048c091009a015c3fb84eb0022001c40d8097078e1f7c4088933053a09d42b682dd0cde19ac5a48aa511a2203a04bc007119e0042048c04d102a015c3fb800700221b3c04883d10dc902461cb809680af001c0598010809b004402b88128027004c0034037800e11b440d40138cde34e2008c007034e00dc40f881308d6001c35d881b098631bc19b8a8d14d61a3c34487f7063e198c3338013102e1adc026880f021e09f45528391028a20445888091093a0044215840108ea0a6428c8a8881232ac464685c8809b001c261881b0d761a243338a6b066e31bc0018819009a1f7c4688a890e8e1cb423a847b085610c45588c3911562fb42e485c30aa2154c0a581490d4a03445d4404d8026205c26e881b000e31bc35b84c3151a1fdc344833708d62aec028880d1b1633240088d0318e605cc4084013800e130c40d86890cce2a3419b898302ee004c2168d77047209043da886b08fa1cdc075804c80ab0d4c2114037800e206c01b8877103e2054046880f0122205c35b8055103203145f984dd152a128429e81390b161bfc6f4810a80ab206c0038877047a1aec2d3895d04d219bc47380550bdd0246198881b047a001c0bb80130a622d445e085f30926219419b8a8d086a1dfc3378c7315620afc67187b0811b206c11e8091011900de40a80370226001c35d881b0fee207c40780b1021e20443ef86db16222c2c19b872d0eea056411c824104da33e44618ab910322fbc5624159800e206c49185ef0c5a230c2e6869f048e206202ac3370d3e147c29c8ab8806f2054003800306e2044c0d3881b006e205c3fb881f103202ac09e4037800e000c40d8013066e1fdc40c80ab02ee024411c824100361f7c468867300a9006e45c89af0a822a2c01b801a8123206c0038177066e004c4ae8af5160a2c240488cfc8227001c07dc1a7102503be3638b5313a1032e529840f1d260c6c1c240c58a7a2f5423c4097840e05d2038c07103ce2a9a02bccff000d00e623183f3115e241417785288063118c62340158d6e1bd2009c57703d1001e40d8007012e00c42c081ed00262fdc2f2898d07c9004e0038031012e00540098403103607b42c0898d0bc20722018c007012e050c40d8015002600e414684ef16a233cc40b80ef1bfa015c23584ab098627844ab842b0c6a10c4535868900622c1c062856915b500c626181e70196)))) (q (q (q (ReplayFast.packedGroup 6 0x20444ea8d8a8053011c40b88130fbe00a440d8007002e07b45fb8cd310b223d45a8804918aa03bc4c64049802e07b440a80eb01d2045c0a68583103100a60088029000e008435d87f7016220445888ac3096a03241c88017002209f405a8d0f071a0da409f813b001e1efc0cb4029808e205c3ef802900920082026c8ab0796097459b4049800e206c00b81ed19a6203c00188d110322dac47a8585102a29c426180458cce1a22014c7df000e008440788d1005231bc40d8007000602aa014c007101e000c40c87f7002e07b4669813d102a130c42c868918e6199c0534021903e005c2c080d0802f00840038029004201c400b8007008e205c008807f009201140108071000e01fc3ef81f9126615b42be881b056a173c2f68c6f1036001c0238aab10b619c43ce899706221e1422e4045800e008403880450022011c40b801700fe012649983c3102215a44068e270c9e0812022c01700fe00840388371008e205c02480070fbe0f0c0fc86cf1022011402581510222047c4738d9116523aa419385ab08ed011600387df10360f0c4088b5103f224cc2be856d008e0784022823f07da0fac08f80ef049a03da024c02100e2001c00b807f119e24cc2b483c3008e205c00887f704fa20444ea886d00ae0124026840513c101360038071126615f42b686bb1b223aa40c583070b56246c6ef4049800e1f7c40d83c3102207e4023801103c22054119862d008a047c08881d502a223944e34045800e1b3c47380451d51005e0108007002e00a637080fa802f001c010881b00e200a400b8813126615f440787f90ce2012200bc029000e008403886cf00fe005c3ef804d0fed005e014807f004201c400386bb1266203c1f480170ce2062a024c00709b6206c1f48ab71abe2ac40248c0080ff00844094029800e008403886cf0d76206c023881700fe204c4998b5100521f7c40783e90006062c75488190b3e16ac2de853f0122104459883270672109c2c740299036001c0238817101e0fa400189351652167c014809080ff01fc3ef8007004201c436786bb1036011c40b8813101e0fa400188190a7e24cc2b6857d166224d421385bd0316288c183841080ff008403880070d76050c499856d0afa01fc40783e911a2364412b81f51bbd01fe01080b3104901c600381a7107901162cf80908043011c40b8007018e23d440d80710042001c35d80a1018e0dc403f8b1116a22b0c6fe80450e6232fc3d785f10e4603142d38bef09b21482062c4611032255c0628814818f001c35d8011080601fc5618b11018e0326335853a818f001c35d8021002201fc5888ac3080603240638b5b0a9a2d245f183408193001c35d8021002201fc5888ac300e2100c06380c916b6200429d854d018a199c5a487fd0682029e65a80a681930084008807f018e0de41908071000e1aec0508b111586100c1c8827d0192004400383411692153424d40c983ee32d419940c78b2a008205ac391132501fe0108011018e01c60388007014201fc35d80b516220084370801108062b0c6fe87470f120f6c407800716221b6c45783f306b224142d1811502f102d640880110806008420086b70dee028403f8d8900a61f241bc886d1962109c255849b102a065429e86fe80ff011c40b802101420044201807f000e1aec0088b11158614ec333866b101e000c457859f0b4602445a489fb014d01fe40887c90fee21b403f4041936629d2010c81f008e205c0108041000e02841b8840311ea034400386bb10361b3c023856d0afa05142e88c7916a217bc11f80ef13a235c409b8b110746297c0a4804b019235fc39180b505362f8c3a340c9819e03244b0414990362d4402380eb01ee033c551413780220f4c3c381370f26012c3ac83fc81df001c2cf85a70b7a03bc04887a9009625cc6b38722828b15f42b680070d761b3c008872b0f6a1ecc3c687ab01de35c4372804516220f4a077c0070b3e169c2dd8461170a024640c8a01102901060108011000e1fdc1c883cd0631008640f8091101d005e2be856d1036173c00380030d9e1aec023872b0f6a1ecc3d087ab01de0514352835b06ba1c9400b84310082008445b40179036001c001804708ba216c0be88b7002e0542048c40301420244059414583ae1d240a640ef800e07dc2de80ee804300840a94137808e206c3c5878d0f421cac2e88bb90bde009421b40b3800e206c46880030d9e1aec02380110dca0344679891d01660f4c1f98b0b115e34041f88a230b7a22540e340eb808e206c5d5871f0bd9035610082090e02026c161814f05f5028602380a10fbe035440b40a181421f7c0088007079a16e2050c0a100e21f7c06ac6b708020044103880d07b2035462689410e9d035620085430705029e261881b08f6268c230842b17fd02863ef80a10022001c05387f681a324cc00340a7879a029a050c81f0123203c201881b000e1b3c35d86e516d624745a88cf31bfa034458883f31bbd01c640b8047800e13ac6fc881301aa0dc404880070d7613ac6fc8177008e15ec0f680f1169a26a442c8b1500e231cc3828797060a1a2a023c81b0022035409b80c70122011c27e8a0d00e3001c35d8b11161605dc03884eb1bf200441a08b62808f01c43fb80070d76206c00880d5026e031c58886db012203cc07580a11b96084c5288cf909a2) (ReplayFast.packedGroup 6 0x20e400341e58912001a0f0ca43000d0776245800683b723dc00341d99a66001a0ebc501000d0756429800681bb037400341c985ce001a0e3c7ef000d071660e800683832bac00341b58c56001a0d6c8a1000d06ae4b880068353176c00341a7997a001a0d2c937000d05060a0800683432dfc003419f982e001a0cec01108e5066e3148006833324fc003419792aa001a0cac849000d064e5898006831b0674003415782ae001a0c5ccbb000d061e4258006812b0254003418389f2001a0bfcc29000d05f65b4800682f71d340034179995a001a0bac82d000d05ce497800682bb140c0034159910e001a0a9ce0f000d053e42a800682971eb400341499262001a0a2ccdf000d04fe6828006827b2ba4003413b95b2001a09bca6f000d04864958006823f27640034119927a001a08bc011129104561a680068227193400340fb8bfe001a07bc5f7000d03be124800681d7094400340e9888e001a068c0110871033e008843a81930cbc00340c78ca6001a062c449000d02f62268006817317e400340b78bf6001a059c601000d029e30180068123177c003408d8bba001a034c6b5000d014621f80068093110c00340298c5e001a010c6b9000d005e00b80290042207a022c1db07810086003881300420cb404f87f68043204c4bd804900422052014c81f002e00a4022800701421fdc198839313c2205449f8543136a0034442820705ca003a022c3930142207c5228811008a024440a84c3137e081c034841b0b860c7c2cf85b7184d01165228811103e1b541e680510b7100a600386b901421fdc2ed8029008a0cc46d5868b1022198c1b283810626256412c4045800e02843fb85db008a204400387df0bb626fc02488150956109c037808d0147001c35c852c80df001c35c82fd07c2212c24d80a31255012600386b9088623dc49f884b0496137c17e886d0a29011600386b906ca011c3e4806f0d6500a600387df01421fdc2ed86cf008a0cc46d5868b1022198c1b28049102a1a8c12d8029016d0236073886d0a162582023c0070d72137c700404580221aec36787df01421fdc2758cf3123a011c40a84ab09863444046881116222c2c02281dc811b001c3ef80a10fee205425584270bb6195c0468815014e20642a48df71aa9029e00386b909ba0eb428a83e10935011e00386bb0bb61ae447b8047109620646fe84df1c02169c6c9881107ee363a050c121000d005e00b881e80ff14fc05e4017802e1f7c03f8323012220544098021804236544f04021851a008203fc07f0142001c2ed80a70fee0cc44f08815127e18a434582330cc63ada053c9b5072e018a050c07f101e36e40038003103214fc26e892f0d72203427684bb0ad20f8424d8bc710221ef4537407f80d6001c04888150bb601fc26180a10166203410380a706f6092c129800f01c206d40d982fd05ea0bb405ac4d3093502ce2c080ab8b86167c0e040a7800e024440a85db0d722034103837b014e212c24d8601157a04ba053c007040e203417e81831af21f0c0da87010bea061c17c822d001d028600385db0d7202844df88110d661f2426f806e8143001c04885db0d722034103837b0052119435980070bb6137c425812f0935024600388f7127e150c1a6824b1b160a7a03fc007051a093c010406b80d6203a038c7c9102101ae00385db0d72000c40c84dd0a7e24bc0fe88110f7a0c4a023c0070bb623dc31480ca802f207c00b80070bb61ae440983230016219c40880470d66138426f806b1096003c05c87ad0935011e0a18813101e219c1918811008e0fa46ca8d90808f001c2ed86b90c5624f451589d5001e35344254017802e011a024c0070bb624fc31482331d6d005e2018017101e1604441895f0b3e205404880030091005e2018007101e050c2ed86b9002e012440a8ac7009612ac4ab84c3171a109c5c480570a3227342a480e70976144c0ce806f9096138451a800e80af118454487ab03ee1f1c1704049800e2d5c4078143051a176c49f862902f6311c5518cf308b238140f288d5193e148c2d4830b04b61a6c34f8a110e62188448e86e50f76198c1d2863e802f2dac00188d11032005c40a895715322a22023c047000e160435c87f712be205422189b51451011e00385db0d72011c6d587f70c5624f440887bd07721acc1db818918ea0b441248e14808f001c35c87f70042110c5144029800e176c35c83128043001c35c87f7102a28ac51484c30be9005e00384a105fa2152008c5e9000f004400380171d1e069a008c047102e204c01080290022001c4ed88110092015c304881880af001c40d8c8f08b2317a024c01100ae207c00b89db10221adc00386bb00722064024897f1029015e003805700de0e5440c406f802e14644df811280af005c00386cf002229144088051879226f2024c0070d762c441b88143002e11ac40c8ac30b4e370c00385a715721cb45628c630a3d00e608783930a7e2fcc09a806f19d630ca010c813005200840248039000e206c0cf880e8073001c35b80170022203c001881909ba14fc01c81fd1022340c0298d8b0b8e1bfc2b4849b0c6e046201cc0070d7614dc01c88108093004401086b70052001c40d8abb101e1fdc00183491032137429f8049015633e4235825b0c620ac439d815d041d012629f84dd0022001c0cc81fd00a2)) (q (ReplayFast.packedGroup 6 0x27ac52a846b008f1e8401180d0802f005c023806b903e20542bc804d898602aa023c1b50352135c5298659103e15e44da86e91ab2145c1db800f0d56072200bcb570492207c2bc8017102a011c0c38a3d1aa6335c26186d5199602fc2048810802f14640da81a90482294c0c987df06ea096c0ce8017030e28f40dc869d1409005e124834905f2005c4b24003901e0e2c03d800300d6013403ec291046d0136001806b035206d4115807b00d206a409d826d1022138c0ab8d4d03d203ac007400380f60134407838b0286027c045806900fa000a03fc2ed010500b603486f50df600540d480b3115212bc22882df03c200b420a841900fe1c02001c8150fee130c5468b6b000601a40d481a30ad206fc74b8427085e02cc0ba824b001e03042728a4d01350136407838b00f6005404f808b00d200c42a580690fbe205401c80570fee04840bb88d108b22dac21784290df627dc02683d71bf5027e0da8069034a06a408f800f101e0e2c0d484e50456026e0ee836d1021022e00a881680ff04cc0b2407d843200c2023c01504920d24023822680f70054118401784920d2400b82ff00f2042a009c189036e0824100801280d706a40cd80ca80af1f7c40a89570fed011e45482fe8073205c3ef881512ea1fda018c1a90336118c62381a0802f09240d54015802e00540238031016a06a404d803900ae11942c8806b06ce0d9424d811306ea192c2b5862680d7005c2c88047006202d40d481dd0276126c0ae83750c96189c111828305a6128c1c04047808e00840d4853f09ba0c4c0b98bf08073026c00b80570ad2100401c807b102500e604d801500ae15a40238021007220646aa881480af005c00a8031004209d2018c0470042137c2c58e6903ba0da403e800e802b00c403580170136119400a805700fe164424d81a9022604ba03fc017004209d402bc09b002e00540188465008e00840d484df0b16077403e80570df603dc2c6800f0afe189c33182390fed015e0d4805680fb041c129401580d6005c04d803108ca06a40da861f06ea00540a981a7018e126a00ac06b002e06a40da81190062026c232819f04ee31d40ee861f008e003c2c680e1136e0cac13680148063011c00b81a900d601f4018853f09ba05cc0108313011602d43de809f0b22126c08983750c9602ec1168399001e03fc03f40bb835206d40d282d8813f008461e813d02a501f626e853f0042162c1aa809f09da224405d89b68063011c03e8030817714d4099819080af0ea42bf80568137005c02380490a86066c0e080dd0686126a045c06b0176022c00b80b5044a0a42045c017062a02d402381a900fa06d408c812308ca05041d4808b0c3e132c18d8e4f06ea026c24d83730a55005600a8016806306a40cd8031033102ee00b806b016a089440a84c301762a343fb40bb862a06d40a08457041902d600b80b5002e06b405d822f1026203c3fb881107ba336c68f81db8802068a05dc01700d602ec43881a2835b005c13e806b80d6011a084c0d3042a032424d40d784f606b204fc02109be35340f48173001d015e0d483a917ba187a023c057008e005c3ef824f013e031c0898108813f015c02380170fbe093c04f80210352076c40a81210fee204c21380d71835093e05a809f062a1fdc5aa83310cc6309c11c81db1029052e14082050cc2126a084c49b09be07740058812808f015c00b80b5035204240a586bb02760cc42a6804710222c2c5888b488297027c3fb410980ae02d404f802103b604063ef81a90fee205409084271842035e11980b2816b008405a814b06ce0a0410286610c4639a205ac1a9046e085463a800f06d20772022c36909ba02d409c8d29008a039205ec0bd0212028a05ac021001e0bf408082a30145015e12a80170fbe089402b881509860a4401081a9036a046405f80ef0d1e31d4007833503ba2bbc3de80d702820b6405a824f128204ea05ac1a91a4602d2112c19903b6012409d84df1282077401a82250f7a293a13ec315041d015e11b81db045e06a410a8021101e20543fb81210986012c4ab8427171a2e2402b81750a32273463a854918a502fe0da81a9017d09d609d86fa84ab005c13e8293051e09d440787df000600840d482550626206212ac00d044a09546df80350f8615a4200895f10290a4e13e8199002e09d4148c815158e1fda13ec27d101e000c07781a9036a0464010800f10320c4c1b6822b10210a3e2c2838a84fb005c0ab8021036a06a405b819904db09b440a427584ea08cc3ef823703b608bc40787f7102a000c4688b4115520c0c19e8dd484eb06a411b8021016608bc11b81db04df109c090c7f70fbe12ac40a41158242045424d426d8986093a05fc1ab049e03ea003c0bf000d09a62d7800684331674003401180220862131c0110b2d097e292800684bb115400340d381a6001a12bc2a5000d05860b080068107020c00342539af2001a128c01106bd01d603a8006849f17d4003409f813e001a03ec07d000d09365a28006825b04b4003424b84a6001a124c8df000d090e73680068483093c003423f874e001a11ec783000d08e632a8006846f2acc003422f91da001a113c5fd000d085651a80068427229c003420f8c22001a102c24b000d068e0d1800683fb27d400341fb9452001a0fbccb7000d07d6297800683d3) (ReplayFast.packedGroup 6 0x126c3e980438006203c3b187f680570e2c02140178056005c021c003101e1f7c3fb881900860994052811d010e2a8c6d785a9061e284201ec08d093500e601085150d5a00ce26f810918e900360f2800d006621b4134801501d6385c63a800f06d204da019c02d0302175a016c39103ca00a41a48249027e0aac67a800f04f233da00ac1e50092008400a402b802e0e2a006c00d103d005e436824c801b1f7c00481e500920084201880f10da09341c588191b560cdc00686e30ad200560eb851501d631d2006c0030d7a1a7434c869b1342217c29c8a108013079401480210492084c0c1849b05fa21b40eb400786ca193c12c82d7076a06143808077000e0432001c003002a18ca001c003001a0134004801500ea00ac00b802d102e1fdc40a8811066200e418a8b550cc6309a016c017034615a413e8237008e0e4c40a84c31aaa206409a802d0b8633ac125859f001e34a430c8db6802f005c0e0802b00ea01a400a81a9102e1fdc408833100720c545aa83750a56198c24d855b0ac208e4019403982ee01b2004c04d0006003403a80390522000c006804d00720e4c10380930012068c2b48237102a355411e802d103100e600a8817033600ac1038393035200ec40883150db61aec15788190106016c4f8402b80d200540d483651a2a057a006c0151252204c00180a1001a00ac00a8038805700340cd80150fbe0494254803d102e22ec4ce857b131e109c25e8316802f07040348015035208dc0d1816100b22fc40ee400d809a000c006801700d2028403e8100802f02840d1834b07ae002400b8367029500260d183d7069608dc023820f002a00241b4849b08a207740bd80df01c603641c78de70366185c03f4017801e092c24d826f02f5003602681c1001a0c5400b400d8006013403480a1002a023c006819b011600ac1b382811c6e064c1c3845907ea35d42af834b100202b437b400d80d20da400681dd0342139c09d402b8006013400a808f033606a40558331001e03a40c58179019600ac3478547152102ae05087f6811f07040cd8069002a06a411b827d0346069c0d081610ad20d2c21382051b7e2fc424d81dd090a133c27284f5108a20bc36d824680f7161c66b404d809a005440f81f1102501d603a806503a90136026800300f6207c00a88170b0e223c4088aff148901ee001804d011e01ec00a8817103e017c00182070726043c00a841b068a08d4380893b19ee02bc0988b9b06ce003c2a2810306a205941c0861704ad023e03d8815009a000c08787f7079a2b1c2dc407b809a000c03d881f0336023c00a88170156017e2bc810f0fee081c1c98cd716c2039c43288110cc6345402f40ab840e0e4c20d8235127633dc1b3800f01d2016c081809f84961242026c015005e013440f408f83520cfc10e404d809a005440b85870006023c3ef81ed002a049440b898f1b82053440c859f022235f4478404d8006013405088150fee2b1c00a88170102026e1b2855f0cae16d412c849b000e12fa026c003011602840cd846b0fbe1fdc008804d01032e74408404d8abe020412c40118af225ac54686e30982201c02680108103061c04084be811f028401c4083833606a440c8e0514a638dc331800f0a4e1c0a040c0e90496029a038c0f5083501ae3e48e270b6203f202cc55d0819011e03486fb00d200540d481a7095e05fa018c189058d008e0e28598800700540018632803703ec21380118af227a451e4003901e000c0088015102e0c5401d857b04fa006c3fb833101da2d3401188150986309c1bb85c280471fdc00a881716ae06a40cd80311032280c4c78271084e008c6548b4b02f100c60cd80690352294c0188663047100ee0348d85002d006e00a8817062a06d404d8141002e15ec13187df1c8e006c40a84c30076170a00dc397051a005440b8069080606a423581c90432006c0328a03131e109c073815702ca03bc040812b001d005e03481d9031d0046407801700060042013c051014d004600a8817103e1fdc2bc8011158e1b445468a3d19ae33cc260869b0f6a011c27a4011903e005440b87f70af22d5c20180110da220644c78a0304e2008c0138815143a10a43d987b5160e1f3c3b68c270cee023c5de830f022e2f22013c015102e15e4501898f00461344368846b04a2009c6658913098229e43da804d8f420342013c015102e1fdc2bc898f08d601345ab82710da2009c3318059176e16844e74059811e09844b3832907a6234c39c878e804f005440b87f7131e11ac026819b16ae09c40d4861f0c42116401389d318fa25e4395875512850136171835b0599004600a88170af200440268814804f1fdc5ab825b0baa009c5cc4011802a205c2bc87f716ae065c0c9825b0022009c4df8070804f08443e4881106b2259c4c0837f0aaa030c3fa8c6680231f2440886d512ce2ed45c18010802f203c001808b002e01645ab809b036a100c0d4881f00d6020c40c857916c211ac6ac83d11406263c138842701ce28f434e809f01561f7c1cb820700ca106c0b2834f167e0ed4322822d004d02ae5e889a1023a0b8c508826706fd027e04a80a7017203bc24a8a5c81370cfc06b4059903e20642bc8a03131e109c07381fb044e1aac0c38a3d0daa20444ea840914ba0edc4b487c10ede01643ef4083903e01ac2bc8bd71c56))) (q (q (ReplayFast.packedGroup 6 0x1fdc016803913b5004600980070056004400ac31500d2005402786f68023004400186bd0cd6153c235838b102e203c28c85410af61d9c5a681bf07f21cb43d5845d157e273a008c033002100e6001866b007100ce001839700ca00a410388f90c2a0c7c44e402b8026001c0248543068600cc18a801580d204ec37a40138fbe0054003801300460c540f6852b0b3e3ab200ac7df000e004c0118049062a00ec28c801516aa14ac2cf80030cc601a46e085690de6031c089823915aa32c404c8ad3138a1fda00ac03b000e004c01184030a320124407802b16ce090c073894110de005201dc0070026008c0f6881909ba053c126853d18d5008e18a803a8027004c00186c30cd6153c40c85a7041624945f088310616072c36b89ce8027146400987df00a2008c00381a30ad2011c01f87f68047008c028c0030cd6014401c87f680a3000c361866b0a9e001c058881116222b0c4a389ce80730334013c3310d19008e0038069046e068c1a583d7007a05840118003046e121c0078367025a0eac164402380d23842009c023000619ac00380690fbe205c4078011033a2c940148811004e004c0be813b07ae025424d87bd011a052405b80ef0b3636fa013c029000e05640d18027069600f2011c007004600cc01a8038808f000c0f68dc10582172a020c569034500e6001866b0fbe20643fb80cd0b4e08e42e481ed0b2900d6024806909ba053c126858b0b2200f424d86b302f600d45f840338022008e0038023071602c4016c003103218244084023848621c40a7400d811a0032003c007103d005e6308002800f005c0038023121e0f441e489db1021008e0038023002e11ac0168033101e000c70f858108060e2c05280391032205c26889ab04e2244c6658857115900e60018265014a26fc2c089010dce0104440837f0d321a6c18785390c1e284428e80a880670a342c086e9047e012401083d100861f246c58033182500b63fb8007005a005a011c81f002e008c2a08143000e00e40238393026a0e245f8805b02d6039c03d8816808f000c35e85810a3211ac3fb880f102e074c66b404180061af44df85810dce240434c880f00060994440837f0c1e08840e5845d07fe1e643d74039800e00b62c08aff0481008e2a084dd02e6008c1c98c0e8047000c12684dd038e00846c581e90085005e40f8017000e008c20189bf00561f7c0018883103220442cf85a706ca12b2011c007002e008c40b87df0b02049425340238052001c2c0801700462bfc01640238fbe000c02481ed1a22206440784bd023a222c0b14017903e1464003846b00460dc400b8039000616043ef88170fee1af407881ed17ee053455081288073005c0118007102e0e4401c87de807f0e4401483490492073409f8cf5001e0da4142403983da03c44df80411021008e0038519002e1f7c40b819d101d005e003853d049a1374073858113961f7a008c0030fee11c44074007800e004400b881f040e050c011803110320b3c02f4031826a15045d88d608047000c2bc86bd028611ac011880f066200e466b827103a5008e2bc87f7072e24cc0314017800e005c00180070482081c1c9801b88360d141438700802f090402187c90fc6051c074805b013d004640f80110006006c1c98017051a081c40b80210a8620340ca84bb08fe05a40b78c6107c2258c03080890365006e00b828d102e010c10380210092150c406824d1826065425d86b107c2126c0b68d6f02ce01841da4017840e005c1b8839303fe00840248543101a304c23f816902de1ac463a81311c5e09fc1c34017840e000c3fb8029072e01940828615063e231c0de80388023081c40b80210092150c406823f03fa0dec25d84e1001b08f408a4007800e0034040881e800f001c00680170302207c23587df00221fda00bc007001a005c001880f0fbe00fc3fb4017802e03ac0778096802f004c01484eb0046207c00980290af2005c0488273043e00c42f1849a802f000c2bc80130052203c3ef80170062077c10f83370da2172c2e28301147a33cc66b8a9b0d3a03cc0e78de2802f00a424d8017011a0d1c1a7801b0d560ed2018c051014e12e42888cd6802f000c014849b008e1aac6b7828b1d4e0ed2009cd43028a06246a184990052004c16a800f118e017415687950775004e0c4849900520244139836b076a0d3c75387950779001e00684eb0026157c32b8187093603540034013903e003400b839d002623ec085821f046a106a009c003001a005c1ce880f0fee09940528663002600c41198295006f0c7c20d40138006035401b818700260a241148a08806313ac018818700e2166425b84af05fe02cc11a80da806315e401880e719ad00de100821f0e0200da00bc249004e011c3e48016808f00a400d86af084200f201cce31000500360068816802f000c1248349005223ec00b810a804f092401480c9004d005e1458ea6801b003400b881f008e00e2026c8f50005011e02685d70abe178c24d83e1029e011a026c0490042063426f81f4808f000c12c8cef0f6d00e601c804900421fdc43680470a2a0f8417e849b026e0d942eb4047800621b412688190fbe1af426783310bae33cc5e6825903ce046c29c85a902e2074201cc04910da00e41f082fd093602340374017801a100c00b802b029e09341f082fd035e) (ReplayFast.packedGroup 5 0x1242a1819503fa12ec1f084e1001a126a000c6e10002001c00180090fee071c3848867153e236c40882b7003e16d410d8639047601e41f084cb13d900060008009102600143fb4009800200bc004800b00261f7a005c00f103e001c00484010fbe002c7588811084205f2007c7df00120ae400340098012001c008881f046e1f7c0058019102a003c3fb8bd31a3e014c0d183b70b161daa007c249001d0066003801783e60056020898c801f01240074011800e25ec004400f8052029a004c1db103e1f7c0008003000e076c38e800f001600243fb8b5f18160edc4778b548013000400381f903b61c740078009013a2052007c7df001e0044009c217000d0046001800f0fbe001c0f58c4104ba207c0f783ed1a01003e001866b001e13fc003400f800200bc009800300021f7c0ed881f0d9e19ac1888819000e07e457e8019101e097c014802109ba07a40074007902600060088007002a000418a827d16aa198c00b810f102a1fdc2618026802f004400080230fbe07b418a852b0b3e001c6934001802a009400080030726001c40f88150fee2b1c00b8811137e081c00d4001800e000440f88150fbe130c68840018006001c0128011002a0dc440f88150fbe1fdc02b8121005a130c634845b0136204436a891d000228f402580cf0f4a1e843a1875700e62c8439681e712e6054406180f880030004283897312c22abc0f38d64804b001c00a810f0722207c40a87df098634440c088111b5609241a4841b03be082410f898d11ba05542b48817017a019a00ac011002a000c00880070806207c40a880f098600940a1802b00861fdc1d08ac718d209945ac80310b02172c0f1874b14221d7c4408daf06ba1fa409340318286100c103806b0ad2172c0e185c28057001c40a84c3072e00ac4da89e1040e00da015c02b0b02172c0ef873a8057081c39d402580061af400388150986203c00887df1a2209ac40c802d0056010c3fb8121074231a4025826516b2253c5c6829b004a284c48c402d80061f7c003881509860c94344833719e6198c33283810b3e31542e181e7096500ae0088007102a130c01581870d120d542db402b80060d2412482ff05f201e404288ef07020d541a882c50935004e02687f6801f000c233886d00260f8417e849b007a034c022800e802721b400184dd08ce02f4051800f018a2fc402281391a5200f42b180e48023000c0038c6f1029001e00980070022043c1c9802b062a09f45aa852b005a00c40ad81f680630e4c09a81bb06360e32016c20300a900ae0098011000600b408788170fee00ac01881df040e15ec06685ca805b001c01a802b821e)) (q (ReplayFast.packedGroup 2 0x2411b80210092150c11f816102ea0912001c005000e07cc73c80090006002c002800703e61fdc0e3801510290016004880d000e00140058401089600242a181948017000440f40058002076c40f40018012000440685810362001a000c001000e0cec00283cf13210016000800715ae0cec17980090042) (ReplayFast.packedGroup 0 0x3801d000600140008331119a001a000c0050002001c40f8017102a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479467 : (runProg 6 (evenMask 217) (s2479467,get4 s2479467 0) p2479467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  intro h26 h28 h44 h48 h52 h54 h58 h60 h64 h90 h94 h95 h120 h123 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u56 := (R (R (R Z4030 u26 26) u90 90) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479467 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3991,(R u1 Z5 1),(R u1 Z5 1)⟩,Z787,Z1579,Z2592⟩,⟨Z291,Z958,Z1852,(R (R Z2855 u103 103) u120 120)⟩,⟨Z473,Z1129,Z2145,Z3231⟩,⟨Z628,(R (R Z1366 u28 28) u155 155),(R u48 Z2345 48),Z3525⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4033 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z840 65),(R (R Z1656 u94 94) u95 95),(R Z2642 u123 123)⟩,⟨(R u7 Z339 7),Z1003,(R u37 Z1907 37),(R u57 Z2927 57)⟩,⟨Z509,Z1183,(R (R Z2193 u44 44) u171 171),Z3318⟩,⟨(R Z674 u142 142),Z1447,(R u48 Z2383 48),Z3635⟩⟩,⟨⟨⟨Z156,Z4108,Z156,Z156⟩,Z883,Z1751,(R u101 Z2729 101)⟩,⟨Z387,Z1050,(R u56 (R u48 Z2025 48) 56),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z545 u67 67),Z1203,Z2258,Z3375⟩,⟨(R u7 Z713 7),Z1503,(R u48 Z2450 48),Z3706⟩⟩,⟨⟨Z185,Z922,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2805 u120 120)⟩,⟨(R u65 Z430 65),(R (R Z1098 u54 54) u150 150),(R u121 Z2100 121),Z3158⟩,⟨Z591,(R u57 Z1254 57),(R u101 Z2313 101),Z3430⟩,⟨Z761,Z1556,(R u121 Z2525 121),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4005,(R u65 Z21 65),(R u65 Z21 65)⟩,Z798,Z1614,Z2613⟩,⟨(R Z296 u69 69),(R Z967 u67 67),Z1868,(R (R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨Z484,(R u7 Z1145 7),Z2160,(R (R Z3235 u64 64) u191 191)⟩,⟨Z635,(R (R Z1390 u95 95) u123 123),Z2349,Z3599⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4041,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z851 65),Z1723,Z2676⟩,⟨(R u7 Z343 7),Z1017,(R (R Z1931 u54 54) u166 166),(R u121 Z2933 121)⟩,⟨(R Z519 u3 3),(R u56 Z1189 56),Z2201,Z3323⟩,⟨Z679,Z1451,(R u48 Z2389 48),Z3644⟩⟩,⟨⟨⟨Z160,Z4138,Z160,Z160⟩,Z894,Z1755,(R u101 Z2745 101)⟩,⟨(R u1 Z396 1),Z1056,Z2050,(R u57 Z3013 57)⟩,⟨Z551,Z1219,(R (R Z2274 u112 112) u124 124),Z3385⟩,⟨(R u7 Z720 7),Z1510,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3754⟩⟩,⟨⟨(R Z190 u67 67),Z932,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u56 Z2810 56)⟩,⟨Z441,Z1103,(R Z2112 u97 97),(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z595,(R u121 Z1277 121),Z2329,Z3488⟩,⟨(R u48 Z768 48),Z1560,Z2541,Z3963⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4018 u26 26) u90 90),Z35,Z35⟩,Z811,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2619 u52 52) u179 179)⟩,⟨(R u7 Z314 7),Z973,(R u37 Z1885 37),(R u57 Z2919 57)⟩,⟨Z493,(R u71 Z1158 71),Z2166,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨(R Z646 u69 69),Z1425,Z2372,Z3604⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4057,(R u65 Z67 65),(R u65 Z67 65)⟩,Z859,Z1728,(R (R Z2694 u120 120) u124 124)⟩,⟨(R u71 Z362 71),Z1021,(R u101 Z1937 101),(R u121 Z2944 121)⟩,⟨Z525,(R u56 Z1195 56),Z2214,Z3328⟩,⟨Z687,(R Z1472 u157 157),Z2424,Z3661⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4146,(R Z164 u3 3),(R Z164 u3 3)⟩,Z906,(R Z1760 u97 97),Z2788⟩,⟨(R Z410 u137 137),Z1067,(R u57 Z2067 57),(R u57 Z3110 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1230 u120 120),(R u37 Z2281 37),Z3413⟩,⟨(R Z728 u143 143),Z1520,(R u57 Z2493 57),Z3821⟩⟩,⟨⟨(R Z270 u5 5),(R Z943 u3 3),Z1825,Z2817⟩,⟨Z453,Z1112,Z2126,Z3201⟩,⟨Z599,Z1341,Z2335,Z3496⟩,⟨(R u48 Z773 48),Z1565,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4026 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z821 1),Z1652,Z2630⟩,⟨(R u71 Z330 71),(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1901 101),(R u57 Z2923 57)⟩,⟨Z499,(R u71 Z1171 71),Z2170,(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨Z653,(R (R Z1442 u90 90) u124 124),(R Z2376 u112 112),Z3612⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4064,(R u65 Z71 65),(R u65 Z71 65)⟩,Z871,(R Z1735 u33 33),(R u37 Z2712 37)⟩,⟨(R u71 Z368 71),Z1041,(R u101 Z1941 101),(R u121 Z2980 121)⟩,⟨Z535,Z1199,(R Z2221 u123 123),Z3357⟩,⟨(R Z703 u94 94),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2433 u103 103) u112 112),Z3668⟩⟩,⟨⟨Z181,(R Z916 u90 90),Z1765,Z2799⟩,⟨(R u65 Z422 65),Z1076,(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨Z577,(R u57 Z1248 57),(R Z2299 u173 173),Z3422⟩,⟨(R u71 Z742 71),(R Z1525 u26 26),(R u57 Z2506 57),Z3854⟩⟩,⟨⟨Z287,Z948,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2843⟩,⟨(R Z465 u26 26),(R Z1124 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3208 u94 94) u125 125)⟩,⟨(R Z621 u5 5),(R (R Z1362 u28 28) u155 155),(R u48 Z2341 48),Z3506⟩,⟨(R u48 Z777 48),Z1571,Z2588,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3997,(R u1 Z6 1),(R u1 Z6 1)⟩,Z790,Z1606,Z2593⟩,⟨Z292,Z961,Z1865,(R (R Z2856 u103 103) u120 120)⟩,⟨Z477,(R u7 Z1135 7),Z2148,(R (R Z3232 u64 64) u191 191)⟩,⟨Z629,Z1381,Z2346,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4034,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z843 65),(R Z1657 u95 95),(R Z2644 u123 123)⟩,⟨(R u7 Z340 7),Z1011,(R u37 Z1909 37),(R u57 Z2928 57)⟩,⟨Z512,Z1184,(R (R Z2194 u44 44) u171 171),Z3319⟩,⟨(R Z675 u142 142),Z1448,(R u48 Z2385 48),Z3639⟩⟩,⟨⟨⟨Z157,Z4113,Z157,Z157⟩,(R Z885 u26 26),Z1752,(R u101 Z2732 101)⟩,⟨(R u1 Z389 1),Z1051,(R u56 (R u48 Z2028 48) 56),(R u57 Z3010 57)⟩,⟨Z546,Z1209,Z2264,Z3380⟩,⟨(R u7 Z714 7),Z1504,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3750⟩⟩,⟨⟨Z186,Z924,Z1799,Z2806⟩,⟨(R u65 Z431 65),(R (R Z1099 u54 54) u150 150),(R u121 Z2102 121),(R (R (R (R Z3179 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z592,(R Z1256 u26 26),(R u101 Z2317 101),Z3443⟩,⟨(R u48 Z762 48),Z1557,(R u121 Z2529 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,Z801,Z1620,(R (R Z2615 u52 52) u179 179)⟩,⟨(R Z298 u69 69),(R Z969 u67 67),Z1869,(R (R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨(R Z487 u90 90),(R u7 Z1146 7),Z2161,(R (R Z3236 u64 64) u191 191)⟩,⟨Z637,(R Z1391 u123 123),Z2361,Z3601⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4042,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z853 65),Z1724,Z2677⟩,⟨(R u7 Z344 7),Z1018,(R u101 Z1933 101),(R u121 Z2934 121)⟩,⟨Z520,(R u56 Z1191 56),Z2203,Z3324⟩,⟨Z680,Z1458,(R u48 Z2392 48),Z3645⟩⟩,⟨⟨⟨Z161,Z4141,Z161,Z161⟩,Z897,Z1756,(R Z2748 u125 125)⟩,⟨(R u1 Z398 1),Z1058,(R (R (R Z2058 u103 103) u112 112) u120 120),(R u57 Z3014 57)⟩,⟨Z557,Z1220,(R (R Z2275 u112 112) u124 124),Z3386⟩,⟨(R u7 Z722 7),Z1514,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3756⟩⟩,⟨⟨Z247,Z935,Z1818,(R u56 Z2811 56)⟩,⟨Z444,Z1105,Z2117,Z3195⟩,⟨Z596,(R u121 Z1279 121),(R u48 Z2330 48),Z3489⟩,⟨Z770,Z1562,Z2551,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4019 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z814 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2621⟩,⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z982,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2920 57)⟩,⟨Z494,(R u71 Z1161 71),Z2167,(R (R Z3261 u95 95) u125 125)⟩,⟨(R Z647 u69 69),Z1426,Z2373,Z3606⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4059,(R u65 Z68 65),(R u65 Z68 65)⟩,Z864,Z1729,(R (R Z2698 u120 120) u124 124)⟩,⟨(R u71 Z363 71),Z1022,(R u101 Z1938 101),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨Z526,Z1196,(R Z2217 u123 123),Z3351⟩,⟨(R Z699 u94 94),(R Z1473 u157 157),Z2427,Z3663⟩⟩,⟨⟨⟨Z178,Z4153,Z178,Z178⟩,Z909,(R Z1761 u97 97),Z2796⟩,⟨(R u65 Z415 65),(R Z1070 u69 69),(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1231 u120 120),(R u37 Z2285 37),Z3415⟩,⟨(R u71 Z733 71),(R Z1521 u26 26),(R u57 Z2497 57),Z3823⟩⟩,⟨⟨(R Z272 u5 5),Z944,Z1831,Z2821⟩,⟨Z455,Z1115,Z2135,(R Z3205 u125 125)⟩,⟨Z602,Z1353,Z2336,Z3500⟩,⟨(R u48 Z774 48),Z1566,(R (R (R (R Z2567 u52 52) u54 54) u58 58) u178 178),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4028 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z823 1),(R (R Z1653 u94 94) u95 95),Z2632⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z995 u28 28) u52 52) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2924 57)⟩,⟨Z500,(R u71 Z1174 71),Z2181,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨Z664,(R (R Z1443 u90 90) u124 124),(R Z2377 u112 112),Z3613⟩⟩,⟨⟨⟨Z87,Z4071,Z87,Z87⟩,Z876,(R Z1737 u33 33),(R u37 Z2714 37)⟩,⟨(R u71 Z369 71),(R Z1044 u5 5),Z1957,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z538,(R u56 Z1200 56),(R Z2222 u123 123),Z3359⟩,⟨(R Z704 u94 94),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u48 Z2437 48),Z3670⟩⟩,⟨⟨Z182,Z917,Z1773,(R Z2800 u120 120)⟩,⟨(R u65 Z424 65),Z1077,(R Z2086 u33 33),(R u57 Z3118 57)⟩,⟨Z579,(R u57 Z1250 57),(R u101 Z2304 101),Z3424⟩,⟨(R u71 Z746 71),(R Z1526 u26 26),(R u121 Z2516 121),Z3866⟩⟩,⟨⟨Z288,Z950,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2845⟩,⟨(R Z466 u26 26),(R Z1126 u94 94),(R (R Z2142 u58 58) u170 170),(R (R Z3209 u94 94) u125 125)⟩,⟨(R Z623 u5 5),(R (R Z1363 u28 28) u155 155),(R u48 Z2342 48),Z3517⟩,⟨(R u48 Z778 48),Z1572,Z2589,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3999 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,Z795,Z1608,Z2594⟩,⟨Z293,(R Z964 u67 67),Z1866,(R (R Z2857 u103 103) u120 120)⟩,⟨Z479,(R u7 Z1137 7),Z2154,(R (R Z3233 u64 64) u191 191)⟩,⟨Z631,(R Z1388 u95 95),Z2347,Z3560⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4035,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z845 65),(R Z1658 u94 94),(R Z2645 u123 123)⟩,⟨(R u7 Z341 7),Z1014,(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z514 u3 3),(R u56 Z1186 56),(R (R Z2195 u44 44) u171 171),Z3321⟩,⟨(R Z676 u142 142),Z1449,(R u48 Z2386 48),Z3641⟩⟩,⟨⟨⟨Z158,Z4132,Z158,Z158⟩,(R Z889 u26 26),Z1753,(R u101 Z2736 101)⟩,⟨(R u1 Z392 1),Z1053,(R u48 Z2029 48),(R u57 Z3011 57)⟩,⟨Z547,Z1210,(R (R Z2270 u112 112) u124 124),Z3382⟩,⟨(R u7 Z716 7),Z1508,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3752⟩⟩,⟨⟨Z187,Z926,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u56 Z2807 56)⟩,⟨Z436,(R (R Z1100 u54 54) u150 150),(R u121 Z2106 121),(R (R (R (R Z3180 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z593,(R u121 Z1274 121),(R u101 Z2320 101),Z3446⟩,⟨Z764,Z1558,(R u121 Z2532 121),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z806 u112 112),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2616 u52 52) u179 179)⟩,⟨(R u7 Z304 7),Z970,Z1870,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R Z490 u90 90),(R u7 Z1148 7),Z2164,Z3245⟩,⟨Z641,(R (R Z1392 u95 95) u123 123),Z2362,Z3602⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4053,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z854 65),Z1726,Z2683⟩,⟨(R Z360 u136 136),Z1019,(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨Z522,Z1193,Z2205,Z3325⟩,⟨Z682,(R Z1469 u157 157),(R Z2408 u39 39),Z3647⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4142,(R Z162 u3 3),(R Z162 u3 3)⟩,Z902,Z1758,Z2784⟩,⟨(R u1 Z401 1),Z1060,(R (R (R Z2061 u103 103) u112 112) u120 120),(R u57 Z3015 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1222,Z2276,Z3388⟩,⟨(R u7 Z723 7),Z1515,Z2488,Z3757⟩⟩,⟨⟨Z267,(R Z938 u3 3),Z1819,(R u56 Z2813 56)⟩,⟨Z447,Z1108,Z2122,Z3196⟩,⟨Z597,(R u121 Z1280 121),(R u48 Z2332 48),Z3491⟩,⟨(R u48 Z771 48),Z1563,(R (R (R (R Z2562 u52 52) u54 54) u58 58) u178 178),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4022 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z817 1),Z1650,Z2626⟩,⟨(R u71 Z320 71),(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1891 101),(R u57 Z2921 57)⟩,⟨Z496,(R u71 Z1165 71),Z2168,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨(R Z651 u69 69),Z1428,Z2374,Z3608⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4060,(R u65 Z69 65),(R u65 Z69 65)⟩,Z865,Z1732,(R (R Z2699 u120 120) u124 124)⟩,⟨(R u71 Z365 71),Z1023,(R u101 Z1939 101),(R u121 Z2977 121)⟩,⟨Z529,(R u56 Z1197 56),(R Z2219 u123 123),Z3352⟩,⟨(R Z701 u94 94),Z1490,(R (R Z2430 u103 103) u112 112),Z3665⟩⟩,⟨⟨Z179,(R Z911 u90 90),(R Z1762 u97 97),Z2797⟩,⟨(R u65 Z418 65),(R Z1072 u69 69),(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨Z573,(R Z1234 u120 120),(R u37 Z2287 37),Z3417⟩,⟨(R u71 Z736 71),(R Z1522 u26 26),(R u57 Z2499 57),Z3824⟩⟩,⟨⟨Z284,Z945,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2824⟩,⟨Z458,Z1121,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3206 u94 94) u125 125)⟩,⟨Z609,Z1355,Z2339,Z3501⟩,⟨Z775,Z1568,Z2573,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4029 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z827 1),(R (R Z1654 u94 94) u95 95),Z2633⟩,⟨Z334,(R (R (R Z996 u28 28) u52 52) u148 148),Z1905,(R u57 Z2925 57)⟩,⟨Z503,(R Z1177 u95 95),Z2188,(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨Z668,(R (R Z1444 u90 90) u124 124),(R Z2379 u112 112),Z3632⟩⟩,⟨⟨⟨Z141,Z4077,Z141,Z141⟩,Z877,Z1749,(R u37 Z2716 37)⟩,⟨(R u71 Z370 71),(R Z1046 u5 5),Z2011,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z540 u67 67),(R u56 Z1201 56),Z2251,Z3372⟩,⟨Z705,(R (R Z1498 u94 94) u125 125),(R u48 Z2439 48),Z3701⟩⟩,⟨⟨Z183,Z919,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2801 u120 120)⟩,⟨(R u65 Z427 65),Z1087,(R u121 Z2093 121),(R u57 Z3123 57)⟩,⟨Z583,(R u57 Z1251 57),(R u101 Z2307 101),Z3425⟩,⟨(R u71 Z749 71),Z1554,(R u121 Z2519 121),Z3868⟩⟩,⟨⟨Z289,Z952,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2847⟩,⟨Z467,(R Z1127 u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3211⟩,⟨(R Z625 u5 5),(R (R Z1364 u28 28) u155 155),(R u48 Z2343 48),Z3522⟩,⟨Z779,Z1574,Z2590,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4001,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z796,Z1609,Z2606⟩,⟨(R Z295 u69 69),(R Z966 u67 67),Z1867,(R u56 Z2869 56)⟩,⟨Z481,(R u7 Z1139 7),Z2158,(R (R Z3234 u64 64) u191 191)⟩,⟨Z632,(R (R Z1389 u95 95) u123 123),Z2348,Z3598⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4038,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z849 65),Z1712,(R Z2646 u123 123)⟩,⟨(R u7 Z342 7),Z1016,(R u37 Z1914 37),(R u121 Z2932 121)⟩,⟨(R Z515 u3 3),Z1187,Z2197,Z3322⟩,⟨(R Z678 u142 142),Z1450,(R u48 Z2388 48),Z3642⟩⟩,⟨⟨⟨Z159,Z4135,Z159,Z159⟩,Z891,Z1754,(R u101 Z2742 101)⟩,⟨(R u1 Z395 1),Z1054,(R u56 (R u48 Z2031 48) 56),(R u57 Z3012 57)⟩,⟨Z548,Z1213,(R (R Z2272 u112 112) u124 124),Z3384⟩,⟨(R u7 Z719 7),Z1509,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3753⟩⟩,⟨⟨(R Z189 u67 67),Z928,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u56 Z2808 56)⟩,⟨Z440,(R (R Z1101 u54 54) u150 150),(R u121 Z2109 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z594,(R u121 Z1276 121),(R Z2325 u125 125),Z3469⟩,⟨(R u48 Z765 48),Z1559,(R Z2537 u97 97),(R (R Z3962 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z4017 u26 26) u90 90),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z809 u112 112),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2618 u52 52) u179 179)⟩,⟨(R u7 Z305 7),Z971,(R u37 Z1875 37),(R (R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨(R Z491 u90 90),(R u7 Z1149 7),Z2165,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z644,(R (R Z1393 u95 95) u123 123),Z2365,Z3603⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z856 65),Z1727,Z2689⟩,⟨(R u71 Z361 71),Z1020,(R u101 Z1936 101),(R u121 Z2943 121)⟩,⟨Z523,Z1194,Z2209,Z3327⟩,⟨Z685,(R Z1470 u157 157),Z2420,Z3651⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4145,(R Z163 u3 3),(R Z163 u3 3)⟩,Z903,(R Z1759 u97 97),Z2786⟩,⟨(R u1 Z402 1),Z1064,Z2064,(R u57 Z3106 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1225,(R u37 Z2278 37),Z3390⟩,⟨(R u7 Z725 7),Z1516,(R u57 Z2490 57),Z3820⟩⟩,⟨⟨(R Z269 u5 5),(R Z940 u3 3),Z1822,(R u56 Z2815 56)⟩,⟨Z451,Z1109,Z2124,Z3198⟩,⟨Z598,(R Z1282 u90 90),(R u48 Z2333 48),Z3495⟩,⟨Z772,Z1564,(R (R (R (R Z2563 u52 52) u54 54) u58 58) u178 178),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4025 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z819 1),Z1651,Z2627⟩,⟨(R u71 Z321 71),(R (R Z993 u52 52) u148 148),(R u101 Z1892 101),(R u57 Z2922 57)⟩,⟨Z497,(R u71 Z1167 71),Z2169,Z3294⟩,⟨Z652,Z1437,Z2375,Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4063,(R u65 Z70 65),(R u65 Z70 65)⟩,Z868,(R Z1734 u33 33),Z2700⟩,⟨(R u71 Z367 71),Z1032,(R u101 Z1940 101),(R u121 Z2978 121)⟩,⟨Z531,(R u56 Z1198 56),(R Z2220 u123 123),Z3353⟩,⟨(R Z702 u94 94),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2432 u103 103) u112 112),Z3666⟩⟩,⟨⟨Z180,(R Z912 u90 90),(R Z1763 u97 97),Z2798⟩,⟨(R u65 Z421 65),(R Z1075 u69 69),(R u57 Z2076 57),(R u57 Z3116 57)⟩,⟨Z575,Z1235,(R u37 Z2291 37),Z3420⟩,⟨(R u71 Z740 71),(R Z1523 u26 26),(R u57 Z2503 57),Z3825⟩⟩,⟨⟨Z285,Z947,(R (R Z1840 u44 44) u164 164),(R Z2832 u39 39)⟩,⟨(R Z461 u26 26),(R Z1123 u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3207 u94 94) u125 125)⟩,⟨(R Z620 u5 5),Z1358,(R u48 Z2340 48),Z3505⟩,⟨(R u48 Z776 48),Z1569,Z2579,(R (R Z3981 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4032 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z833 u145 145),(R (R Z1655 u94 94) u95 95),(R Z2641 u123 123)⟩,⟨(R u7 Z335 7),Z997,(R u37 Z1906 37),(R u57 Z2926 57)⟩,⟨Z505,Z1182,(R (R Z2191 u44 44) u171 171),Z3317⟩,⟨Z671,(R (R Z1446 u90 90) u124 124),Z2382,Z3633⟩⟩,⟨⟨⟨Z155,Z4105,Z155,Z155⟩,Z880,Z1750,(R (R Z2722 u54 54) u181 181)⟩,⟨Z386,(R Z1049 u5 5),(R u48 Z2022 48),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z541 u67 67),(R u56 Z1202 56),Z2253,Z3373⟩,⟨(R u7 Z710 7),Z1502,(R u48 Z2444 48),Z3703⟩⟩,⟨⟨Z184,Z921,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2802 u120 120)⟩,⟨(R u65 Z428 65),Z1088,(R u121 Z2096 121),(R u57 Z3124 57)⟩,⟨Z588,(R u57 Z1253 57),(R u101 Z2311 101),Z3427⟩,⟨Z758,Z1555,(R u121 Z2523 121),(R (R Z3942 u26 26) u90 90)⟩⟩,⟨⟨Z290,Z954,Z1848,Z2850⟩,⟨Z470,(R Z1128 u94 94),Z2144,Z3225⟩,⟨Z626,(R (R Z1365 u28 28) u155 155),(R u48 Z2344 48),Z3524⟩,⟨Z785,Z1577,Z2591,Z3990⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479467 ok2479467)
