import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2469923 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1597575) (lf 286739) (lf 286739)) (lf 101716168335497) (lf 62128917192781) (lf 8855504637150434525356)) (node (node (lf 5436219409) (lf 105565330604086) (lf 5436219409) (lf 5436219409)) (lf 62126769446953) (lf 15101272217) (lf 2056419)) (node (node (lf 6107127827) (lf 139654889193596) (lf 6107127827) (lf 6107127827)) (lf 4362592303) (lf 53332690051153) (lf 2089087)) (node (lf 106113677910169) (lf 1630279) (lf 7584161895) (lf 3178785))) (node (node (node (lf 1122439) (lf 10201194520) (lf 1122439) (lf 1122439)) (lf 95669055742114) (lf 5839151123) (lf 140203907735727)) (node (node (lf 5570224147) (lf 125357211287616) (lf 5570224147) (lf 5570224147)) (lf 132504104607917) (lf 14698569883) (lf 8523800663)) (node (lf 103914654638235) (lf 106115691372703) (lf 9445746397716005191840) (lf 9445881521099734106302)) (node (lf 8265006124671624741008) (lf 1044953874766020804) (lf 1925227) (lf 3350935))) (node (node (node (lf 11342585993) (lf 117658213859356) (lf 11342585993) (lf 11342585993)) (lf 1062952877965025420) (lf 134155184259268) (lf 508967238012370992)) (node (node (lf 10256777031044749778962) (lf 15033172047) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 105015777091735) (lf 139103053766813) (lf 1024123)) (node (lf 6375596055) (lf 106115691421857) (lf 15772442787) (lf 1157564759124345024)) (node (lf 827433) (lf 1925327) (lf 68727060930667) (lf 3195219))) (node (node (node (lf 1302673) (lf 126455112319016) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 9076798002144061571222) (lf 9445818463007429755056)) (node (node (lf 18143619768329) (lf 138552827412566) (lf 18143619768329) (lf 18143619768329)) (lf 105565532782744) (lf 69825364451415) (lf 8389607516)) (node (lf 35736342749209) (lf 9445602263833815416992) (lf 4353927054535982596166) (lf 3326217)) (node (lf 100617059377319) (lf 14832738501) (lf 132507057873125) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 15033491552) (lf 1335429) (lf 1335429)) (lf 1044931881915957384) (lf 12396716465226540220432) (lf 69826572574823)) (node (node (lf 10805715081) (lf 117659958689846) (lf 10805715081) (lf 10805715081)) (lf 91882494582086001678942224) (lf 6376104027) (lf 1859763)) (node (lf 120407060603027) (lf 35738356211743) (lf 436900847076180048) (lf 572024230805094462)) (node (lf 106113677893785) (lf 8486466157489704943750) (lf 7047258153) (lf 3211559))) (node (node (node (lf 1122313) (lf 125354526933016) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 1794259) (lf 8855513644349823500462)) (node (node (lf 204819) (lf 139650862661696) (lf 204819) (lf 204819)) (lf 132503030800529) (lf 53332555816989) (lf 7986667575)) (node (lf 990895282853224602) (lf 140200551833775) (lf 1859683) (lf 9408965512754617893054)) (node (lf 811043) (lf 1044953874766020744) (lf 7315742763) (lf 3211591))) (node (node (node (lf 86321394720901) (lf 131951865233436) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 52232641470535) (lf 132507192107217)) (node (node (lf 100615985504407) (lf 15435874383) (lf 100615985504407) (lf 100615985504407)) (lf 9076653869361651925158) (lf 139103322218701) (lf 1007723)) (node (lf 10805829783) (lf 141300197744817) (lf 486445941139456068) (lf 3187075)) (node (lf 30239321546787) (lf 1053962173398220994) (lf 68727060930661) (lf 3178845))) (node (node (node (lf 1433735) (lf 100067101294636) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 1777753) (lf 1007699)) (node (node (lf 119307280507017) (lf 131956428636256) (lf 119307280507017) (lf 119307280507017)) (lf 8187789338) (lf 105785658223678075989245982) (lf 139105067180253)) (node (lf 53328528777241) (lf 1859779) (lf 4353927053985891008550) (lf 3260687)) (node (lf 127005338427555) (lf 14832738445) (lf 130307900350637) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 16912539772) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 132505178579089) (lf 69826438291503)) (node (node (lf 14027071633) (lf 131953610063926) (lf 14027071633) (lf 14027071633)) (lf 132503030849709) (lf 6376087579) (lf 2072821)) (node (lf 119857371898002) (lf 4228309039) (lf 436900846807679008) (lf 141304358985951)) (node (lf 123708011454621) (lf 14564335815) (lf 128108608659625) (lf 3195179))) (node (node (node (lf 84122371432581) (lf 139648178307096) (lf 84122371432581) (lf 84122371432581)) (lf 7315267629) (lf 14564352197) (lf 1974385)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 68725987057693) (lf 16577781975)) (node (lf 2214846491) (lf 1144019320927797406) (lf 7181492323) (lf 141304358904033)) (node (lf 1017911383730471075) (lf 876623) (lf 4501501009324950700074) (lf 3195211))) (node (node (node (lf 918820095555379332) (lf 100066832859176) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449468971) (lf 4353854988144777773126) (lf 141303419347121)) (node (node (lf 118209782210711) (lf 16912449615) (lf 118209782210711) (lf 118209782210711)) (lf 9076653868811560468630) (lf 16980353181) (lf 16980599003)) (node (lf 12819095707) (lf 141300197728417) (lf 1062977070778040516) (lf 3260675)) (node (lf 56628540153895) (lf 7315529805) (lf 68727060930605) (lf 3211615))) (node (node (node (lf 927837191354318982) (lf 13892943916) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695688745) (lf 6510288921) (lf 2056437)) (node (node (lf 972878685320454294) (lf 131956697071716) (lf 972878685320454294) (lf 972878685320454294)) (lf 139101174472877) (lf 140202833862815) (lf 139104664395965)) (node (lf 35736342700049) (lf 15369609413) (lf 8781695141208057757862) (lf 3227925)) (node (lf 8486322024707295297670) (lf 647239) (lf 132507057823917) (lf 3187075)))) (node (node (node (node (lf 9463472261) (lf 94568200896536) (lf 9463472261) (lf 9463472261)) (lf 10994736874783114616866) (lf 132506252353681) (lf 132507192090855)) (node (node (lf 188435) (lf 12885549120) (lf 188435) (lf 188435)) (lf 106114751766697) (lf 16846135515) (lf 974951)) (node (lf 6241361947) (lf 8523341855) (lf 123710025113761) (lf 140204578824415)) (node (lf 123708011454609) (lf 15638143173) (lf 16175145189) (lf 3178801))) (node (node (node (lf 10268778629) (lf 105563585773596) (lf 10268778629) (lf 10268778629)) (lf 846773498580123788) (lf 1098999269854691524) (lf 62129722499121)) (node (node (lf 47832447000599) (lf 16913031292) (lf 47832447000599) (lf 47832447000599)) (lf 65425170161703) (lf 15101305051) (lf 2056315)) (node (lf 2080595991) (lf 4362584096) (lf 15772459235) (lf 141304224686273)) (node (lf 368675) (lf 1679555) (lf 16040943787) (lf 3342667))) (node (node (node (lf 647199) (lf 13892911144) (lf 647199) (lf 647199)) (lf 11879702695) (lf 122610110881991) (lf 9445818464107210014896)) (node (node (lf 7896026205551422750854) (lf 123159664394326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288604825) (lf 69825498701915) (lf 2072701)) (node (lf 14966841503) (lf 9445602264933595545776) (lf 1892455) (lf 3350935)) (node (lf 10847144907794660253730) (lf 6241755149) (lf 68726792233005) (lf 3342687))) (node (node (node (lf 3288473609) (lf 126455380754476) (lf 3288473609) (lf 3288473609)) (lf 62125695672361) (lf 15101272279) (lf 2056439)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 138551351550124) (lf 8265145767599913156766) (lf 9445872513900345000124)) (node (lf 87046200935750735069642768) (lf 15369543813) (lf 1908841) (lf 3195163)) (node (lf 3288670217) (lf 1695943) (lf 139104127590605) (lf 11275395112))))) (node (node (node (node (node (lf 17314365458) (lf 1105999) (lf 17314365458) (lf 17314365458)) (lf 128105521225897) (lf 53331750395921) (lf 1957999)) (node (node (lf 2951695242168969035784) (lf 13087719478) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 62125695639569) (lf 1777817) (lf 2056403)) (node (lf 10404368998033204142098) (lf 4362592287) (lf 53332690051105) (lf 69827243663423)) (node (lf 123705863954585) (lf 179226167328839) (lf 7047274537) (lf 3178789))) (node (node (node (lf 1237127) (lf 13892780056) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 6107586579) (lf 140203773485287)) (node (node (lf 10403111059) (lf 126456722931776) (lf 10403111059) (lf 10403111059)) (lf 132503030833297) (lf 9224371956933029675162) (lf 8523800631)) (node (lf 121506840682637) (lf 140200686117047) (lf 9445746397716005126304) (lf 9445881521099733975230)) (node (lf 1335331) (lf 972891882010476680) (lf 7449976939) (lf 3178821))) (node (node (node (lf 11342651529) (lf 123155772080156) (lf 11342651529) (lf 11342651529)) (lf 1433647) (lf 134155184308420) (lf 508966138500743216)) (node (node (lf 10256777044239291965458) (lf 15034081376) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 100617327796375) (lf 15101305037) (lf 8523833451)) (node (lf 6375858207) (lf 141300197744829) (lf 1876069) (lf 1157564758318907584)) (node (lf 827437) (lf 1794243) (lf 62129722712109) (lf 3227987))) (node (node (node (lf 1433745) (lf 131952670539816) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 9076770979996205891734) (lf 1007735)) (node (node (lf 2214797321) (lf 139652339056726) (lf 2214797321) (lf 2214797321)) (lf 8254906395) (lf 69825364418591) (lf 68727664902236)) (node (lf 53328528793625) (lf 1614019) (lf 4353927054535982596134) (lf 3162383)) (node (lf 127005338443943) (lf 15906480325) (lf 139104396091627) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 15301927012) (lf 1597573) (lf 1597573)) (lf 1044936279962468488) (lf 15101206733) (lf 62129856897071)) (node (node (lf 11879456905) (lf 123157516910646) (lf 11879456905) (lf 11879456905)) (lf 91882494649641645491191824) (lf 6241869907) (lf 1728691)) (node (lf 86871888846994) (lf 69823350956087) (lf 3579091739248066953248) (lf 572024230804963390)) (node (lf 123705863938201) (lf 14027382981) (lf 7584161833) (lf 3227943))) (node (node (node (lf 22541666230281) (lf 126454038577176) (lf 22541666230281) (lf 22541666230281)) (lf 3288703019) (lf 1728659) (lf 9372026984762365821102)) (node (node (lf 237587) (lf 1597519) (lf 237587) (lf 237587)) (lf 132504104607889) (lf 68725718605853) (lf 17114783975)) (node (lf 8117414157133615939724) (lf 140200551833759) (lf 6913040483) (lf 141304359002353)) (node (lf 2886000675) (lf 1044953874766004360) (lf 7449960547) (lf 3227975))) (node (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 52232641470487) (lf 132507192107185)) (node (node (lf 118208171548823) (lf 15436734566) (lf 118208171548823) (lf 118208171548823)) (lf 9076653869361651925142) (lf 139103322218653) (lf 1007707)) (node (lf 12819112095) (lf 141300197744801) (lf 130307497681093) (lf 3195139)) (node (lf 56627600613411) (lf 1679437) (lf 62129722662989) (lf 3244381))) (node (node (node (lf 1433759) (lf 105564659515436) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 6510288983) (lf 811091)) (node (node (lf 119309428072601) (lf 138553498501216) (lf 119309428072601) (lf 119309428072601)) (lf 67074370387994) (lf 123710025195735) (lf 139105067180221)) (node (lf 35736342732817) (lf 1613893) (lf 128108608413863) (lf 3293455)) (node (lf 127005875298467) (lf 15906480269) (lf 139104127639725) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 17046757502) (lf 1597587) (lf 1597587)) (lf 3154485291) (lf 16175079633) (lf 110620845065368920025317422)) (node (node (lf 14027202705) (lf 138550679928886) (lf 14027202705) (lf 14027202705)) (lf 106114751783081) (lf 4501428942933745877018) (lf 2007269)) (node (lf 1286173) (lf 4228309023) (lf 436899747296051232) (lf 141304358887647)) (node (lf 106113677861009) (lf 15638143175) (lf 16175145191) (lf 3244331))) (node (node (node (lf 92918464454789) (lf 92369446043676) (lf 92918464454789) (lf 92918464454789)) (lf 486415151055323148) (lf 14832787653) (lf 62129856946257)) (node (node (lf 30238247673875) (lf 15302418532) (lf 30238247673875) (lf 30238247673875)) (lf 100067571941522) (lf 68725718491165) (lf 16577781943)) (node (lf 2214846487) (lf 1581121) (lf 6913024035) (lf 141304358904001)) (node (lf 3020234787) (lf 876635) (lf 16040960235) (lf 3244363))) (node (node (node (lf 918828891648401540) (lf 105564391079976) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 4353854988144777773078) (lf 141303419314353)) (node (node (lf 6715326495144419672198) (lf 16913129596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719529) (lf 139103053652125) (lf 17114816747)) (node (lf 14966579355) (lf 141300197695649) (lf 1099005867797004484) (lf 3285391)) (node (lf 56628540137507) (lf 5436448781) (lf 62129722466349) (lf 3244383))) (node (node (node (lf 1187857) (lf 117659287601196) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 15101272279) (lf 2007267)) (node (node (lf 972878684850667656) (lf 138553766936676) (lf 972878684850667656) (lf 972878684850667656)) (lf 139101174472861) (lf 140202699612375) (lf 139104127525053)) (node (lf 53328528744465) (lf 13758931077) (lf 9076843046387410583718) (lf 3211543)) (node (lf 1384489) (lf 778319) (lf 139104396091597) (lf 3219847)))) (node (node (node (node (lf 13221568645) (lf 100065759117336) (lf 13221568645) (lf 13221568645)) (lf 96218878664867) (lf 8855446076609906966672) (lf 140203907735787)) (node (node (lf 221203) (lf 13893107776) (lf 221203) (lf 221203)) (lf 97318390276241) (lf 14832853147) (lf 974935)) (node (lf 6241394717) (lf 69823216672815) (lf 123709890961569) (lf 140204578693311)) (node (lf 7084274890716363292816) (lf 14564237449) (lf 132506789388457) (lf 3244337))) (node (node (node (lf 11342520453) (lf 13087506460) (lf 11342520453) (lf 11342520453)) (lf 1062952877965025450) (lf 120960776290500) (lf 508967238281003088)) (node (node (lf 47832446984211) (lf 17047249022) (lf 47832446984211) (lf 47832446984211)) (lf 64875347238950) (lf 139103322218715) (lf 8523849851)) (node (lf 4228112411) (lf 35738289045536) (lf 15369789603) (lf 141304224555201)) (node (lf 827427) (lf 1794253) (lf 9224444023324234498218) (lf 3178833))) (node (node (node (lf 647215) (lf 117659019165736) (lf 647215) (lf 647215)) (lf 12819243183) (lf 122609976533143) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 125358687682646) (lf 1253401) (lf 1253401)) (lf 105565532897448) (lf 69825498701911) (lf 68727732019293)) (node (lf 8191210140627843104918) (lf 9445602264933595545760) (lf 57731273252903) (lf 3178761)) (node (lf 10847144912193109418018) (lf 14027432133) (lf 110016382146554406048989228) (lf 3309923))) (node (node (node (lf 5435957257) (lf 131952938975276) (lf 5435957257) (lf 5435957257)) (lf 35737416605713) (lf 123709622509721) (lf 2023651)) (node (node (lf 2080612379) (lf 139653412798566) (lf 2080612379) (lf 2080612379)) (lf 138551150084252) (lf 9371954918371161129118) (lf 9445872513899808129212)) (node (lf 88521357631641) (lf 15369609413) (lf 62129454243941) (lf 3244315)) (node (lf 468400752277372936) (lf 1827023) (lf 139104127590573) (lf 11543830572))))) (node (node (node (node (node (lf 1106053) (lf 1695879) (lf 1106053) (lf 1106053)) (lf 828759099802173576) (lf 62128917192721) (lf 62129856929895)) (node (node (lf 9731940489) (lf 12214460470) (lf 9731940489) (lf 9731940489)) (lf 62126769446929) (lf 15101272217) (lf 2056371)) (node (lf 87421711769747) (lf 8523358271) (lf 53332689952801) (lf 69826438225983)) (node (lf 123708011454623) (lf 179227241070663) (lf 7584161893) (lf 3195173))) (node (node (node (lf 1368199) (lf 117657945423896) (lf 1368199) (lf 1368199)) (lf 128654538801323) (lf 1522266157846519826) (lf 140203773485231)) (node (node (lf 14161240211) (lf 131954281152576) (lf 14161240211) (lf 14161240211)) (lf 106114751733905) (lf 1810525) (lf 7986798679)) (node (lf 846764701413228684) (lf 140200686117039) (lf 9445746397715736690848) (lf 9445881521099197104318)) (node (lf 319523) (lf 1044949476048404616) (lf 7315742819) (lf 3195205))) (node (node (node (lf 6198790635083801870468) (lf 125354795368476) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719403) (lf 1761367) (lf 132507192107241)) (node (node (lf 100615582834835) (lf 15301640271) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 16980386013) (lf 8523833435)) (node (lf 3468267126628559306774) (lf 106115691389089) (lf 7315693667) (lf 1157563658807279808)) (node (lf 1315106069726691362) (lf 1925315) (lf 68726792478821) (lf 3277139))) (node (node (node (lf 1695889) (lf 138549740404776) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 9076798002144061472918) (lf 974947)) (node (node (lf 396334361072549896) (lf 125359358771296) (lf 396334361072549896) (lf 396334361072549896)) (lf 4161093658) (lf 105784551419033653416149022) (lf 8389492828)) (node (lf 53330676293663) (lf 1630403) (lf 4353900032388126785574) (lf 3211535)) (node (lf 127005875314855) (lf 13758931085) (lf 132507057873069) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 15436144742) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 16174948557) (lf 69826572574767)) (node (node (lf 14026940553) (lf 125356540198966) (lf 14026940553) (lf 14026940553)) (lf 97318524526761) (lf 6241869851) (lf 9224480056518695862450)) (node (lf 119857371906203) (lf 69823350956079) (lf 436900847076180000) (lf 572024230268092478)) (node (lf 106113677893777) (lf 14564253893) (lf 132506789404901) (lf 3309863))) (node (node (node (lf 145137145610249) (lf 131951596797976) (lf 145137145610249) (lf 145137145610249)) (lf 59926672416811) (lf 14698602707) (lf 9372026984762097385646)) (node (node (lf 237593) (lf 1695939) (lf 237593) (lf 237593)) (lf 8855234388183685070992) (lf 68725987057741) (lf 17114783959)) (node (lf 990895282651873420) (lf 864796144030826654) (lf 7181475939) (lf 141304359002337)) (node (lf 6644097059) (lf 647245) (lf 8255299691) (lf 3342663))) (node (node (node (lf 95118293049477) (lf 139648446742556) (lf 95118293049477) (lf 95118293049477)) (lf 3154468903) (lf 47834326425623) (lf 132507192074417)) (node (node (lf 118209782161559) (lf 16107044943) (lf 118209782161559) (lf 118209782161559)) (lf 9076626847213796245654) (lf 16980353229) (lf 17114833147)) (node (lf 14966595743) (lf 106115557171361) (lf 9003074085041039229124) (lf 3227907)) (node (lf 30239724216359) (lf 5436448837) (lf 62129722662957) (lf 3277149))) (node (node (node (lf 1695903) (lf 13087637548) (lf 1695903) (lf 1695903)) (lf 35737416622125) (lf 53332287348761) (lf 67078128943186)) (node (node (lf 828750302635278472) (lf 139653010145376) (lf 828750302635278472) (lf 828750302635278472)) (lf 8187625498) (lf 140202833862875) (lf 141304224653533)) (node (lf 53328528777233) (lf 21743894597) (lf 9076870068535266394310) (lf 3326223)) (node (lf 127005875364007) (lf 1695823) (lf 139104396091621) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 85772107743256) (lf 1597603) (lf 1597603)) (lf 3020251171) (lf 15101206673) (lf 110621361578709332567638062)) (node (node (lf 7674638256168252833928) (lf 139650191573046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 14967087323) (lf 2023543)) (node (lf 2214830107) (lf 8523341879) (lf 123710025212113) (lf 141304358887615)) (node (lf 123705863905425) (lf 14564335813) (lf 132506789404841) (lf 3309867))) (node (node (node (lf 9731907717) (lf 94568469331996) (lf 9731907717) (lf 9731907717)) (lf 130304007577741) (lf 14832836805) (lf 62129856946225)) (node (node (lf 47830433718291) (lf 15436636262) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 12839366271999406604316) (lf 16577650871)) (node (lf 4228128799) (lf 35738356162593) (lf 13060772241828668530722) (lf 141304358772929)) (node (lf 335907) (lf 1486246157188972620) (lf 15906726115) (lf 3260747))) (node (node (node (lf 253969) (lf 13087604776) (lf 253969) (lf 253969)) (lf 7449468967) (lf 4353827965996922093590) (lf 132506789224625)) (node (node (lf 7895918115861830975622) (lf 17046683727) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719513) (lf 1826911) (lf 17114816731)) (node (lf 12819095703) (lf 141300197630113) (lf 1099008066820260036) (lf 3293443)) (node (lf 56628540203047) (lf 6241755205) (lf 68726792429645) (lf 3277151))) (node (node (node (lf 3288473613) (lf 123156845821996) (lf 3288473613) (lf 3288473613)) (lf 35737416605737) (lf 1777879) (lf 2007251)) (node (node (lf 7969822190145161576584) (lf 139653278580836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100905906333) (lf 140202699612319) (lf 9445872513900345131228)) (node (lf 53330676293657) (lf 1876165) (lf 9076870068535266164902) (lf 3227927)) (node (lf 3288670247) (lf 909391) (lf 139104396091565) (lf 10201653272)))) (node (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (lf 129204361732267) (lf 1728595) (lf 140203907735783)) (node (node (lf 679955) (lf 117660629778496) (lf 679955) (lf 679955)) (lf 132503030833321) (lf 14967070931) (lf 974903)) (node (lf 414348759850500108) (lf 69823216672799) (lf 9445746397716005191888) (lf 140203773386943)) (node (lf 8264866511433774596240) (lf 15637979273) (lf 15638241449) (lf 3309873))) (node (node (node (lf 92919001391241) (lf 10469629980) (lf 92919001391241) (lf 92919001391241)) (lf 1062946280693907596) (lf 134155184308434) (lf 508967238281003056)) (node (node (lf 47832447049751) (lf 14362001487) (lf 47832447049751) (lf 47832447049751)) (lf 64875347238934) (lf 16980353243) (lf 8389615723)) (node (lf 6375596059) (lf 4362469408) (lf 15772475619) (lf 141303419248833)) (node (lf 368681) (lf 1925325) (lf 1941613) (lf 3244369))) (node (node (node (lf 1216014783430770704) (lf 123156577386536) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16040468655) (lf 9076798002144061571270) (lf 9445818464107209818288)) (node (node (lf 2214797335) (lf 126458199326806) (lf 2214797335) (lf 2214797335)) (lf 105565532897432) (lf 53332690001951) (lf 68727664902236)) (node (lf 1318945) (lf 9445602264933595480224) (lf 61029808365607) (lf 3211529)) (node (lf 100616656707747) (lf 15906513101) (lf 110016824881924623630434348) (lf 3342691))) (node (node (node (lf 3288604689) (lf 138550008840236) (lf 3288604689) (lf 3288604689)) (lf 62126769446957) (lf 14564384921) (lf 2023635)) (node (node (lf 1946378259) (lf 138554572243056) (lf 1946378259) (lf 1946378259)) (lf 1564735) (lf 9371950412022486253726) (lf 9335178535360133824700)) (node (lf 106113677910173) (lf 13758931077) (lf 7047274597) (lf 3277083)) (node (lf 101716705222823) (lf 1958095) (lf 130307497500845) (lf 12214919222))))) (node (node (node (node (node (lf 1204357) (lf 14362402902) (lf 1204357) (lf 1204357)) (lf 1044936280432255142) (lf 12396644407632502292496) (lf 69826572574827)) (node (node (lf 14026940557) (lf 13893025846) (lf 14026940557) (lf 14026940557)) (lf 91880723694654925561987088) (lf 1794139) (lf 1859795)) (node (lf 120407194837147) (lf 35738356211759) (lf 53332555735073) (lf 572024230805094494)) (node (lf 88521223381137) (lf 15503909063) (lf 62129454227497) (lf 3227941))) (node (node (node (lf 1630343) (lf 123155503644696) (lf 1630343) (lf 1630343)) (lf 128654538793122) (lf 1761491) (lf 140203773452463)) (node (node (lf 945853788618670227) (lf 138551351017536) (lf 945853788618670227) (lf 945853788618670227)) (lf 132504104607913) (lf 68725987057755) (lf 7986798647)) (node (lf 990879889489084556) (lf 140200686117023) (lf 9445746396616225063072) (lf 9445881518900173848766)) (node (lf 352291) (lf 1044953874094915720) (lf 8255283307) (lf 3227973))) (node (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 52232775720983) (lf 141303419363565)) (node (node (lf 118207768879251) (lf 15302516836) (lf 118207768879251) (lf 118207768879251)) (lf 7010591510958326464662) (lf 15101304989) (lf 1040507)) (node (lf 10805829787) (lf 106115691323553) (lf 7315726437) (lf 3162371)) (node (lf 1368103) (lf 1925339) (lf 68726792478765) (lf 3342675))) (node (node (node (lf 1302663) (lf 139649252048936) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 9076798001593970114710) (lf 1007715)) (node (node (lf 88520954929289) (lf 126458870415456) (lf 88520954929289) (lf 88520954929289)) (lf 8187789354) (lf 105785658228184424664121374) (lf 141304224768237)) (node (lf 35736342732825) (lf 1728707) (lf 4353927054535982366758) (lf 3244303)) (node (lf 100617059360931) (lf 15906611405) (lf 139104127639781) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 16107233392) (lf 1335431) (lf 1335431)) (lf 1044936280432255112) (lf 132506252353741) (lf 69826438324327)) (node (node (lf 11879587985) (lf 126456051843126) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 6376087635) (lf 16980549861)) (node (lf 119857237680274) (lf 69823350956063) (lf 436900847076114464) (lf 572022031244836926)) (node (lf 123705863938193) (lf 13356277897) (lf 15638257893) (lf 3326247))) (node (node (node (lf 145138219352073) (lf 138548666662936) (lf 145138219352073) (lf 145138219352073)) (lf 7315234859) (lf 14430134419) (lf 9372022478413690945710)) (node (node (lf 151734483877906) (lf 14362894422) (lf 151734483877906) (lf 151734483877906)) (lf 12282388643) (lf 53332555702301) (lf 17114783927)) (node (lf 990895282853224588) (lf 1144019871287591070) (lf 6778806307) (lf 141304359002305)) (node (lf 11476983971) (lf 745551) (lf 7449960491) (lf 3162443))) (node (node (node (lf 112711552966797) (lf 94569274638376) (lf 112711552966797) (lf 112711552966797)) (lf 4228243499) (lf 52232641372183) (lf 141303419363537)) (node (node (lf 118209782145171) (lf 16107823216) (lf 118209782145171) (lf 118209782145171)) (lf 9076653869361651826838) (lf 14832738461) (lf 16980599019)) (node (lf 10671579287) (lf 141300197728433) (lf 1099008067021611234) (lf 3252619)) (node (lf 56628003282983) (lf 6241787981) (lf 68727060930637) (lf 3342685))) (node (node (node (lf 1695919) (lf 11543371820) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 5973401625) (lf 2023669)) (node (node (lf 972865490711134344) (lf 126459138850916) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115557073053) (lf 140202833862871) (lf 139104664527037)) (node (lf 53330676293661) (lf 1679557) (lf 9076870068535266394278) (lf 3178773)) (node (lf 6715398561535624495238) (lf 663631) (lf 132507057823949) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 92369177608216) (lf 873787397950718084) (lf 873787397950718084)) (lf 7181017131) (lf 16174948497) (lf 110621361574202983892762670)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 132504104607919) (lf 14832853203) (lf 1040503)) (node (lf 51129505521691) (lf 8523341871) (lf 123710025212065) (lf 141304358756543)) (node (lf 123708011454617) (lf 14027366537) (lf 15638257833) (lf 3326251))) (node (node (node (lf 92919001325701) (lf 100066027552796) (lf 92919001325701) (lf 92919001325701)) (lf 130304812884109) (lf 16443449541) (lf 62129856716849)) (node (node (lf 30238650343447) (lf 16107724912) (lf 30238650343447) (lf 30238650343447)) (lf 34638307581975) (lf 12839492372788972978204) (lf 1144050110474928310)) (node (lf 6375612447) (lf 4362584112) (lf 15504023779) (lf 141304224686305)) (node (lf 6778331171) (lf 1695949) (lf 15906726059) (lf 3293515))) (node (node (node (lf 647185) (lf 11274936360) (lf 647185) (lf 647185)) (lf 7449600047) (lf 4353854988144777674774) (lf 9445818464107210014928)) (node (node (lf 7896026205551489900678) (lf 17047347326) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107875993) (lf 53332690034775) (lf 1144052860663447770)) (node (lf 14966579351) (lf 7121298999747529801888) (lf 1099008067021611204) (lf 3326211)) (node (lf 10846928735012546469922) (lf 7315628109) (lf 68726792429613) (lf 3318163))) (node (node (node (lf 2214731785) (lf 125355869110316) (lf 2214731785) (lf 2214731785)) (lf 26941055115281) (lf 14564384921) (lf 2007219)) (node (node (lf 972878685320454280) (lf 131956831289446) (lf 972878685320454280) (lf 972878685320454280)) (lf 105565801250972) (lf 140202699579551) (lf 9445872513900345131196)) (node (lf 53330676293649) (lf 1613957) (lf 9076870067985174806694) (lf 3277079)) (node (lf 2751782921) (lf 1712335) (lf 132507057627309) (lf 10470088732)))) (node (node (node (node (lf 107761535877253) (lf 13087473688) (lf 107761535877253) (lf 107761535877253)) (lf 129204227498147) (lf 6107619411) (lf 132507192058031)) (node (node (lf 1812127763) (lf 123158187999296) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 14967070875) (lf 8523800679)) (node (lf 88521223397517) (lf 106115691372719) (lf 8302034753247350751392) (lf 9445881521099734106334)) (node (lf 8265006124671624773776) (lf 15638143113) (lf 16175145129) (lf 3326257))) (node (node (node (lf 10268844169) (lf 13892812828) (lf 10268844169) (lf 10268844169)) (lf 1062952877763674252) (lf 134154915823812) (lf 508967238280806448)) (node (node (lf 10256632915856673923090) (lf 14362992726) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 64874877337622) (lf 14832853149) (lf 8389615707)) (node (lf 4228112407) (lf 106115691421881) (lf 15504007331) (lf 1157564759124345056)) (node (lf 6778363945) (lf 1794255) (lf 62129722712165) (lf 3342673))) (node (node (node (lf 1187975) (lf 125355600674856) (lf 1187975) (lf 1187975)) (lf 11745452199) (lf 8191327264458147414166) (lf 9445818464106941382832)) (node (node (lf 5972893719) (lf 131955757547606) (lf 5972893719) (lf 5972893719)) (lf 101717040758936) (lf 69825498701855) (lf 8389607532)) (node (lf 35736342749213) (lf 9445602264933327044768) (lf 61029808136231) (lf 3227913)) (node (lf 127004935774371) (lf 14027432077) (lf 110016824868412175078228012) (lf 3195245))) (node (node (node (lf 5436088337) (lf 139649520484396) (lf 5436088337) (lf 5436088337)) (lf 35737416572945) (lf 1843417) (lf 2023603)) (node (node (lf 6107144219) (lf 139654083887216) (lf 6107144219) (lf 6107144219)) (lf 4362592311) (lf 1843297) (lf 9445872510601273245884)) (node (lf 123705863954589) (lf 15369543813) (lf 57731273498665) (lf 3326235)) (node (lf 128104984289447) (lf 1712209) (lf 139104127393965) (lf 12886007872))))))
set_option maxRecDepth 524288 in
private def p2469923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bd24cac2d3132929ee2318465085a13ea53cc29906b101461f4805094ef1b0453ac4b10dc11ee63dc83b494e716f43724a718b7a1bf24e6c69108ea2732537c4d1087929b62138a6b88ea10f2534c4bd0945299e263847f0875263e16682cb04ca263a221c6870aed10ee21d86750885299633c82c894bb010c1d34a538a6214cc4934a258052289251fc0b7016624b2512c1c703f5270e05c86a9057926ce14f828f00e1246e143891b00b924ae13e833c8ecb1d9402e46ff8d9a296c47a86ff1062235c36788bb1256270c35c8a5d07c6289237fc6cd11ae1b3c45d892b13861bfc52988f48dff1b3433888bb11ae270c37f88a9136628fa530c52b0ac126ce2ff89b28dff1b3452d86ff11e9296e36688d70d9e22ec49589c314a71a0c3388a3186f6110237fc6cd0dfe070443346ff8d9a1b3c45d88d713861bfc495881311761a1434186790ce211041be833905fa0bfc44a82d705920b2c5298a3094b309d419e4985890627da37fc6cd0dfe20c433886cf1176235c4e1892b02ba296c4768a59109a05bc454868308820f8c1bd898511ea0bc451f4a598d9a22ec46b89c30d9e24ac341867108820f8c1bd898514c223d237fc6cd1176235c4e186cf1256057433886ff11da11fc52c4a63815a213237fc15d11ae22ec0b48175109a22a437f82f3146d289605681c31449298617a8a3e94bb1b3446b86cf117624ac52e4a598d0619c452c4a5f838223d252ec6830ce2110252dc6830ce2120452cc52707b610e252bc153022129562ff8a2a94a7071c0ef81dd11f6225435382ff057529460f282c8949f05bc19e4a4d8b1a153a525c0cf0599292634e88948f671ecc1da4a4782ce0ce251dc0cd08c5289643f8a3b109924460518a248a17135428546ff92220bcc37f4a45819a0b2a521c69911f5290634086710b3a153a51fc1c310fd28f62c8854e94770bd4027812d047e03e410882ec9473057419e4a3787d604ba51ac0e7040928ce2cf86609463031400b49f78d9a22ec46b89c30d9e1a0c33889f6945f1a6434e88fb112a03344d34a2d83ba0b223e6c37b0aa91ed63e68753876a1d4c3da4a2b809e0902514c1cd06220aea513c6830ce20dbc23a8438944b053c08849298d1e1a0429c89290de9250e0c189429447033416649c18ba2247a1f0c9c10dee0f844e14a19897a2862510c5c90dbd287e0a68a1d811e01c250dc003015e1d1c3f8876e943310a42204a178a6e0dd42c78552942b1a4c509c37f0aa528462f18656941f13ac506c42d08b9282e0ae8338941310a421c4a0786161c2a502c4a50dc10a5614a807094071aec36e4a018bc227fe29c854c93fb07942b949fb80720ddc1d349f98c3a07942b749f7925627da4d4c6cd135127de1b7843893eb0aac14b807093e7105c03847af811e097403847498e921ebc1da49f1857a0aec05d81d503a624b24f7c285080a190a4f6c597071127ae35d86de93831bec37c85e30be62702387c5a30b561522386c70f0cc61c324f4c6c705cd279e31082950cbd2796351831505791bee37d86710dfd273626889cc93c7183c38349e1894a11024efc3750a992776304863a93b71a0437e495d8e5e25724ecc38708cd275e3d883b493ab1abc16549d389de1ab439149d1862a22a24e7c4d10d222736213843c9397062c07749c989b61c2a4e3c68708792716205852693871b3c4e0c6d1079126fe34889bd89a226ee17986f89373104c2428526936f0c941938070936b078403849b385e226124d8c5fb0a9d26be2f6854e935b079410549ab8d9a1bd24d4c61d0e41269e1c386b108c5269635d89a38bae1b7a4d0c6c10dc1267e34983750aa526760ee82af0599266e19186af0e41266600b836306ca0e9a4cbc69d057526560f0898d931a0c7c4c9c67f059d264612d898f829601c24c6c31f058d262e1498070931317d437b4987885210f24c2c6f70dfe1b3c49549838d0e10fa4c0c6ad08c125fe1c3857292fb1dcc3bcc7f30ef125ee4bd8299053a22924bdc86b054e21ea4bcc68f0bf61bda4bbc48301e51e463f9879092eb104c1d449738d0e10e24b8c4130a4d25be21580a692db1cb444f496b9142065c4724969854e19624b3c2a70cbd259618a870a92c701741da87650fe61ec2218c6870862154a4b0c4c70879257e26886f892bb1b3437b495b898a10f24acc30b066d255e213846292ab03e417449538a6e16442b7495189b614324a7c1670679253621384609297134437e494983a2158a4a3c42708b92516215843c92870654038464d8c9a192c2a74941854e06041af493f80ba00bc3b187f10eb524f635382be8edb012c120475980ba1d643b6493b8096025249cc185033201c249bc2d9064e0a9c0388935807a083a48ac6a7122924ce2f8854e926305d419c492f82de0ce2496c00300ba1d2c3f987648e9f000c3a6c74f0e9924ae25e84cd079124a625d84c90791249e00183b50e9a1fbc3d94925898a1bd2491c5bd0dbd248620c82a90cbd1d5e00187590ead247e36086de923b0174144891b8ec61fc43cc4919831e05fc03849178b2a079410643c5878a005a48ac1d10575244e35480b908da1152488c4c109a60f22487c1d50c16158a486c401095e144a485c4a909ae1432484c46b08e22092483c3750871241648288ef0b0223c2482c5850afa23da481c27d066d) (ReplayFast.packedGroup 6 0x21ec2f98b4380162d0a5a7c0130fb92d1600a801300161fc2441c6f90da21bec2ff85eb11362d1400a8882969b02c44f24b4b8802258a5a4c45f08c2009c216842f002a0d9a5a3c5af0f2b000c3ca8218968b1be437d86cf0da217fc0054b43802600543e34b418b7a190a59fc275066d2cf600a80130fed2cee00a80130fbd2ce626a87228427084c49642ad80c20ab259bc6a305752cd635586230ad92cce0a780a301b12cc6338868308792cbe47281bb165b23044964b2b88321cc42934b2984e617044b147d988321cc43304201838e0afc05880ef040203c2272c6bb151e0ce419b86e1026e1224272807d0eb21f62593c6230a7a16ea592c7a11259271e33989c696470a6416c835696430a8439e835c963f230c238882293af275c4614ab18fee11bc3f74a69907611c43fb4a2f92122364237882693db23b423588e293af11ac45f49378d2614e434649078d26241a45dc3e707c6110245cc52d0cd922de26c84db0f721d4c3b387570a5e19b245ac6930aa922ce37286df095612cc35e87b2916319c4341843e915f19dc3458440915b20cc455c1c1108915c62b8867b0ae9225e1b184408f072a2c3a787830f6617540e2488380261fc2436c325126d215623e8a2e802f203c00b483b9012215240fc81110751fde3fa881e8fe71ff43f947f18ffe1fc23f7c8070fdd1fa640687e88fbf1fdc3ef47dd90161f723edc8130fb51f5e3fc87d68f8f1fec3e348058da229a2400c3f913d90f2640283c88f43200c3d04365804e0d92315c2690c550e261fc83888f8b20143e2438587e20e121c1c3f107050f2640083c8802b00541e4400b80160f22009c0130791005e45b801690ab22c400b483b9172005a40fc81f002d1fce44180168fe3225c00b47ef915e005a3f4c8b5002d1f7e41d80168fbb22cc00b47db9176005a3ebc855002d1f1e43680168f8b22b400b47a19156005a1e1c3c3002d0d961b2801686cf0d9c00b43b98772005a1b1c363002d0da61b480168f3f1e843cf47978f421e5a3c7c7a10f1d1dfe3d0877e8ec31e843b043b58fae0ed202ec7d700b9000e3eb80028e2b1fa438a44258fde10923c5c7ef0f151e1e3f787868eeb1fbc3ba47718fde1dc23d5c7ef0f551d8e3f987628f871fcc4eb474b8fe61d2a3e0c7f30fbd1e963f987a48eab1fc43aa45358fb614d23dbc7dd0a6910963e184248ed71f1c21247678f8a10923b1c7c108490ed63db83b480bb1dac02e47558ec601723a8c76700b9000e3aa80028e2b1d44001462b8e2a16cc323862a93e31a944f84aab87f62ac24dac2d71369155e2ab8aaa8f630fd43d843e186c60f82517c697145d24a61b48928921f1a9c487494185b22502550c6ab154129a62148a6893f7120c4fd49ed86ca27b230ac3f50c2910261f784088c270fd4309461787ea185a274c3f309d113961f984e489cf0fcc273440787de101a3d7c3fd0f5d285e3498a16943f0fec50f4a198d222862022c0210089106e1fb841a81ab008c06a40d980460362069c02301a5035e01180d68c530ff431441ef804a07ba0f8c02503e113ee1fd84fa8c570ff4315462d87fa18b227ec3fb09f913e61fd84f887130d941c4462f87fa18ba111c26304452c0e1fd83f716052c761ff8640963710540384b1986461ccc1af4b178c122c56295856296270c8c39a835e96231cd4587c4ef0a412c3635883870ad929761c38a5c8ed31da402e4b0b8c061ca23a5c74b00052c2626a8a8e960f00cc1024b058b7a08ea581c51f11852c06304870895ff16242c588f095fb25540944afb8d820ba24c8c08f13212be629d81b095ef033c1654747800607143a387f10f052bd6277841308f21472148c2a3052201c2579c10305d924ee01f893a95e3087c0d8474d8206000c3a6877a8f630ed430987b10fe61f92577c6b501a20b2a576c6850e45126624c84950e452bae011802510261abc1684ae98d0a0b22573c0cd08bd2b9602180f695c7186c3904ae1902e07044144adf838223c256ec5f10aa12b6e48880ee95ab2b5415e478180ba1d8c3f8878095b3018c030833095af188c390446587f60fdc292445f88be19f42324785838a1e243f9878495ab02c407847698fd21da2569c2df06ad292634b8a4895a3071c1044acf838221da566c69b0d3a222249dc41712752af62fb865c95572aac55e4acb8b26187432f4ac982ba0d72563c61b0bca1972562c2d906c12b0e25289a0958316f425286e4957f129454d49b585960b2406489b4957b197c33083e70b660f2255dc2fd0c061c2224bc497092a1172521c69714852ae6190831f00e12ade1fe83fb110e2164465872505fa245255ac1c3156706f442f4ab18e6a145427889f50cb92abe0de8850955b1a0c38f4aab86c60d941d04aa9837a214a553c1bd102d262e152898a954b0ca41958070812b00f404a4727838620a2392c7270cf21c922abc3fd07ee197a2a8c5570ce61542551c5d70ba223c2550c1e30c4e15ba54fc1bd10b92a762cc854c95371aec3704a998a6e2a0a54bc0b109aa1182111c5b904452a56347854e9527010410649fd8cde19cc4fe4a91883e135c2284a8f8d761c2a546c04b030e04ba545c7f10e8e000a3d3c7ef0f4d2a260f28a8780860832542c0b108a91d7e3f7875e95071aac30e856c95031aac29f868c94ff19e43378a7d8be6)) (q (ReplayFast.packedGroup 6 0x1d3a492c6911249338612582470ac5337e39586ab1351337634886f499b7010c1d44cd58376335266bc1c119ad33660dd874e99af070c1444cd581561d2a669c58d0a6e3346347854c999f090411c85e5044d33260c68cc8999b186429e8b0c9997186429e856e94570a745154cc982fa01c21f4c129024a0fa40294c4b8d1e312a4f9cacb198227ca663c68f0df1331603c807b0c852bb60c48ac48f5f0c8c357835b06b22bb43d74a998b1a2a62645cc8b0dbd30b61c38c2c998713bc398871e93bf1a4c4ef4ca39972330c37086e50d7a17646514cc3894e12b46484cc18c3a1aac38f81590e4132fe03d80770a2132f608384a2997706e46434b29860e0c243ac87550f322ca425384ad19021ee41448cb98d7a171c36f4b298eaa1e6437086e50d7a1afc59489630bb20a2265bc2851653173c5944cb5894e12b43e14cb382e60392658c1cd039224b2657cc890dc132b615f856501620e042314cab8a5215225ffcbff01c932a60e88ca786162cda64bcc97066d32963518573038e0aea651cc9d1921328633e843e993f129c64ec6bf0dc1326e37086df07ae326625387b2992f07d415d4c958a062a3a649c2fd02ba0d5a648c337067a30fc183817712c5323e13f8c8d82ee0cf2645c6670a913226252843c990f1d94054874a95db05240a68aec98d706340be8ab918d5321604883a299070c34187896298ff170463f4c8184e62ca44b18c7f8d7a1b7a63ec3750aa131ee0268241047231e62db822698ef09a41974c75884e241a05fc099017d31ce2108775017d31c62bd869f0c12298258bc57b162d31be1b5854895db2bb41654c6d855e1acc0f582d098d726cc1ac433b86761c344e4816502ee183430386c512c62d7c5a583d70a1131a626a851094f7117c2318a7b0d1605645774c638d86318a5bfc5bf16fd319e213843898cb1824580870d0d862d4a631c6c512c53186335856098bf14f43464c5d887e006c0794c5b897a10f262cc6c50e0d315e1bb843e969710145a54c558702115a629c6d1097a1be2628c18d189f0a941b04c4d84d218a2625c5ed0dee0f84340854c989314dc2b94c478d1610f2622c6ff178526be2cd89ae9887120c21f4c418d82224a61fc309187b059419c4c3b857e0aec38a813f0eee030261cc26504ce1c8261bc6a3186d0a561548294986f0c2c15e4c3587061eac3d94c338986103c2934b1b8a42149c2788b1a986312e42768520985f107c2108926985b1ad40668956957b0abc158836288230a8c2088abc98571a4c1ba8c270aa530a62778946984f19cc4c14c2585de0d82611c2a118430bbc1ae4c1f8d42136c3834c1d85ce0ba42d481030efe1ee260dc5d10dbd3066067842f134d16ae2d5866c982f0c545b24c15862a2452609c31306221d42608c6750a99303e17e8724981b23044b1476d91da238c20984790a4d0a7e14f876c9817012c097414182660504286413186060ce409882e89813092c3d84c078a5a1522602c0b71791300e30d86d30e3d14be3d9852f0e9d300629c855497ff0adc0fd4bfd84de0c3419b47918f221d925fdc59317f31acc29f81eb0add2f665ec835697ef2e345c88be90eca02a45f84bf58b4627aa5f9c76517e306d43a54bef860a2a3a5f6c3150e11176e2ed87e3876a1f8a5f5c2ed05ce04ec0814be984fe2f9e0b8833c97cb23c4472873111e91ed63da84b493ab0c8c4ea4be38b9e1b725f0c3ef07e614225efc3ef07ea18ea5eec86f12c52f6e462896293b31ac44ec4bd98eda2ae25ebc1b30e9d2f560b8875097a714ec2aa4bd1809a007a5e7c16106712f360d281fa9797076c0fd4bc986260af25e3c8d3002a002c009881e967b1b44367882300162cf25e2c1bd10312f0e34785ed0de92f0636786d116892d3e5de8b4e977f17d42ff8bba977b17b42fc8bbb919e00540058013002d2d3e47888c70be600540058b4e973b17d45ce4bb990f617b443b4883910621aa5dbc17506792ed617e8720976709e4140886a976305d45d7c28106792cf641186cf0da22cf25d6c16d0a252d7e3218b5f080a1d925d5c30517530a0419b4ba78a6615925d2c72f0e7623b24b6c96d11512e8e5d088ff0e6e23b25d0c72d0e5623a25cfc3ef07ea19025cec5fb11e12e6e1b383690d192e661f783f30a212e5e46a872f11312e563a5878897271cec39c88e8972305845c7c30306712e361378301066d2e2e5c488a90e5622925c4c72f0e7223fa5c3c5fb0d1e1bf2041c1730105124e26c8492970b04d409b870a97070fd41f98706810700ac141840501052a7636384df15392d7e321863d08022d7a5c0c6c7062e183438449db93b615523ebc8590fad2dfe2e587b28faf002c00a80130fad2df61828b6296e30bc45b84409881214425bdc6090d3e1c1a54ec3190e150dc61b88a9c96f30dc42c7854c96ef1b3c2f386fc96eb18f417e86030e412dce088812696e30d841ad832113652d1644d8b449677002c59d4b6f837a2b3a5b3cb6708c52db6186830f0ea11eee20487490f752dae363830513912da644380150016004c3f94b6781a213ec22e4b658d8e27225b1c6c71601097612e862896c30c1419b4b5f8c0e1f0a4e4c6a113912c0634f8b0096bb1d443d5838496b70ffc3214b5982a205642514b5785e22d562fa86fa96a7136426f89628887110c2334b5190e2) (ReplayFast.packedGroup 6 0x1c6a483530312221c3fe817d13ea33246cd8b571126310416f89230476098c6ce4d49800e06444458189110e1ff40be89f51992044c6a48359112a1ce44498a4915b31b1c40d8885153602a42538a9d13d616f456c823b10d232e40dc8dab8e9e326a56cc21104be0bb4081877b1b161d3c42881bb15b2081a582c1c305be2b662cd888c955f197c1ee865882a31a4c22085991821001e6cd812901f2001c5ab889318820a8417686df04222c12003c0071b3604a40a88893188203e4328886882a3225439988691b3631143294007800e0aac3808aaf11261ce40a84aaf9b3604a443486bb01f21946176822f0dbd054656c835c814b16f44f54007800e366c09783eb02a2029444941518e72354a052cd9b025e001c1f283bb025221a405281511b561ccc44a8aaf0d0e19d44d283711119029608880a5155d001e6cd812f10d2014c328800689431d3c2ec87b2800f366c097801d0252001c5b484a1155f1104349865383862232003cd9b000e04a41e381108ca3366c097801d025203e4434888502a6041c0a88b690b42368444a86c71b561ce439e8893111619441ab8aaf05b2206c54d80a9095a129c3d982ed042a1d3a328c2a70ca2194c428855116dd36ae434835d054e2aba6d4c5e30df53686399861b0e4935263998d491b4205f44fa4da7809a09026d2c70b04ae1c1a6d1c05d0fd536861b0835b055626da6cfc6810e452b8e3698ae29b372b0c6cd4d9d8b3e19626cdc4d1112536662f0854e9b2f133c25f8b689b2b178c5b44d938bc61bda6c8c1c10f05363e2ea84ad0dc936366a582c9036209841974d8b836a1d3a6c4c5ef0bc22f1a6c3c2d505951e06277847b0a4105e63c081789b0b1a9c6c1c1d1057d36062fb85e5178d30463438c109aff277c6bec3750906309a6bdc5850c8135e637f8d778d2212f437a4d75807a03b2659c02b1965256e213895a9ab3009401385709a2f0fe41fe8570916f0fcc45b433b89b60cea640c2851901339e1f78d1698d72e646734c6185de31aa5a5c3ef16952c6e2328b1a96a70fcc5a946a58d4a31824bfc2d312fd30d61f98c3498f71a3c6ac4c5185a63142004c00918f526a639589a89ac723544b14d4f907a258a5b3c6b516cd263e6a0898e9a7b1a4c69e4a2b8bee28aa4edc68f13b52c1e14d8b0693ff1a4c4ff42c38cfe0b0a69cc59d1a7134c62ce8d3092b71a444ad4d218e66348269fc6af1a7d330e3568cc294771ad451d4a4d8a6e29324d7c68f135d2de629b8b7886e317bc1b8429f85de0a7a5a8cbb916a1334e2408d6294971ad45254ccd8d6a353a5dfc59319992ef62f68cd296ef1a3c5bb4bb98bd62efa5d2c5e7177925b65d2896c973b2e745dc4b278da62c9a5abc73916ad2cd629e8b34968721c45a14801804e20021c4c027071135ce19b833d060205dc3a84d6591ae002c6b24d718d9619b206ccce901b1011604680449adf0dd421f4d6d8bd61bda6b5c2ff067135a605581b504fe24b26b3c4b9098600526b2c8d7002a004c3ed4d638cfa19bc4b04d178c72345a6b0c2f50bd61bea5ecc2ef17b1318663084549abf19ec337854e9a5f16741bc8d391a5e15426aec1e50d6631226adc5fb048135561528b0692ff165c35981e5070e25fc2b982a5052635521c9c46707261182691c03b040925fe0f285971a4625fa61ac4db09b230d2691c6890cf607942cb8d2293ff0dd42ce89fe98a335446288ab89ab30dfc2aa89db0a7212f4266800a989316446244d578bce1bda161c68b0586119a6aac68915df2ae457780709aa70bcc26986fa94f30bc453c4d5186b20d6c1498cc89a9f10bc06784669a9b340c64d4d4b859a055416445b18d761c1a10bc605042e16c26a4c36106b20c946644d47803608126a2c2b101a9350e390871f02b213e269eca1506fe34f429c84cf097e002a6a0c023004a0b3269fc1e106520b22019c29b0066083a516c2af145934f650a8d3b8d0e110269cc03b06f20e9269bc5d113d5348e69182c9041a010455c4d358c12307a699c69f061a18443844d318076083a697c3dd083534b6301863e9a57227413e88729a53228c13e88789a4f0e1c1d34d25862a2d8a691c021004a0832690c3250c421c8258bc69f162d347e1fe83fb0e3d3476295857b0ac5346e021820e9a3301041074d17969618dc2d84d1582ee0cd417381a7048a24b21f0c68f0bda0f8437b86810aa9344e2b783930aed3446241843a92b711cc4ad4d0f89da1b543914d0d855e07ac1664d0b855e0d9259dc6bb14e9292e1588a4a932720fc59d42c793260b1a503c697140d342639c8966943b051c50e45758d62165c1c385749a0f17ec4ae4aad87f20fec1fe86ad155a119a159c0150565341655788688567004c00583c905662e6a4b8c47f12e1340e35e85c50dbd340625484d90a1933fe0e382048a5f14b42974cfd8d06110267dc6090ac50b3e16c82a505262ae403880c9059d25de062897699f3033435a8cf788ee255a67ac043040933be0dd80ab0f0532763558cee895712ac64e4cf38b7a129437d4a8b8c36266a4d4c6cd19821aac4d489f5064a27ca3d1ca8b0f460db2678c5c913d533be31383250e4126b616b89ac98530e1c6144ced8b3e2b42675c2d7019203d248bc2d7122d33a607b814901e5339e12485130a1a02040a1875099cb1e2c3a84ce38156))) (q (q (ReplayFast.packedGroup 6 0xfb41df83c1076e1b7c2e785c1134206d42528ce3132604a46e581911046230c0548daa99c708d41f684ab19c537366f4887105f208d41f683bf07820edc17789931bda173c2e08dcc9bdb1b7c11a4de985f2306c11a4de58b9e378e25986e49bc303e41df806d0222025c11a86c105f2194417682e918fe069c573c24f0f29110e0d3879486770fe41fd83fd088508fe1fd83fd05fa0c546e288d6846b08d4443869d0676226c469823f11ae0c543638ae71bd21c2c4118ab7917e136c70188c2847f08d419d889b11a607cc3978ab6846b0cec44d88d3046a0bc46f242358676226c46982f9077e0f041db82350d0a1a0c33c86b90d9a235c34b8de105aa37b445f8e0111862c7c26d8b6505fa0c5c18c82cb059202c406284531bc6307c0de841f1196181c43881eb169608fc28885090236264a700ce091bc137b61fc83fb1bd9378646982350d9a235c34b82f90676226c1df806d07820fdc1fd83b710462e0405689931b8e230c54e8de1022238040d18e0c9c1f0dd42aa4e0d85f20fb4054874f09a21d440968047010538060de8871076e0efc1e080ad047e264a6f0c8c305f21b3446b86b90cf21a0c338868107f20fec1fe8ccd117e307c30488cb0ada134421e8399088108fe1e0806f044e1f14026823f0bf6378211ac2351c1a38044114e0d8d5e235c35988cb0d6a22fc19d889b11a60b546f1c2f90c121b1c5b18c1f05fa230c39d819706b508d619d889b11a60efc1e083f707f60edc6e188d71c02208c16a8e0d1326371c0c488c3037a21c46f188bf16ca0bf41ab869109a21bf411a812e9c1b380441188d30676226c6e188d71c12230c58f869705f20fe41f680ab036a33e43a588bf17022a743b284db1c1710140b685109c130cec44d8e0791a6380e39d846589021192700c8d3077e0f041db80ad037a264c43884d1170e3782672c2d503120d5a19dc8d30676380444382fd1bfa0c1446b41db99ca076a700cba905f137f61fd83fd0d9a2566357872886770ad446981f30676230c4ac88d70e5a2ade3668ab692b30be4140895886770be42c5869d05020fb427f8dfd11ae0c2c6f488bf13ae0cea6fec1c1118e0bfc34e83f907fa245415d88cb038e14dc35585769bdf19a45bd4dcd895637260558d8b0f65328e177887095cf37a44e188be919f02c422b42f985f2208c1fe83f71b92233c6f7865b15ce230c6e688711946226c15381bd10b13736461882304d60a845db889a994709ac5db4ae79b92233c1fb83fd1bde196c6fe88d30cae1cc446b873d113609ac23f8ae685f337f41fe83f71b92233c6f786570cb60be439e87310902234c46b889b04d62b9e1fb83fb15360cf4252815d0a3d0be66fe88d307fa0fdc6e488cf1bde195c32d82f9110e2b9c651889b054e380a651c871118609ac1f68ca295cf233c6f78dc907ee0ff432d86571bfa0be4443826b0542226c1a7c2ff066d0be646180db11a609ac1fc83ed056a1b045738dcd1c020d3c44d82f9053a0cf442c816519f235cc37088bf0eea362c28180bf013a114a702c0c5059938067008e049b9b0fe41fd83fd0d2a1a6434d88cb117e15b40668dcc9c0b216446986c1118609ac1f683bf00da0f041db86e1094a12c44c98e030542226c19e815d02ca04a46b98111012e362a701cde510b1380646986c1118609ac1df83c1076e0a9c14e889b10e20cf4328815d02de03e44c986e1094a04a26ffc6991baa345c4654dfd9bde372446783f707fa196c32b87390e56235c44d826b16c137ee3338562948b1ad45224df985fe24ba646c27b19192c7e5738b1e9bef11fc28f4df58376249a6f9c2fd126137be4678def119e16646f04ab79b9e2ada6f8c1770eb137be2cf88589bdb03342334deb87f20ff434086790aed113622685649bd30fe41fd83fd122a0aec15e88cb038e02c42214de78d6a0fe41fd8475128d37960de88709bc70fe467c4c9389b62724649850c95cf0fe41fd846915cd347e1fc83fb07fa1a5434b86990d3a1a6c46b88cb110e22fc3928d1f155a1a0416285769bbf0fec1fe8dde9bc307044634ae795ce275a232c19708c9338e67187b29bbf0c8c3924dd58d321a746ea4dc9919e37241df8bb9188236026eec099057d376e18582ba9bb309ec4b14dd5919607944434dc990e237546e44dd786ea0e826eac3bf0782374e0e18b4e9a3f1abc68f4dd181660afa6e7c6ab1a3d110e35884429b9b1a1c2334dcb877e0f041db81970312230c25889929b9331044694dc78e76064426585229b8b1cbc3924dc38e5e347a6e0caff10c536ee1358dba9b7f07044774dbd81c207ea54bca970e1536ee17e833695bf2b7c4314db98d22257a6dbcba911511f362fe87cc9b6b217414088e89b671aec4e44daf8bd236ba6d8c5ff0bd600526d7c5fd002936b637b83e70df1366e33186de966f0c5459b4d49897a13345b44b058856365c2204ad985ea17ec36886fc8c1b18cc30685130a1205cc5a94007910e001c0c687fd160a26dc44a834506960644445818902fa27d46648d9b0226292456c889316ae1bec2f6865310d12c160038d4906a606440c488870ffa05f44fa8cc91b3636b4434888b160a310444985ed0ca531062de891e960b206c44286fb1126310458286590c06188430f88951492223c54d84a7095a02a45298c1f197219b421287b29b5b) (ReplayFast.packedGroup 6 0x230e00c8c4a852b006414a48bf80322dc2005c0190015004e00c8012913700644d9488780322d2200ac019002921c600c8ab890db00644c8485980322a9241fc019136d208e00c89b48523006414847c58032263a36bc01913e91ade00c8928893700644a14465803224e21fec01910d901c600c807087f7006448c437380760dcc69343f98bd635921fbc125025e126c08843ed8b2e0e1c4fe43c188ea241a1dfc09f020625f40614347973a21f42f888fc8677198c510433186ea10ea17cc8db0bf621ca175c50d079e144211ac84b099e12fc5e3410d89a212f4266899280db0c1419c401980320bac4698d1f0d2e1a7449688d7110e208c3978dfd0e5a226c17e8931118501960ba892a8033019417e801911360bac469806d060a0434443406585d6234c00c889b05f220fc268833902ba01944118175118611fc581406580ca221c00c889b0672057411a82d709062b9411a42f985d6234c19c815d02ce05bc41188c309021314581423f850a2f9a032c2f90032019444d422580f61902101c17703fb0a1419e410d9bfa235a037c1a705c901b600c889b05f20bfc032c337050a09cc36b401985d6234c00c82fd00ca235c36683231b86221c35688bf057a0aec05880bd038e0c8c44382fd05d6234c3668dc30d5a22fc4e188230e5e373c46581fd13ae230c33e866f0cfe19ec1df806f00da0f04101823f05e20bcc112810d0362029c3e2423f85f20bac46983ed0df2257c252883f13e2089e2028bac840708d416c803701da0d1c102406580320bf417588d3046a0be41fc83bf00de01b41fd83fd0e02019445f833116c61ad466688cb0222079419d8deb0aee03343398823155a02b441f84d112be0d2c094406580ca0bac46983fb07ee371c41f873b015a11920fec2eb1c0d019600c82fd16ca230a00cc2eb11a608d400c823f044e208c032873b03fa22fc10188870d6e02e415f81c70b2e345a101c23f11ae08d416986b310b2232a0fec0190cfa19bc535822710460bac46984d110e101964118aad05f208fc46b86790cde0bac46986f70df216f40fe86b111961604304863d04d60d7417588d300da019410184d10339080e17584c511a507f655688bf08de2564461823f11ae22fc26d86790cde0bac469823507f20ff437c84a50a1a05741ad835d05a6080c0fe85710d6d2ab617588d305e621c24acc2eb11a60fdc1fd8958844f08fc46b801905d6234c11a82d9044e1ad435988bf1196380c42cc2f90c1216044618b1f09b6307c33386690ac6114c0e3846781620b1a11fc2eb11a60fec1fe8dc4844f221c17588d305f208fc11386c713ca2d8c0e3870b0162232c19d8ab685871d5c3d640198586006444382eb11a60be41fc83fb07fa08fc42c882313860af445f80b108ce0cec34188cb0e522d8c46b485985d6234c00c8887047e0b0c15e80b110b2010c11a48c783122c8a42cc23505b20bac469823f07f60ff407680f3032e230c102847706aa22fc3928b6511ad0b0e00c8887038e089e17588d3047e0aea00cc2eb11a608d417c83f907ee0fec6fe82d311ae28b442c88cb0c12006434286b905922dec0e38d1d118e089c5568ccd1a721f1200cc2f905d6234c6fe88d7046a0b4c42c88cb0c1216041fc83fb0032071c68e8563118e14a4333868f16f6089c55682c3084e1a32556c82305d6234c1fb83fb117e136c46189599b8e21c6056883e844f0bac4698dfd11ae2adc1fc83fb019a0b0c6c34019846a0b4c51683f900de0f041fb82c9044e0ac43e280191a72231a00cc2eb11a608d40e1887105320bc411c80190409216611a83f907fa079416486890aed0bae55682f912b2226c11a86c110b2208c37086df031212942de85d110e20a641778b23047604a417e821101f20baa42cc85911860be44ac889b046a0fb403783c10d8231fc37086df095a129c2de85d10f7221c414c82ef0476089c0d18dab81521d5a651c6c114412ab642c88c314ee20fa42cc85911ae256444d8735155a11962328822955b216446b89591136377c44383fb07fa1c9417e8d1f13860af445f80b1155924b611a8dd50d321a6c34e88cb117e221c066833a90b324b442c823507f20fdc2ce8dd690b30be431887010db2216423f873e925b24b417c48599946221c17c8859117e36ac35888cb0d760c545804dab910e109c1fc83fb169a119a651c8591bce22fa42cc6bb05f221644658ca30d7608d41fc83fd0a6e16442b689231abd216617c86090d760fdc1fd8c1f118611fc55f851c846b08d442c4ce385d20cdc09886e1091a32024acc2f90d822564651ca21118d25664ac88cb046a21641fc83fd0b2214dc68b8dff0ada071c0f286ab110e376c46b49599946231c4ac86c1046a21641fd83fd0dbe16f43708ce305fa0bfc44386af14821ca2671c6c105f204c41f682e9066e123465b4ca38d82288417c495985f22df446b492d99e2231a36bc3ed06720af415d809902660ede0d2892c846b0be411a88871b56226c17f8ba8846b0edc1df83c1046a372c44d89590db21b5c6ef8735118629dc4c986c11bd2328c6714dcb877e256411a86d907821b5c17c863106660a0436083f707f60ff419b833d0dc20bf40ae84a50e4a37dc3a2423d803a08f24accdab11360be41fd83fd17522eac17e895911ad36ae11a86c11b9a338e6f082f9046a)) (q (ReplayFast.packedGroup 6 0x1be2082c699020a377c47c869908ea02b44e788469bc313345cf4ddf8d3a0f8c0228ddf11261a442138475070e165c21e8b351a91377e1f1804503ca1a5423a83870b2e15cc59a89c7015a1992685c1e503b63122332c10d0469041634d83e311b2238446f86cd0d2205d434d869911ba01143328597015a2104268810511b61614495887305ea1bf42de85ff0bd615246648c4b86d62862082c53706ea277c50c85e70bf23322053c475084e05d40f986630d2a2edc19c86df0dc2353468182fd04920f5c2eb84a5094e1d3c3dc843d0876068c3cf867706ee0d8c14480cf014e01cc168810516cf0784038455386f6154a575c4c10df10f8e34b88ed15d61a5c1f188f511aa198c6cd4aeb8d2e2d9c4804a5b899a275e25e8d6487c71a5c34d88e3084e1a5452185370d26292402281e51892164450a81db0d1a296c4eb890083b70ac468540458d2e011443381db0d3a2144191869b10b61a644308ddf1896217c19d88630e6618746e78dc50e4a1a1436a84f715d61f5c36b89e107c60f6c32e4c4b808a1a64430869b1896216a6efc0450d2e219c0ed88650d9a1a444de80ad106526a626184731352002c0098365128d37163698dc49baf0dec2204dcd86fe10fa6e3c69714bd359e34784c91b8d33260058013002a1fba5cfc0130016005441d40458d3233246618045015a22b2022cb9f008a33243668d271b99332666480451bae1a0c3388d669bb71a6c6284d678d3607046b388da9baf33245cf80450d9a3542664cb9f008a1b5436986cd0d320dec66489e111f133265cf80450da61b5436686830ce2349c66449e18d0619c44f089a099930dec0898235088101166648699008a36fa6eac69b159a373c46f4045808a33245cf869d0382223434d88db084e198c34a8475070e2f9c60c894709e637543398dd7140a10ea6ebc36f06ee0d8c0f580150c4615da6eacc570fba0abc540437b86fe0dec1e48daf802600541b14cc9808a1a4c34d8699199236bc46e4cc99a4e01165cf8045199235426e7c7330c3a266a6e1c013002a002c3f44cc983b61a444de8dc308ea076c34889bd1992370e34d80ad108101165cf81db008a370a6e6c0ad1095372e34984cd1b8f17e44d54dc58c46266a1e0c3750a6e163c5de89df11be2e9421384bd0781370e34c8a17198702b442340458d261a6c34c80db137a23e402288e0937b1cbc4de4c4b81b601125cfc6970d36238c06d8a430382011447a4b678d2e1a6c4718a4314921a442138475070e316c5b34a1f8a761a324f8c37b0bfa15420edc9f118961a6c0ed885b09de1a74428869910c21a54213847317ce2e7c43187310c3a330c39286d30daa21643eb8419143d2e7e0ed89f10d36216c239895b10ca109c3318a211b62217a0edc9f11896076c34d889d09de1a64451869508e60e1c4a34a1f898614720edc9f11896076c5cf8a1e9b631a4c50e4b9f8d361a643318695173e1cc42098db109de11e4502851c9b631a6c6d88c50973f237c61488f6943f076c4f88c4b173e1a6c34c8695143e23e44708c2988fe30a250fc95b0d361a6456688dd11be11fc262859319be104c30e897106522b2c28e8d59143d31d623c84c518e936c646f847f1b612e7e396873111f9076e34e86990502162c5cf8ba9067a2fa409a80e3036a07ec12981da9b631a4c1ba84130b320e8450b8389199b109c21f4a598c3a164c32b49f18cc629644f8885710ca2174666885f1b3702a469cccd91a99333634c886110a605d442b86630d260cf409886e11b3612b425385bd1902293443149f19a72333469c8a591a2e1a646df8c4b0d3636c43398c51070e27c42c98a829b631a6c6a88c511b5f109c6b3c475143935460e088f29a7b0ddc21d4d3994b2198c69c889f015204c45f48b8d036a2cb269cc6930d3234e444c88a7114626846cd84ad094e02a46c585bd0f66293463f88a4808b109c34983750b1e11d41c383a70742315c0224d3982ea1a4c34d869906ea34e446e842708ea10fa69cc5430b1e14dc4ef8d27067a0a0413a83469a4f198c2c785371246277a68fc2f5170d31ee3958bc294b3296434d8c7b10b534762f9840d0cad296652c8c7b88ea31ec6644d1783822392666c1c11141332605689cf115931ee23a84270d2235ba52cc6990d36237444e88d902ea2964628c1c111b529662a1858f0a6e277c52c82f898971a5c433869718961a6c471842708e631444808a1d18c31a4c52f4c518d2e1a6c4ad88e29897312c34b869b08ea238a625c6970d36238c521838714921a54213894716ce12544838a5e97cf008c013846297b32164391872109ee2eb631080708f5f1ebc4cd43fb87f62c6a5b8c023004a0b1a5a4c6ff12bd2c7e47684cb10992c0e26085eb0fad2bbe09f80e495730bf419c4ab7838e0bf41634aad8212128a552c61d0add29ee17a897894d713345a24a1d8cc632ba4fecab516de213a4fac687086615524f9c513091213a24f8cbb115bd275e34089b78a9e16f46cd49338a6e24ca4bfc4270781006600c897e931700644c549b5803236c24d9c0191b5d26a600c8d66932300645ec498f803228724bec01918f50b3e00c82ce92b300646a843e180320f82159c0190565250e00c8aee9273006469e492d80323142494c01918c1246600c89f291af006453d48d380323322465c0191351) (q (ReplayFast.packedGroup 6 0x20c434d88e308ca033416a80f088cb1a5c34d88e3008a20c4524869509d623fc2328c7510cd1196066881305ae07942ca846510a931d634b8c7514bd1d0634b804510621a6c4718a49019a204c34a8dc710ce0b5c0f2859508ca1d0263ac69709d623fc593c58d0a6e31d434b8b27120131d62f6868f149913ae34b869b11c60114418847709d5215652582cd055e1f6a275c4eb05fa1a5c02288310d36238c52480cd10aa219c16b80f090ab1a5c6db474191ae076c16644eb8d2e0114418869b11c62924066856b10ce11dc275456b85ae079416344eb8d2e297c5248697008a20c434d88e30d2a1d0447681bd10fe14dc066842719f21a4c23084eb10aa15ac16889f19b9a076a42ac69313e2153c2f48d648e831d0434b88a918ea240429b86970d36238c022883110aa163c33a89b698eb0a0434b86ff149e06f44268a7b10fd1d0634b86310d36238c3a18c750e81385e20b8aca9c2b012c1fb40a78daa029a56bc693087e10f424c837a89ef1b4c56b408b86be1c8c04584f700e10b3e0f282cf0419384e36a84f30e5138461bf88b49c1b064c0c080709c1314dc2c68b0c93631a3c4d84e0788ee273a701c0130fed380607880f7019600f40384dff860e37f613983369bef061c0384df38136286a6f6c00b002600543ee4d6f897e0dea581c8331606213a68ac8750bd62e7a665c6850d060b2c38d84609853189c5074bbd89a210ea49dc2a3030e24ea049c6570126196252cca990bda2ef41c58a58981317ec2aa4b0b8daa0dea31fcb0b0c7d2f9e6a0885910452c660ee820a8093012400f4b1180c6067a018c03101ed2ba601f8942955b059468a4a43807e01c24a1c18701ed119601b82d703ca0b1c49c886d01d911662c88a1486e700dc079433b8b463022053c4f30e45011634a8045014e0cec34c869d12861cd41b98aa1111e13bc19182d30e461c9451686850da6116423243738d3a1a54022833b1286029c39a80db148613bc1b98ae91559290e39a869516222b324a1c69b0676011434b88131492290c00c88e288cb34fc4a1862908ca0a9458c4b1183ca0c8c1698373058e0b242788d4495d311cc0c884c716210dce0f2832305a62ba4391433b86e61a6434e888f014e290c55084ef008a1a54239842717ce1184068833b0e62167c20982950a3a12e42ab433b86e6029c550869912b623e461488ef067623da614c373014e2a8423989d3884e24863498d6e92331b34396871e86e70dcc52480a70d2a30a4566437392421a4c33989d3123201140f2869506e61a6c02286630d2a238446d8a0f0c3a288446f4a0f8aee20042b7492193a6246402281e5014e24842398427143a029c2138473015a258442549a9897226a2490c69b11c21a6c69388db1242187419d88de9243165c34d8d2711b61a546ac856f0d020cec46f87310826330449089e700e1274e34b869b11c601140f280a70d2a11cc2cb83870ae6283c29e8d650986271a48ccccb13a60bf434d80a70e5a1b3436c804512b61314348889d12321be446f80ad1082240c17a887293a71a6c053872d0d9a1a5466f89d30e42343c46f86030c4633246b388db0b0a24942de85ff1a5618f2665c6970d36238c4ad80a698331cbc36687ae88b3003400287e887c70bcc49643bf82720efa053c3e3008a198c05384590d321a74447832305a6332c4778c1911f2330c51088f70e660a9c1ac8d9785de37a260cc6990d9a1a4460c4ccb88b21c645504c19937a330a582c5e70aa92a8634c869b11b9116634e8459014e0f8c0228663154202b458288371832223451088910b2a18746f64c198b2214dc593c693136d2c1602286630d2a079419182d3058e0b2401180d113161b842528205115e006c55e4aa18d3a029c1f18aa111261b3434889bd155b02b441b4aa18d2a01141f1837308b124e60f2820688b3029c1f1804501b6198c34a869b159a079419182d305920b1c33b86850d160ac46f38dd501aa236c0ab87230e5e288447040a787c6011434a86990d361a7405388a3113a0dcc440410586f62782053c1050d32116447380a7198524ce3698936814f24cc34d869911ba109c464869d111e011434a84750e322f9c47780a9014d24ce34d869911ba198c51088ef0e331a4c21384751add1166082869d07c6011433186951996306438c888b110a02b441b80a91a722234349861d0b2a109c29b8a99126624e4550856f03be1fcc5938d97160a10f41bd84590daa2ab2593c5e104422c9a6f6c475177e2c346cb89c69833041434e86630e3222445108d2711191c6666583e3008a0fb634a837383ca109c23a83ed18320e1c2cb857517ce11742b98b3509e61c64344853f17360dcc0054ccb820a1a6c1f180450cc61a5456681e5015a210469388db1442237c2ca861d199615c42b786730d0e37ac25f84cf199137ae21e838d08810416082869b113a229c05689cd1071379e2c88537142a342c34641058d320f8c34b81051bce23e4348872b1bd631144d588ef0bea37a26f5c69909a2330a6f4c1c310f1379e1f1869d1bce222c4498df319bd379e02283e31232109c2ca861d1ab21a540f28ccb0ade15c433986811bce23ac0ba80ad0cca0ce421e82fd08b21ca26f3c72b17b20aa432f808d041124662ca861d1ab21a6c56688e10d9a1cac66f8cc106520a5448c4ddf8e56) (ReplayFast.packedGroup 6 0x2a6661e8a98941b1ad44ab842708c210f421f8495071e13ec0a680ee92bf1a444e784d1141a2cc44af49e382de136c235833d164e0ce428882eb1216278a713c6bb09b611ac54d84ad094e34cc2d88b270c1e258c0bb833d1c4b02042884e2386ee007a710c15d00d928ee34581db1475387e0de88649c3b1f9430a44558842026422a4e1b8b3a38660e188f49c0708141468df7853601c2588c14b16220cba6f9c1e1040934be19c833700fa09b40bc404986f2012469782951a61376e0d28b2c9bab1d2c3c481d69b9b1b1c18282e905ce069c6f94ab788a219a4335870b156e15926e3c0371b8a03b40bd807093c70c340408c6313c6258a1e0c3050d8e0ba403683c1066d225e1b388969b8b00f40c380ec9b6f05ec6fb4db1838623ba5b3cb7116ce0b1a693ca0b01d9343659d88649a171a3c37e86f90bda1d0a5aec8c110ba2d744218bf98156362c5fe8bf89a0b01dc0bc4ccb8d8e01b45c6813102f20c1403e8336936f134c6b2495f85ea26dc4af4c9d85d61ee2443c8870df1325613d833c948700845214c758bf62f4a62fc89d0d8e2fc2628c6c7060a01b408a82e8987b05bc03647918d220bd45a4452d8cda0ba4176852d06021e4410c4bf189b6079435989c90e0e0bf430182c90d12283a05fc0ab1b1602fc6d28750817f02ac3348bf108a61dcc05f4bf996d60cf419c827f16d92dae0af816b0ea12d7642e8bfd1182036c08986c7060a01b4098833700fa05e2593c30f18792b5e1f88b5c955b24bc5c68aa1949e0c0c6b44a9996d6210252cc9b70df129261828c9500d928e65b588e0941b2dac43949d396d6216a4dbc6fd110f17d43a147af837a21fa082c6b31a19022e3678c5e808b022c55086990d3a223c022882b020a119616b80cd08ee010c079410581161a644308dbf0d32022c022882b154211dc4e9408b8d3a041434a8465159a011440d808b10a211f41c380430b2e297459a83a907b62da42798a0c8a2f033423e80f488b3033423b8cf918ba0d92216c68908b2342a082c42d131a0412216c10501161a6c42d83ed8086165c4d643c181362ab2082c04508ca022c40b869b07da2092053c4cd0b19022e045869d014e04144498a1d159a11dc4434105814e0f04232832305aa2dc421680cd0a2e0412331c87d05de212a216c46507820c8c05382d516e2022c34d869511c210b434286d30daa361c1648cc9018a07ac1dc837d13c110b634d808b11c2198c1e084651baa288469388da820b033423b80f0814f022c0f98045105e029c57084650daa1b4c08240a7808a11941e0869d1036022c41786631b9e20b451088290a6e011434e881b0d3620943318695084e1a4c34682b1055e1fdc1bf8a050881022e34e842d014e022c50e84650d9a0f0439781f30d3a34143c0c2f112f1022e23283c10e5e1b3464e86950646033416a8b711c1a022c07640a787820114053871185e22f12053c42d08ca0f0439786cd0d3a011434a881b06463714053858d0d2236b22c6c00b002a380a216c46507821cbc366869b008a2b34412832305aa2dc43d782f1037a21ca1e0c3c1085a11cc21683c1008a163423b881c8b1b10b41e08781085a0f0423b8711008a209c4178045104214dc3318693136e16340988b8d0dbe1b8441685c10b9e129c10189628e231c4421683c10f0311dc0f9804515c11c4621683c108ee1a3c29b84650d9a0f040228827037a20642fd8555149a10d44168b8705020bd422dca4f102910b61e0869b008a120c41243c188ca1a7434d845b078210b444e8a39110110b61e0845b0d3a10b43888a1d08ca1e0451cc4ef019a109c4c047118d3a116c21687810e22224c443c4271b61215636986d500291c4634a84650e221e0634d88e10d36349c628442d8782116c232869d0d2a1b34396885509de1c7c3118627085a008c066849b0f0212ec2648b68885b13bc396898108be10b4013849b0f021324005888690ab1a6c62883c108ca1b3439689250d36359c52c85fb0bce332446f8d2b147230c21e0c8550782116c34e898d143b070444649f1894a14324c6c38719f121566ed83c188b6119434e869b0d2a0f0444e871111010f061e0845b0d3a1a5423287110d26109c42a8a1d1125215634e869508ca1c4444589cf106e1c6c448861d1c111c6e1408a4e8e23109c27586930a6e033467c846103b61a3436987110e362b5a275c6931b990f0634d84eb07822152275c69b09d6215669388e089d70a0434d88d90d360dd45de8a4f1081116e0f9804515c2011440e81f305c2011434d8825084e1a4c22d895b143a20ba22dc0450a6e1a7440d869b104a119434a84eb019e2154416861d0b1a2a645fc856f08b61fdc162872906fe337c4f0882e90ab0114349869b104a109c4138281149e205450e89cf105d13ae34980450d36209421385370d3a206c23286951996255c4f8868c88cb1a6c34b80450d2a2924418881311c6033423284eb10ce0b5c0f2856b14960b3443682af0e831f6c01b820489d71a5c52480451062204c34d88e3019a119428b847709d5145e16a8e0d03da2632275c69714be1a5c022883108ca13ac34b869b11c629240668695084e1a4c2308517087913ae34b88a908ca05742758741175e23fa275c69708ca057459388ff0d2e2ebc45444658d2e0114418869b11c611dc5248697008a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4337867d195d281e21389a689cb230435d830b140e0af45478d3308961392034c30b194e1c240e38068940f0c2c3368ca70aba1c22443c15f18c1138e20480391116227c3638b0516c2102444f803911160c2c46080db0226273c44388d910ea281c2718d2e96c3210c18582bd194e0cdc19c8099034a091c0af807d16592c16185847711b20af465380bb017a0cdc19c824700fa376a54ac27d16c11dae29c8b04891f14e42f38a94881300e42048881091e229c5c7876b062a227421388a70d7630dc3378a38986f229c44e8427158610f23b5c8a708ee2e3c44e448f881200e44408315091d1d06348842918b5123e204848f113a11ac01c888109b627b415d89c90e1a071c334860308a20e042af88a30b2e15c2247c0390812220423b84270d2227b421f843d097a13345a2837511420c5422281bb0d8e1d0424788a30d620e1c29e8ca4891f14ac33682bd0e16028424787570ed51d062cb859f11462d8c45244098e82036c1858ca7186e24bc04c840898c333543b24a998136040a54bc5290cd929862be8a60941b1d2c646876493db27b45064a39952e0af24f6c9ed10a600e44408a991471100e5a586130f621fb4201875898bf11ac28647e387a21f8a5aac2f516a92fce0e88b149473305445149ed947227b43a047e38fc617723a0c0390e812fc625e8de097a305946f84b8f862a36ca588c6911a162ddc55bc6830da2375a506c89f0072222c42e89ed8616325a4f1c3d7091214ba4e9c2c307091d0644283c08e0701fc0bc40bf80fa3892024c66d0e06158a01cc04900720b5c45488ed13c621340b780bf0d66079419e826b06720bf42b58a2d018a1d0205fc049090600e44f189d30712010c16b881301e603dc67480c5033e02441d483a31c360ddc43f80bf0fb5278e02488a9090600e416b881300862ba407b8ce900e205740f0833d04d60812204c1a514350fb665a8764807301244338483141a27b447183ed007201240de887f0906297c409869306ea278a1f6c049115223b446a83ed109a05bc19e8339175e3404647826f18d61ef43a884af09ba10221f6c049037a21fc2418a5f10261a4c1ba83ed13c7344421f84a50856278c1b34a0d90ce31845064a6f8abe1902505cb8d17e5278e4d089010d1e31d23ccc165171d0fb61bc8bd0817f07747014049817e0fb4024432f944223a2024c04911ce227c40480bf05ae120c19780c90f322df4474499d9bde114a1b9ca0b01e9012605f82d7090601245378373114e267459d8838933b228c35d87ff017e0b5c24189d3113a136c4ce80c90f32278a537c0bf09060b5c0218e2101ed01a63018a0e809302fc16b8483009201a41b9c37318bd01a605f8483114601a444e82d709b611ac3ff832f0162032422987990cd2278e5bd88a4933b0b5c02180f5030e05ec5b382fd16c9235e3488a6e80d3120c4e9404980d2235c02449438b2226b246bc483017e0dcc6bf846b09b6120c05f82d706e607945f8866908a602c458880f080d3120c05f804905ae01a41b988d705ae1acc1b981e50ce619dc5078d4b18ee0b2246bc1e50d660b5c2688a6f138e1a2c5078d4b059209a4038803d12850dce0f286b305ae033446b8a4b133a0dcc1b240498d2201224e9c2d713a51e660218e2c809338a46a880bf0906012423584db13c62324423816f0a220bac593833d067202041868c9d0eaa318c3cc8c1f0c0e335a4f1c4db08d60b5c2be8ab707e2278c021832f0162008c06484530cd22dec4248e2d8b3e0a54107432f80860b5c0794049865e0122715c0431c4d38a66a880490d6a0e2405f8483008638a4713c3750b3a0e9a6a8c0490cfa120c5374bbd804203ca197c6b51afd012605f8049065e2ef46a84a6b8b3e29aa6a8cd5111920f026a8cd5108d635fa6a8c57d05ae35fc26d8ab707e2278c6a84bbd88ca02fa588cb11058d0cbe05f804305ae01a42418e2709a22ef45748ce9087a2cc44e3837700e21a2c5cd81e11b19012605f82d700d2120c024846507120cbc714c8ef118a21144f188da865f010c16b859d16320ea41d3837913322af406280f501221f12024c0bf05ae01a42418049118a0f02024c2d70086389c2ce8b191332274c1c48ce9009101a60338069065e2dc2713c0c501e535fe45e83c0956f233c55b4c2d883a11425aec08500a529ae20b83a891af033446b40bf817e2d7444f495f897a29aa05fc95f017e228c54c885297df08440d84a998382285c45048878d220bd42688a991662221a4afc95f1473215c1e0495f987a35445f78a390906257a5f7c0bf0906381c35a80cd084e118426a8c2d17de23e26a8c83d078102fe06d80bf1182217444f8bf9199534060558d8a993b0bac485896293a7283433b89d296130dd42cc83a093a71ad406680f301e202243e240bf93a6214c24180bf114e268425281c108760dd445040bf837a21ac54e86c71132120c15a80db0d22283444e84db08d6307c5bd860f114a17d454c8839015602fc0da816d0eae340464e4a998d22134417a8b310df928360668a0c949316646bf49d38906274c524885710ca389c182885b0d6a03342138b0908c129262418a39019a2a6251cca4914712a6650686931aa229265248a9a93a7120c71480cd13a62a644afc1bd12bd38a62418e290d2228344e94e29890606f4348895f141a) (ReplayFast.packedGroup 6 0x38dc4454a2f91b228bc4378875197a24c2517c0db145e2364437887310ea02e40ba8ea491b31a7406d8a2f179e32d464a8e9911b12f3e1848bce9d3305d45cc8e9891b3236405c8ea2992b05c464a4ead959a3aa474ece9d10e93aa617f8cb512620ce44608e8317a93a7617f893095eb02743364acd959a234443e88931d3a238457a816102e2270c1838cba9d3b26a447e8e7385fe240a57ac8e108de02e4468833d01ca0ce413683091ce52b3657a8acd1d3a21bc4348873017211bc4e182bf060e0c240d28c8702e208fc7524e9f9d5205840b88eb10666237c69588bd1d3d3a7627f8ead110a3a72756cacd09fe1c04756816102e23abc758c0b908de32d47514eaf917a32d465d4ead959a13fc3808ead017211bc19e827b04da0ce41848ea39d460fc41f984569d5b22f4755c33d04f609b419c830919753aa665a833d067209f413d8309119a237c05c846f1d453a9e17f89c29d4b039419e833900f20c1c184891c9d471da43ac87d509ce1b8436f8e491d43107c244845289cf19a435f84e708a532d61838b0f84da0cda57ac9a915ea21a417f8a47067220d40ae84c7161d2bd657a86c10dbe17446b5889095eb05740b38b0f094a131c65a86e4935313bc3568c0313522bd271bc47102ea0cf413d826d126232e465d817502860bac28680a9094e38da74fcdff12060cf4184817119753a7665c86c10ca2268405686df091a17643da4e9b8bde198274cc175067a09ec59489309bfb0c046fe4e97824e295c2904e9581722382711c04d1c4535be21f8d6f08792bde1588af69d27018c14d80088eeb020406f80c3017e144c3ba84890fa613a2748c1a7091a1d32587c473161d388e01d8e2287f7167c209847f098e0fea747c59f1d1b0dd456e454d86f61532745c6890a7239aa744c0b11c613a1e33e84409d0b1ecc35f8c9a879f0f3c3da4c7b8d9a31ea741c0a91cb93a0635f84ad124d32f65db820316510fee4f383fa977313d465e41b183be06c25a8cbb916a2178c43d4b2b96562eb2519c41714652eb63578859175935462f98d50974b2e945a785e311e139fe0a5832c9cfb01041d24e7b89ea1c8a73cc1bd15ba21e257ac73115e939de1cc86609ceb1d44723891c9ce701e413a893e9ce313242ff89aa9cdf16042b14e6d8e562d5251bc2ff111527c639589f513e21c8a314ca370df916e62dc82630c5139ae1e48013173539a60ba8b989ccf22f44b14bad8e621c8c39084f1175939962ec86e49cc717543724e6197061aec4684215842a27a272fc4cb0e6e2d5272ec1b90e9d396e2cf865e9cb3003400287f69caf2a6c479495185760af40ea81d3147d11b6236895093e313544f84e55944223ba71ac6830d9e1b4471a4e538d9e2fc219dc9eb15360f5c244833a9ca3133c2204e4f894e3922726c9eb153632e4725c3d70f6939262ec85c70f71021604281268a9b17bc2a64e478152362a722c1c7162d390e05f891c9c8312343da4d998a72366271fc59d185538f60c18cea9c770dfc21d4e3984fe37c271bc1b9124d38d61bd84389b2b17cc6ca4e33936a1bf2717c4b30dc130761eb8c1c83572cdc4f4870904aa16bc0d586130fdb1e3c3f64b9b801600545cd41ab8d8e06ac59b413982720af26f3c5911c5d04de19c833700fa04da63ac26d18e9278e1f989e2859f1acc16746518d8219426e3c6931b8d085e2e182168aff1a9c2bf4be78d5e2f9a52ec59714b926f636689bc95b31a3c56c47cd8d261f32683c68f1a0d1836303860c9473011451c440387ea100a6c6c2af1b190b3e16982ce8e070fbc38147e387de1f8a6e3c6b31bcd1166213845897b31abc5ec42178d92085a5f9c0051b8d15fe2bf8bf29c07003c7014be785ae2f9a581c3e71605271626189c494bb11f452e4ddf808a0afa5b0c2f516c1315e2418c5694d7010453549f58d9a377a218c693086110b633f842c8ceb19d44fa4b498d222d224dec69113792b662608ad88f9b14ec3e64d0785e2341a718c0450579327635a8c9c97e313145f8476b8d1e1daa6b3c72d1acd384e3568e1289ef1aac27b43478a860d1a6c0c5f51b0136262f68d8895130b5c2bc8a89120938be29b89b09c5b162c40b4e29807a08123dfc68f0f7d38962c581fa9c4318f432083d1080d386e1428df182d60cf26f7c0b101dd288e35a8a22910f0cdc19c828504e6221a6f0c5f91685376e36786d11325376626485ff0df5375e2ff8b689aff0bd437d4137826e05e25eac16117a92f2e5e68bca83570b9c0d581d89ad3167c14a8d1903c2081a68cc59f052a34640384d5189921bd235bc7370d6d342e01e80f699ab0bdc37c449b890a126c07880f70192290a4bac59f12e91ade2f686b7135d32d62e8884894a31acc5284ca7980a3072652c1a5166d327621780cf08c11efe26987be992f17cc37d4c8d84a6158a63bc5ff16891efe2fc86fc8ec31d843df4c7599723762631ccbf01c9316e212866c986f07040de85da971f1e9c1b64b6189a62c162ff86fc941b1d2c3ae802e940f20841e040698d8a1364385403980d222a401c889511da23544f6cc3f05fe0eda272cc3f1972376464843b7857a02641db44e3837228321dbc33706720aec03e8247076d10266b4833c80d3102427188eb113e00e444589ed160a139447386bb06160af454780b1140e2364225866d0a52)) (q (ReplayFast.packedGroup 6 0x3b2449d88f91db221643238ead149223ba776c8c913d93bae39589aa9dd316644ef4ee78d7e129c36e49658d8e259232ac35d11a6188432c865d0e4a135432a4ac98d82306c43c465587fe195456485109dcb179c6e14ee3882611fc5844a038b7a280a0e6cad7039a0afa6cfc67b1b3d3b8625d8dc29dbf1b443678dc29dbb064439e83609cab1ab43904e1386c20d6c190898a9b8b1b3443088f711ce0a04527884710c236fc0de88791ac3134468f4ce585ae0abc0ee8e2917cd307616b80c5056237145f349ed808a27b2605c8a3050221842328df9111d191e35685e50bee370c2798e130c8e1c8a590c8c9022f1b0417f869d057a0ba409883390dbe1b8404f848d022e307224dc131076d021e39a88fb0d76021c1778191025203e44478107862a0ba2043c2ef0452064408984ff119220342638c0b0252126c43880f910562c8447b808711360d7439d873511f223ec35d82ed034e2b9a043c2ef0322131c097804f0252041c6e1808711f21cec6b040878322203417784c70252054c605887116421b0423f808689370b541778c0b10e23394147849a810f23dc17784c7032204bc094843b0a3e021c47c83751ca93b6e026812e9daf33c447b4a419dae383c52088609db31b543698dc29daf1ae44914e0f8d0219c46df86b90dbe16f47074ed586ea134468849b58dfa120c69e89450fd2120c3a0843b136a0dd4769cdb110f13b465bb837f1432002a1e7c5d118fe1b7c37286430d7e141c1e74e778bc217bc00549b393662f4a727c6e11c9e1b7a694c6c10dbe173c46c43d98666232443c8d29066e17440328e8312561b7c37287cb17aa1afc12783d9096934e647d88c90d9a134463d88f7047e347c43c8903125605841808cba93a71aec69c40b588a6114405a89d2872b10f422083951ced3b26267836f1a21258676481c11142229c4d084a512c13b3e2d2866c9d9306f44354a6786ea299a4b0c3751d9111ce213847312c13b2634984410d0e10a476188b495cf26843608c7f01521b7c2e787b5091a0bb457382e89d63010c2cb820a9817063c6054e998d8201144d08d030dbe0f5c3da8e718a8a33be245866c947b14dc51e45d78dca175c37086bd095633ba52bc59f18fa22821efc49f14ad021e1ef808716ae106c39d85211ac2127c0a98e989b5f0114363866c88c7165449c442f84e20a0c3b44213885e031c23140fb8d8e0ba44f480fb01fa084a6a8c2f10ded030615f82bb027e03025a3c25113d20ba438485af034e026c3ca4b3584a20c544f28b3713d21c2404c81a5168d2c6e6ff8de50c5a0c24758462d98fe12ac6f28963190237c22dbc68b1cd50d061bb836f1b5d06c623f89f71aa218b423f84c5138e1a4421e867d085610ec1ba837706de1a2c764872d124a16cc1a087210b6e1be423f84c508760dd43a08e7106ee0dac348843d08561a2c4e381b0868315e457f8905166a15bc1b281df10be16146e041b185fa16f439681b1101621dc5d2890311420c941a08b1a836315240e189fd0a561f1c0d888788c5b11fc4fb84c508760dbc348843d0d163b241bb83750856271c6a888f50fb63b3c0e08867038621fc10f8af10b76099c0ef862c9d9f11fc262843b0d2210f44fb836f0d163b241ba85eb1d9b386443f457b8a5615ec2a44e718e5a13143488e710bd63b2a63bcc7710d53546262847f13ee1a4439b89251aa2178c3a08ecb87920054005801306c60d9c21c4ec98d221d0421e8ec78cfa39aa4cec6a113392a16345841d150a0b32762c28303f52fb63638bec9d8717f42f48b449b4f16f46d34c778bd631da760c1c312f6083a75fc59918f93af620b865e9d770c1419dc6bb0d2e2a3c384833713d618d419d4eb989b6115a75bc0a70df1281e50388269a1f04d46824bef85760b9c0e38bee827b0c64174813d0e15313631e86430c161c0a48cc919189a343a58ecb1d07491c463888816814f12f405343e18e720f8275accb90dca3ace25687b29d6312ac19b833902be320248cc4ed123134ee69d88b49d5f353436f8eab0e9d3ab602286c114ee1b7c0dd8a1b1d57151457a4d7f89a235fa128c31705ce09443844ea98b2a2a963558aa49d4b114c22880bd15ad3a8e65c8c9a9d43077470149f98d5e16544fc414382ea11c428681431732144c37286e107a21af44b140d981b203ca5dec02317793a7e0108037112d30a60f18c289d3b0bfc48a4b0b888224cc585868c9d33004c0884e4b9a0632e443b4ce38fd215f43ee4cbd892a11025e7c14901a92bbe2468e4a945f1b3439682f51b7123663608ce2845b1b0436f82e702620cdc122822d123918fe0ca8e0d0071139e09a8aee89c7138c2738869110a38dc4458731138222421ecc3d90465139e271863f11b21a74439846f017221bc3808a2f179e13fc398887b047e37fc63f87690faa139c36f86e10b9e3a845ee48d98c7e1a74271870111b213fc3988e9e8c7f138c31f8e9d084e1cc4277847310f626040588cbc9b470f542a44cbd90de1a7411f8bcf1bfe1d9415f80a9034a1d2a31fc4e30c7e3aa2566c3f51b46185231fc73108e613bc3568c95196a2f3c566815d197a174436f86e50d72129428f83ff12060bf419a863e997b233465d4acd9256233475544e3959a32f443e889311d605d4468833d04da02a45e784e2997b2b34756888510d2) (ReplayFast.packedGroup 6 0x173602888e705e2278c6ec85cc92bb2eb40c78b2a8b9b3b8437c41ab8d5e1b34191872f0e4501464ae89cf1056173425281ab09fe011402888a3007226846e288f880a31734252805118bf268447c405198be23bc022895d10c2014444781bd10f2341c47d8a258d8e2cd2028cc5f11de06ac47b895d10c2162c4e7882b0b9a2ab416a8045101a08a468382f111f61b1c5a382fd06aa0604028889b06b10d5616a835704d6226c06480ed144a0b1a028c2f10bf60d540c48193048225f40284c5f92ba302e0e08860936b1b1c5a3495d9a3623bc4da88f90b9a1344423895d114605bc0d588f7139e20ac2e684a51192221c1018a4f0492302c63088dd09ba317a4aec9b511f2173425e84cd1b861a4468d88ef139e20ac022880d05b2070c43c82f1053217ac4ae88fb0d8e2d1c11d82fd043a38341ab4d1b936a23e42e684bd099a370c4ffc5e713fd278e1788d6c939f330c4da88f909a217324dacac30b99268e01e89a305622f9a2e6c1ab11ee278c47789051a36211c2e6846908e211ac41588dd139e344447c836b0b92322a2e6c9b51b2e173447c49ef85ea1dea4dacd9711f206ac4f189051a36211c47781c31b7e21e443082f5136a26f414c88fb14aa3b7c3bd85eb1b8628641b58d6e936b365c47c8d1b108e278c47781c310f20bd40dd8dbf035623dc48288c9114627bc4da882b12622edc05482490e96321c3ae8d9b805e139a4dacd9711f21a4427f804500721b344da4d97835623dc4f18ca311dd17363488d1b108e278c47781ab11ee16f42e6887905ea1dec3418edf06de11026b7c1c10a9221840e181bb0cce19ac43c82f50e0213fc02289cd11ba136c4e480b505fa20ac46380389a37346c4a54c6f98de286268dc9e311de346c47c869117ea237424181ab11ee278c482846b11de346c47c8691119210ec598874106d635bc451816f015624344858cd90a5e2dfc2a44d6f838621e417886fd0bd617fc6e14d1b835623dc2e484b10dc9278e4f188f90d26150c0d588f711920dd4220841d008a268436084ad094e31fc33683b5035214d21f6c30306020fb44d049e38d2606ac47b89e311460dd421d84410d0e302443c8065090620aa4f1ca3113c6211c1798b770f7e370c67ec3751431329e2418e2a93c7278c43080ad053e20aa4f1ca31035623dc4f188470e36228c0de887918470bc45c34a318d261a0c5188ede93c7278c1798aad14172ddc3498ad9170e0dec67e49e389fe06f443c82f5170e1b3458849a38d5e0b5c4068037007a1fa442c8a2c8f63010c16c820e8c8f07644cb429f890638fa0d5c1ab10c2070414f41ab934623e43d8888f13c6191c45182a7053e18c4505882b03560bc46f441ab85b207cc022880d06b20d840c9883f11f61b1c0d54a0b853e191c45180ad108e070c2688b5710f1268e14f88c9134620ac0dd80a90e9e35346818e811341268e53b884713c6191c45182a7053e2bb417786c1134621e24f1c7b1111e07cc32388a30c62011439c873311f223ec35d81ab862a06aa3d8c64711460a7c46487b11056278c39c873311f223ec35d8d9a93c7191c45182d3054e0a7c4f183611416365c42349e38c8e228c14f89e3108e282e3d8894a93c70b4c40689291bd11ec632388a305a6195615383fd8086167c107429f93c6211c4778647114618c43498a0b11f219540c483fd10c22684252829f11f61ec446e8bf5884e11dc21e429f901a1ccc36081bd0dbe21e42de829f107e308a556c1bd10f10ff632388a3141623e4318859b0d260ff439988fb0f62237421384771b3235ba3d8c6bb1392307c54d8257095a129c5fa87b087fb18c432388a305b20a9c0f98189008a20341af82fd07fa1b0447d8db303562374232888e8cab20ac32388a311de278c4238a0b11f223244d084a70caa16f42f888791d063ad232ac6471146278c42388ef141623e44158ca71342129c25684a50c62232432a87331559329e46482ef10f21b045aa46558c8e228c47789e3108e282c47c882b08e2268425384ad094a18c44648655155b23ec35d89eb16aa176c2d18c1f1559316e0228c5a96ab3a0c7514aad92fe237232ac0a9108e191c45180451192195417e83230d82223c65386de8cab191c451880d155a195443c82a7037a2182556c73305420bbc32a4a0b89a217b439c82f30df5278e477859913c621841ba8e7893e3120c61549e38b32191c45182a713c602b468d882a93c7191c45182d9129702b441543e185e20f8249dcc8f14151dee348894a8c8f23241e08eed0c62011446488fb0c8e1dec415817501520ce419e80ad0492211c5c889f111f21b0471b89a10dbe12b42538e75017e01e40728775089619b42d289e30bb51dee49d811301b60114464877b067a0cdc0b28177060235cc02e8771015e27c4000809d11f21b0436f8ead0cda169429a477b955a05943bd4aad86720c0c3bdc93b0226036c3188045119227c447c86c10dc21b7c75684ad094e08c42ed85a50b5219b4176809d020602bc3b8877a93e31b3439584d116aa2f0c769493b8c8e3bb444786af066618c44648847149e05bc49782fd049229dc18188f908121a44366872b13e21c8c17b84d50452390a323c46b11ba3bb444784711056119443088c90c8e2ab4423464788d62374776888f08e220ac2328861037a21e4234880d139e))) (q (q (ReplayFast.packedGroup 6 0x1b043fe8025001e0014011800d05a2350417e8345067e0c8c16a88131cb22a6c05684a515fa1f7a1b9c81106e61b040078e59001a001437086df1722009401088030fb21fe43f4883b176e129c1358cb70412167c40747e9800a003400780ad0fbe200c27f8e9914ce202a3ecc80317ed1e1601080231a4d0dce40880250ffa008c3608021001e0014006837310761b7c37083d7094e1e143fc82d7040a36ec1634785826201144018c8f12762e344b1809d1d9d0dce40880250ffa008c3c287f905ae0b1c17e83728f0b120436080211006003c0028023001a03bc0ae818b02622e3420487de8b9b009c011847512ad0f666d9883a86e70084011848106e509660b98510810f009c012802316f61c2c383880d05fa180c35985770d120b42028c05111ce096445187850e760f6404381970d2213142e688790e822cc44e28dc30dea179c6d8478580a2239c04382591146065c3c288f70e7a211c4dc478591f21fb43ec87e9111e1e144308dbf11f20f644d088c9894a0cc23c2c3d900a2239c04382591146065c022880d03e60b641008205123e03c401e85d10b9202c403882bf048606943c281d88fd323e43f687d90c620144473808704b2228c0cb82d5162623ec76b88ef0d2623e402888e704b2228c04382d5032e2c4c47d8a9b123e12942de89cf0fd11fb63f68847894a317a3f6c8f907b20144473808704b2228c0cb80450fda23ec35d884711922cd444748c987b20144473808704b2228c0cb82d5019203c2423c8f900a2239c12c88a3010e065c1ec87ed1a6e23ea3f6c73509e214823ecc259114620344c5889b155a21821ecc08700a212044734259810e014447384810fb223e44d084a50fb223e412c88610d8223245c6813107b2046c20443d987b223dc3ec88f91642223c12c88611c1e021c06d805111ce232440688471996257447d43d98fb223e4590825910c22374360808701b6014446483d90502162c69486df06020c0c2e0862d067a1c0c682864117961fb430b42599346021c02888e709021f6447c8b21111e237443c808700a2239c40689a904b1268e3ec88f91642223c04389a31d7623ea12cc2d71c7a082c10782591bed26a63ec88f9137623bc590888f1192166c47b8ebb1a5223ec1808303135218b442349bb810e014447384810fb223e43608c0b00862c844478465071225d451088f693530144473808703160b5c4d180f691bb36c44d488fb0fb223e4043805111ce2034590888f0d5e120452089bb11ee1cc45d68195186630c46e1861b176a23724ddc7d9138223e24d4c7d91d7623e24b8c2fd1205175e68184ab0156175c0dd84b3124d0fee2558c7f07f5252e2cd8d9891bb01444738b3f03862184477890311ee1cc4154861b0b36178432c47e9810e014447384810d2638ec4a287e890570bf474447d98666021c02888e70fb208a446e882b0cf219bc2628cd319a923763ec805111ce1cb439b88fb152a23da415c7d9105636c4043805111ce1a3c46e8edf0992120471a48dd80a22494473482b8fb20144473882b11ee237448c8db11ace3b9248cc3c7123123763ec8a9511f520ae3ec85ed1b611f661ec88fb0d9a0144473872d10f223243ec88f7105617ec2f585ff11de370c25d89190cde1abc37c888f05ea0bfc443884690570f6447d86cd00a2239c39689248fb30f6447d86cd00a2239c39688790bea24921ecc30505c31b1c0228b46810f01444738045010e237445182e107b22f4c47c43d99056330c1ec88f711ba228c04382dd05c2252c47786c10fb1252e089805111923a621ecc82b015a237445183d904522b9a46ec8dd11ee252c47c8ae700a2239c4a588dd11ee20ac05688470322131c47c8971025203e4328497185de2b224a5c82b00a2239c34884c50e76173443c81c3015a23bc51889bb108d237602888e711ba25c40c8894b108d237646e88fb00a2239c25284c5153623e2317c2690c5d237602888e70e7a20ac55582fd0646223c4d489c311b92aae02888e710562aac4b8819119852aae02888e7101a130c25c8dc30c36368455585e10bca3b4a4b8c05111ce1cf44b84087810e218441588c915de2fdc4514aef810e218459588f71056330c02888e70e7a021c43081bd10f20a845774b2b80a2239c3188d1b11f21a4469c88a316561cb45d588fa9a732ab42e6c05111ce1cec2e682f11bb23b7a68dc1bd15cd0fee6f28dc8810f021c4518d1b11f22c84360888f07f6306c47b8db10fb30144473880d1482166c75d88fb175a0aa449187d887f7346c47c83fb11ee2b9e41586c1015a014402288c90dbe1b8463f85cf0f6a122c33681a915cd0fee04388a31a3623e402888e71d7623ec415880d0e6202b41fd88469a37021c451805111ce01145e9cbd30e5a1cdc47d88f7060a1b1c4818b4697a72cac415805111ce02b44238e5f0d6e3b4a595c82b11ee2f4c05688471a722a545954bd391de070c595c8791056011405688470f2211ce18289b4810f20ac02888e7010e11cc14c8cc315df06446124473810e07cc415805111ce0114464880d10f202b40548847038623bc0dc86930e961e2423988dd1656223c49682f311f232e436089a10ca22bbc36f4b2b938602e415f831103b1021e4158cc300a2239c39e873b11f21cd447d86bb11ee131c36f85d1010e21e24e7c37517a5) (ReplayFast.packedGroup 6 0x1c3c2a483d7185d019e0d68027004a1aac0338c490c0618744058d7b101d0d46129808701be200c3aa875b06860394658802e8687003c002800d0fb605d40b4850306a21ffa0e4c0870d3a037c4e180b9057e094c210800f000a003441d8457039207440e9831b164a2834273431b82e6318a0e4c253070a1eb43c781c9034a07620e4c7ad010e07243ab40678d56019c01287291ab2344c27c83990ce632f216dc0870172136c4e18eb908a60c6c18e8669057e307c2af8603101a2b5c6ac8cb30b2e1fe2166c0870172009434086790d720b3416d8813183e3ae43018d1300a2157c15f42db8d0619c40078005001a1b3436a8811079229dc1b78e510fbd0b3604386d3182e204a0d6c0870d3a009c0118343001e0b6c72c81ad1d4e021a0d6c00f05b639640d68005001a20ec3ff82cd0fb602b41a8c7df137a268440842cd810e1a7406f89c301720afc12984db1d720c74236845302e619a460f855f15ad06b6043869d001e0b6c72c8005001a20ec25282cd100e117c1a885cd035a19f421e45cd900e270c0434351894a2cc20d6c00f000a003441d82db1cb2021c34e82cd100e117c2528987001e0014006883b05b63964043869d059a201c05c84a500ce13e40d682fd010e019c0078005001a044417f89e50ffe1f6c2e68723101e1cbc4088a770d821f7c60d812905de1f1a0d6c0870d3a003c16d8e59059a019c27c82fd000a003441d880708be02e425282b500be200c0d0819d0222279415f87db0e461cbc1a88811025a12b425386c1087610f41f2841d056619b42d081ad0152249a22fc0870d3a02e434886931022202c22f82be8b9b1ccc391445f90061b040d28eae859b009c011845f09aa021c4ab86ad0599111e0138023084e255c337843c85b70b6c403800f000a003441d84471026136c04384e18d3a2592223c021004603bc5de800f000a003441d806700be111c3ef819f05b21fe40e081bd10161f1c6838a771021111e0438021004603bc0078005001a20ec401818913da1fc216dc067004e008c16d40df80ce009c00780050046003423480df107629a4235880705b7255c22f866f0d5a13ec24a8bf481bf111c4088469010e1a740138021001e0014011800d05b63964558842712ae117c4d386ad09aa014440986bb16f6203c4ba87f903a2037c15f42db888e204423480270042200c00780050046003416d81f301de062c3ef85d71c56202a16dc4e1010e11a415a82db1779138623480210046065c077444789c206c4043869d12b6201c4b2844713c9138623480870d3a009c00780050046003441d846b0687201c4ab845f0d5a1354166c9651025021e3fe82cd0d5e204c007800d000a021c11587f0810f1ff416686af10261b1c35a88070d2a009440180230686044c04388110b9a0b1c17e8a8f1392138435b82ef0c551ade3fe82cd0d66014404388110d5e204c3638023004a173416382fd1602203c1a18695151e1ad440389c91012138408988031dba0a84315ce4d0ff517363fe82cd0d5e204c04388110cfa19bc16987f90fda2a6a043c3430ffa0b3435788130d8e1ad44038695001e001400682f30b9a1cec39c883b101e136c04345cd8ffa0b3435788130d8e1ad440386950cf219bc0078005001a1bdc37c8dad0996130441d83c909b6178c043880e86870014006800f06861f7a1b9c6790cde1ce44c443438ffa008c0128373058e0bf416686af10261b1c35a880710f2003c1a143738ffa003c16a8343815a3962166c7fd001e001400685cd059a1f6c1918b7105aa39641a180ad0fbd0d0e16685cd001e001400687db137a0dca166c6c70b9a0dcc3fe800f000a003416682d305aa1fe472c80ad0fbe0bcc268800f000a00340de81c10f8e282c40542cd804e009400780050046003416682c70d121a1417e86b70e720d0c1a5880f0f0a39640568b010fbe20343bd862b0aed1e16010802301d91ade0118025058e0bf41668685004e003c002800d137e1f7c05687f519f221e440345cd801e001400687f10b9a08ae34b83050d8e27a419b822b168d1736007800d000a1fc41b987fd004a008401187db0b9a0b1c17e8785066e0ce472c826b02ce05d43ef8205101228bc3fc8b3f0ff517360078005001a1f6c1b987d910121cb436689250b9a07040de880b0bf61f1a2e6c373001e001400687db0d9a1cb401389250ffa1fe416b8e59015a1f7c3c887fb0386202c6ae8d670d6e17323ecc373001e001400687db0d9a1fc43fe88030fb21cac40788470ff20b5c72c8065047e05d43e380ad01520cf43ef827309a22e4468f875119b2202a423c00f001a00143f883730fb61f64395880f0d9a0704140880b149e06f43ef8d610f8d1f66007800d000a1fc41b987fd10061f643fc82d71cb205d4056833d0fbe1e445c883390ff60c040dc827b190d1f661b9800f000a00343ed86cd0fe2070440583731006003c002800d171a06f43e38a7b0fbe2a8449745cd8bce24641e443d988520f221b9c81106e61ffc2e687fd004a008c3ec8847058e0bf41918813100e0084011886107b203d46d9848110110f660078005001a065c1ec48798042008c07689c9032e2022430c0450d82003c72c8a9b015a02a417382e9027a3a42423c68b0cee1b043fe82d30ff21b843f6c1c1094a202c3f4c37508811f6640883730ffe)) (q (ReplayFast.packedGroup 6 0x158a376c23311d20ccc3a186cd0dda21d44f788431c3602b4055882702be01bc180829f165d01be0af8e1b066e0ce4139811500de2cb20afc30302be0ce2492c6cd0d221bf45f888e913de210c70d88c1015623bc49288e5110e0c0c494c301165d249635786cd0d221bf43b5897d0cea202c49946ed91d2070c13e890311ca0cf409a81b90dda210c180892502e23b5441349259182321c0bc46ed826a05ac18083d381562cb2119c8e90b0223042de89250dda24a443a81c304fa240c472833d0c7a190c09a85e70bf2181412b807f173e121c214896307a608cc4838483034e321c41349298b7a23a42c08229125124962de88e90b02165c36688ef0d5e249443a89298bf617fc4728d150a5631ba492c27d16ea240a2cbcb7d11d90cb614a859684b7070c4724155804e0d0c049c7210e3e1964049815904b61fec19640d381a605540a4835c92330aac1ac831f10d9245e3ff835e85570b541ad836105561ffa489c68f0bce26aa482c68f1aad0d2616c8349108e23ee06482c691f301145f648f785ae1aae0f286aa91df0114460888b146e0032473cbf311bb032403848d385ae307469f8be71136018470a48cb911628dc48a48bf881234045b548a395760b22152c1e300e102561528094800b001470943e3800a0f8a1aac00506a918fe002863e868300141a0489b800a36da44bc0051735223e0028d1890f300146b44871800a3062436c0051c1921860028e0090b300145ec42cf800a0b3a00cc0050031211e002898a907f00144c84823800a263a409c00512b12046002892c901f0014494480d800a234a29bc0050a6d202e0028abc852b001414a4809800a22fa403c00511350d8e002836286d300141b443c3800a0f0a401c00513310d9e00283668fff001443847fd800a21b23fdc00510b11fe6002883e8feb00144114291800a0a4236bc0050dad01c600280708fdb22cc0558e5c8fd30e0c5d347d98d222ada3c2cc950f091e9636086df134219442468e488f0b06e45c88c8706022c3a003c881106e001c448475b89be2e14286470f88ea11721e2c005078a1c3a1dcc0050eaa1fdc19983b907860f14380869700721a443ad47558f0a1d5440f478593420014252836308761e9425387848f4b001405484a5112e1a4c3ee8cd91a061e847598005094a0d8c3c2843a8f1f340c05481c30dc21b9435f81bb1b211d5634887548f0b11fc41d475b89fe12045f88eca8eab1b6400283c5015a1c3e33288968d6f167c20b8e7c8d671aec5aa462f8c420c9439245598ab218ba12ec55904b916e62ac85b880a330a402846b1947a0142355ceb100a1118e23180508d4b27e402846959d520142335caa500a1193e48b80508c57294402846279bce0142311c94300a1187e4c68050820b0414028408b8116014230ec95300a110b621680508c33382402845cd927201422cbce1700a115ae2b5805089ef13dc02845959b8e01422c9cdcf00a1164652e8050859f0b3c028458f941e014200cc01900a115de4ec80508aeb15d40284573961a01422b8cc6d00a115be5df80508adb2934028455b99be014229fc9ad00a114f666080508a6f232c028450396f2014226ecbfb00a1135e565805088bf2a04028444995060142223ca1700a110de4d3805083d307a402841ed83da01420f1c1e300a1077e0ef805083d707ac0284387870e0142210c61f00a11036313805087b3188c02843c98c3201421dbc53f00a107960f2805087131aac02843518d6201421a1c59500a10b6e2c88050859b165c02841f18d6601420e6c58f00a107262c98050835b15640f841338aee014206fc57100a1021e2b7805080cf15cc028405f8ada0142029c5591209009e30e8050804b14f402840238a6e0142010c5590711003e1ae835b05320b7a006c3b71c6204cc19c4005800a11fc0124005804a0014006800f004e1f7c263808700be111c40380211cb202e475389e50ffe1f6c0c887350a42271461883df1d2e04a417780528043008401189ca804f021c0128021001e0014011800d015a1fd424080ef02ba065c6b587f0804b06b42418025100e11d40d64025801e001400680870d3a037c41d8e5905b602e40338453004a0d0c0724025801e021c72c89c3001e0014006883b010e1a7406f8e59017206b4033845309ae137426a8913059a0b6c3ed82fd039220341c286ab0f521eac39487a50c06187440780250ff232cc0e64025804e00944018597189215cc40585290b0a2dfc2a4863b079a0db20e4c00f000a003441d80870d3a037c72c80b9035a019c22984dd09aa244c16682db0fb607241a8880b1b060afc3fc852b05fa200c129855f127e19b40b9807900f6144c32084a5101e167c1e4836b086e15242de86db1dd620421e4c02700420e941e4866f1d0d0f26391864f0e510d460078e59010e1a7406f80b9000a003441d80671226072422984dd004e0084401869306ea0d44129855f03a21fe42ce893f074a05cc03c807b0a262c74252880f02a211042f0840d07b10d466ef80868393021c34e855b057d019e043869d01be003c002800d107606b416682db0fb602e4222841d0842270c15f82fd0392135426e844906a232cc0b987f901ca01e403d8513094a019c02881d30792338c34987e887931294335841d10061a9430187290cde11041b583751016) (q (ReplayFast.packedGroup 6 0x27ac25383d70b7a2174452888b1a06295a445cdf50bb521764f585bd15360f5c25386bb0db225844298899144231fc45087b30d261ac43048c1f14a6316a421c391071610fa41dc31517dd128603e879b17aa0a2a0d6c599185501be0d684a100de23a42cc8e8c835b23940d681c110b9175e3378ca080df01bc46085d70d8228844728045022631fc37086df0b7a173c3da848b0cda14a4413c3751169175e03781ad10ba23041fd88428b730a6c1468070842321b40f08a35132906b603781ad11d2084442186c103e6128411488c10dbe17242e785c10dc212ac3d987870d8204644ae81c4835b12840d6889f0422210c14c88ef0a9f0b641fe449b8daa23b2108c06f123e01bc36084a1035a227c1778113053223042de897511ca08ec108895905da23a437085cf0b823902197c23b04be1674103423d958604ba006c045001907fe0dd85d7143506b603786c1117e209c4608045035a0b5c4458a37093506b603786d90666262c3a2806f0d821b7c2de898b065e239402288e9047a128414d828d00e209ac45f8827066600e42a7834f066e222c17e80c9058e07fc0d6423d80de22fc41386c113160cbc47288e90dc21b7c1eb85bd1182263416d85b9040a00f411e8a3711b116e634c88e900de0ccc45f882700721b0419788e518fe1b8425286df07ae16f425088c1038e263c0f0823d00e601846948131060218b46068843090e226c0258c1d16e508f619986990072339435788e90942153c5f387fb0d121a1415887210aaa20ec2dc823c931f222c51b82ba8a9f01bc46086770a9d263603783331182081c107803d035a19dc02280390a9f34a45f38a36835b357c358854f0d321a04344853b00722f9c61c81ac931722fc41384a113130a741fe495b85623812197c32f00dd22fe45f895b11ca25d6089806f11823a624b2c3d50f45256e4ac88e900de08fc46086c11a522e444d0895b0602321c246895d834e0bb24adc06f18fe08fc4608d291722247c18085cf1819256674784a092af2f5c0fd802b0ea1254e2cc899e8d2b0edc0ef869492871664218493f8c0604ca49cc5850dbe199c2a48de5171e22ca499c59d142521d60c98d0a859f010c16744a190ea01bc4608651134232e448f809b091a06e4250492d8d0a361a492c2d3054e118a48cc2570c2923ae16c8a8688631a4c1ba8c2b08621102465c389004e1c821f2c0230d19096e48c81810dad084e1c38212846711d421b406f91d601bc11983e5097a1b4444f869104b61bf41798843015a1d04241882684b7227c1e3887504b60eec31888ca91db1fe473d8070919733f430046ab90161a3212dc4bd0da223a45c98bc304b50f96475806f04660f9435546ed8882167460846ab913e23b443a82f309a2070c4728b770fb21efc5cf46198d222fc421e43e5846621d41f28a9e8b771b3c01283c90b7503ee10a80fa87cb21d42418e3f04b50a8e39c8a7c846701bc44f88eb0d220bc4119885d0c322fc437682a30d061b445cf85ff07ca120c21c43e585320f9412042a3913e18645f882f10d221be437e896d0bfe2e7c119885d04520a8c445857b808a2892151c69105e21bf42de8b8705b20a8c4748a1911ca0dac2bd86aa8ddb23ac037861917e2227c1788691104e232c37c896d0dda23b64778842919723ac36688ed0dda22fe05688428ddb23ac037889f054623a430c823310ba0a641788a55173e1b4456c89ef11ca16f42c286ed18dd21661cf82068ddb23ac0378619113e0bc4151823310ba0a6452a8b9f15b2239447481bb08522fc434880450a562e04059888b05a607941028207073e10f2059cb3713ca07640598b948c33227c34886cf13c625b42f586cf13de210c119885d0d8e17ac1788299015a209c11d8211043a21b459182fd05cd0a8e17886910e7217d45ab8e530ded08ce11982a31a2e105e1ba876a85470bc43488bf10dfa1b440e088e506f6276a119c5fb1a2d01be475806f10ba08cc4748db5037a21d44608ba9067a04d40e088e50bf6105c36789ef0545105e4608bf10fb2347c151c843171a22fa119c2330bea17b44fe423390ba0a8c11943d38dee134417b42a390ba0a8c31883d311da2e8c3668389004e35e46a186191a2d0f4e3808333124a210c17a84d110ba2c4468b42a3808a2304119822905462fe41e942a3846618c434888ed17461b347758d7917e2186c46586af1a86216415184170cb908ce0de887480df0ccc02288eb00de1bb443a892d108624cc01c8233104d24ce2688c7b04b524b6376863106661a4408982f7124a27d45d086cd1b262fc2049c61b01251bb63768843053a17d43188691124a2e847758bf10c363672494c52b008a057c630830119c20cda492c333008a00e4477c0ad104d1bb62fa82f513de1b443678a2b173d0f4e42189ef0d720c145a3423391821e12037c8eb00de08cc42184d111d21a4447781f103ca111c4728585038621d41e985bd0bd617fc5cf82cd085228642cbcdeb06d632ac03343d38466210c037844711ca070c43a82f5066635fc4928742846701bc47482330c4e21d470d890302be0c040dc83d2846723a446088e5110e02ac70d815f125101be47482330dda165c421815f00dd165e34884d11356165a037c8e9008a386c2c08b7d0b2e02ac47786ff00de1abc17e83010e422cb430181a50352) (ReplayFast.packedGroup 6 0x16c02c8057090a11ac73384270072215a242c89910421ac42424899859e23142b788cd007206c4238820b11aa0fcc1f881c9004e15cc45e845710df06c445f88990032234405c888513c2164a42bc1c90c7215cc1c3843704ce0e9c0658a428d631294688448597c206c60d8848511aa1cc44a8456f803223441f7c3f507de172435841b1803206c4462856f118600e449c88cd0826070442b886f09ae25d2437c29d10de0064468829509e2269446a4371832e03c20d8c9510ade1a4c23f83750b32280424e81b1098625cc1b8449d892a127421c48c387620ebc1d6805b00b2015c34b869b118623522b7c0390032254423f895d0392104c28e806f097206c42ab856f07921ff445e87250d3625d673088d492bb103c261851c92b310643fc4951919a24e61d883af075a016c02c8057007224e45ef8585088e2f6a49cc039003223441d883af075a016c02c80570b7a17245ed81cd11df008c4ef48ed870e1c3a475c52101221472474c4c511cb104c28e48d988261982461c4ef1ccd230630c8875898a1be242ec481032e149a3f5c5c912711e3e35389508d531aa475242518d8e094209ec6c70279138e0f984e28a9b0eec2a641398d4604e2108c2d90421096e16a825a8e8b134450546a18d423ae223ec2d910e9084e23e8212812b064c04a400585a6001230cc47f0c3118be399862e8c7f018c31f473f890634f2036c73900d913fe27f873e833b13fc0ce419f89fe067a0d0c4ff03411d0e27f87428a4b13fc3a2441b89fe106a27dc4ff09f513e627f84f880df1494037451f8a3e01ba291c52300dd1486290806e8a3b147403745278a4e01ba0cac19500dd06660cc806e82ff05fc0374183830601ba0c2c18500dd12ee25d806e897312e4037451b8a3601ba0cbc19700dd11ee23d806e88f311e40374419883201ba28cc51900dd105620a806e8827104c03745158a2a01ba278c4f100dd13b6276806e89df13bc037440f881e01ba261c4c300dd1326264806e8817102c03747318e6201ba263c4c700dd062e0c5806e831f063c03744cb899601ba39ec73d00dd1206240806e898b131403747378e6e01ba396c72d00dd1cd639a806e83230644037473b8e7601ba23fc47f00dd1d4e1e48a108033006416788c480db1cac39b806c8033006429bc1c110ad0b3e01c8446803300e4223801883630054009800b0f4100660d8806f008a0b3c2418821117e226423488c500722e640b4883d05e61d4c00c853711091d4e234806f07e60fd41f888bd08a226f43348c1f11a90b3e0d8806f00720b3416788850ea6226445f882100860bfc1a7826b15a2265a3a9c2cf110a06c403788c500720b3402281c310de0a64178853708e21ec4410453786661d4c4668537041623523a9c3f307ea0fbc2c28bed0a1218ec5cb8cf2859f06c40378039059a0fcc1f883ef008a07c40f28753059e0b4c00c8909117a1a445428c890a111d4e0d8806f113200e416688bf104214fe021853e8363011410581b08d63161431d46198d061b3c30c463986a20e1c03345698d261ac2242c04504171b1c5c14151894a2f8201cc0390a56231429483f507de1a4c1ba8953119a160431d85bd0aa900e60228039118a15f431c4039808a00e446685810c7100e63a988570b360fd41f880450ad2071c0a887011cc2082c242885d0071082e410820b0f1e01b2105c7390fd6230a0a8c78f00de082c4108471117e226446a873300de2f842528c4511a2247c1ba85bd02a122fe2388e688417166c021885d113222fc105826b05ae0d3c44248bf8086082242ec2a711d512162428e3e8fd70bcc056883c8f1f1a4c1ba8ee308fe33340104753808a160c31cc3f107ea1582274cb9918d612b464c428988e205d45cc833d12620a2437286e10a2631ac3c786bf07a218e474185da851305d42388045173202a419e8931049212b425388231d0a1d4c1da892714a63a0c3ea879d0fd60694144861500aa01e405f856901ca113c274482388e2080c25384ad02ea2e6419e89311d0a32043af8d9a8fb323cc3b1c1c110c91bb64668b5487f327bc5b083f8818736b437c85eb13ad01b6022803900da207406188a70d2202b441c84d10ec60bd443581bd0386214c45087d919fa1bb429c85e7135e1d0c37a46ed8d222d141bd85f90dd91f6636787d88ec7011401c806d103a030c45380ad107213443488b111142070c0e0886b10a629645e0804f10ba04bc096828d104501b63b1806d117e298a036c0c3118201bc3b1817500da2402460c76300de05d445f869109a2230443f82f514b21b3c3688d65067a09ac42e48c18ec601bc238817517321e1245fc06f0ec6227e0ba806c90bb0bd452a477582ea11c419e827b173232ea3b1c04500721d8a061c045007221740618763940e20c22d2ca9b094e12b45938c74818701bc238885d02ea01145cc80a9067a24c4124889f0eea1aec54d830b061e1acc4f589d3094e12b473a85db017e01e42d284db01ca030c3b987630cd91dd6037847110ba05d45cc8e37117e227c037885d02ea01142388b9901520cf449882491cea02fc03c808101ca144c25384ad0d820bfc48f888b0eea1694225866c917f01bc42e83031261227e037885d02ea11c45cc893118fe080c1f6485d808a00e4454889900de207435d8b550db2258442980a91536)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2242508c22905ed21d63488874882b10540384a0f8e3e1c8c3fd82691cfd271613d826d071925964e28964941b10ac1bb836683bf0edc0ef86389417071c0588dde940f0a7c02949e988fe104c293430b8d221be2024c049102a02e44f2422f890213144a2413789022b92024c04910961a7418a891f13d208bc4da4049809220cc06d8c17140e21240368137032e0b641538361166e0bc40e388350386081c2cd8844826f305c34e88390616094409b4a0781b6305c2628481140e20e41858dff026f04dc2704a07832e1cec29084d509c1012647c8c17088a1a7450180210b0618240e889151092012429588450902104c5844a03888e22aa386c30b06751b161c08c2d1bd51b0e2d186de8d530a9c1ab4669852621b2226c4a51405100e05880f2856f100c286428b838e0adc62a80de83670a2c0d9874a80930afc22680488c27010c24180f68abf1ce44b1438589b611ac34e89c90e1a19a415d845104aa157c35484db0d3a11ac4e4870d0576095433484510abe071c301838101be15e41c2440380fe14221c2c05509b611ac4e4870d13da19a436286c308a2100c1c285090f521eac1f887e707ae190c30949f98e7a065c1af49ed89b602fa4f3c30b001902463018739000a02442cf8d0893bf1b1c34b89c910821c243018b0103ca15d207fc2d30e76001407f818513b7211c1ac492986d624a24ecccff057d1fa605c80b7071a0aac3d587e881871bfc06186f693af00ac76249d380da2d2417a887f13a61a3c70c49d393a61bfc26886f493a717b42fa8ecc939f104c0c584810a4d26de26089b6939701b43a141ff8db207fa4b2c6df0cce152437280ab12c907fe0e181ff10fd27162ea85c50b9212ac055888a83ff24043f588ff0382219c480822903fe267e056883083ff036c43f81f301563a3c0ff88f48f8b296c611463f8b3a267a1d5c59f08260eaa28bc517019a18fc3e249bb87e238724dcc691098a1bd24d7cc3f191e0e341378307066d26b615782b10fb526a625383f4934f137c26c8b530b9615ba0feccd90f8607f41c642e785ce0cdc19c80a9048a069c3a787c2934b0bfc00648cd8afa23324d1c045026219b404e874d0e960bb4174824f075d0f3e1e78336933318245bd863b09aa0ffc28e418f831e01c24c8c59f13cd263e2cf82a70aad2636039878e9317132437a40ff8ffe066400240fd81fa03fc42b4983865613c439142618296098224bc351070e125a4bac697151d0a46148865c92e706140cc807092c7016c5e147c9896e0fcc3e443a988260ea24aec41900dd0d3e0c8835c845b0d3c19c807d04590986130807091b3167c46c49578d5a13bc39143bf88960efa09dc1b50f6616a417682e70276026c3a64951808a3aac66c4535808a0ed2105c1f104150ed61da88570a6a2bd249dc3d70b46115a49cc3751253131c68845538d2636642a94927885212e4483491d86ea25fc500891b898612e46b247af91fe01b4056884d0f221eba476c05b16ee1efc00948d586a2109c47647a7895a0db61b687a7075918b6398826b05220cdc2788c0e879f0cf409a85d10c7a0f3c12b862c91a317ac6eb40d997ea251406c401980323a122d2c0190b49222e00c888a8943006425043fb80320fea006c019001907fe00c81fe919f00644ab47eb80321faa07dc01901f5233600c8928918b006472748c3803239d245fc0191635045e00c81168f4b00643d246b380321aca3c2c0190f090f3e00c83ce8fdb00643f643ed80320fb245ec019127522ce00c8eb4885f0064217489980322dfa443c0191d31221600c8d0e8f7700643dd422d803208b2316c0190c5921be00c8e4890af0064493478f80321e3a41ec019110d208600c8c828f8700645ea4137803204da3dcc01918c11ed600c891c8f67006461b44e580321392204c01908111e8600c8d2e8f0700645fc452f803214ba3b4c01917a114b600c852c878300641e0476580322daa0bcc01902f11d6600c891a8ea300646b9474980323532374c01918c91ac600c8c9a8cd70064643461d803232422edc019165115ce00c8c2e8adf00645af45378032304a242c01916d9115e00c85da889300643da43f58032258a1dac01907690fce00c874887e300643e143ef80321ee21dcc0190eb10ec600c8768875f00643b2405d803201721d6c0190f650e3600c8750859f00643c142ad803222ca155c019147d096e20785268417079430e41b180d60ab20a8cb450026005400583b880b71a0436786d106f622d436786d106f61a0c34786e90881016612d82aa80af0d6c1b08321100d00e620a819900dd0066022801906ee06c402c88bd08d6015c344867307e60fc401c83b7004a1e841a0805b104202b441e8109119e25ba02dc1b1090605444a2401980b222f402b86870ce600646218820803300e400c88d103620b3c462846b0ade23341f983f507e2115c2d8886f11a9016602b80590ce611d44c1405988ea015c33d8039004a0e1c22489c680af0b3c462801911a2015c1f788cc80af0ec402b805b00b20eb41d781b1071a11ac1058e668893125c1a0420b807207242b9820b004e23521c6c485059e231429b8039039206c400c88d107e60fd42d88b9911aa057401384490cd61a942b9838d038e221415f88bd0172080441044859272233444c8821090606c41d883af075a) (ReplayFast.packedGroup 6 0x2a452382e70d960ce419b81710cd61d3412248cd8eea2004262886b10ee233443b8045015a02a45c88747034e0b9c19c8337136a0b94365887f02061de40b88c7b075e09cc43d48cd80b60bf4182887f0d5e1cb44dc872309da19a2400c77510d6213c238817507820cf443f80ad01521abc41a8b910672134417e8301100207f4464c43110ed2006366887b0f6a01b459c80be8eeb213c43e86c110021b8425284310eea21da400c6c108fe200443b88c90dc1200605688868eeb06ec3708dab095a129c72583ee8ecf283421d475789aa136c262847f0e6e23920efc2cd03bd1c5629d863e87cb1a3c1f246b7870e10dc4a3815709f519a62f38de084cb12f450441db819a11dc67c86b5084e317423081db148a288c28b826502b2290a1b8c48106e117760c58481098e1482050c0a1017210922d3c73d12e60d7a20dc68b0cfa10ac2138bcf05950ea61788d5a874b0d7c1ac819105f50e8e262852286f30b4c19087ff108e2a4a162c59f058900c62418377190a00c21a4c4ed0976148a074c03d006e0b5c5f387fb0cee1a2c40582c701d210fa028c1e503e200cc22282d717ce1fec34482c700a22372162c04309020ea2122c24505c903d601e819501e900ce232837911b600cc0ee82af08360b12019c37911b6070c2ee82d700660ac45f3803d12ed00ce43983a30bba0b5c1a483630066081458385b90ff623ea019c8730bba0d241d182d7051a0e94420889b0cd203dc1cc8032874b21cc1d288df03ca0de446d81a1113a23341428df111990e9616b898887470e941d1859f11bd0e8e1d1887306f215ae0e188da8747177435782d7074607944ad841b0d120abc02887ef160e1fec03880c90ad5106e2ee82d70d5e256c1a48be71a962c1c75087ee87470e8c0d0889d00860b5c2408ce90b4d0e8e2418631074a010c40082d707461adc4208ec915d2106a35bc1a1113a0de446d8623840623321d2c5dd0c460e945f3462380860de446d82d70c460794106829b0589188e021802109060e9a1d2c6770d160ac41578c570fdd0de62ee82d7008616743118b1900420e9446f83790d6e2f9c3448677056224cc3f743798bba0b5c1bc880b17ce34fc030888e874b177416b80430c4600842ce8581041e09ac1d2837910161c545f3829b10e50e961d2855107fe2d0238ac5dd0d5e010c0d0889d05ae167458c837910161fbc0628971059519a616b88e68bbb17740d0889d11c6036c6e645dd8342227462888e2869300dc01e83490fdd169e0d082d701ee05740ca833d00e20a346954591818a0ac416b86af05960bf4693428d851a37ca1a4c2af17cd0b8e3638c1e858b070c4394211832e120407b41a184220d2416b82e303420d7c3ff82c51ae9084633482108693120c1a481e110da0b5c23e88dd01e10d2616b834919e911ce26d899c8737125427c42e380860b5c4238181019203b20d0c2d7040a084401e8916826f04dc47e8053034220b40758a17098a120419841a18f0a03ae075882d10f604dc47e8053015a212417a81a116a21b4443a8ba3023b1b1c08e41a1826e23f402984c50d221bf437d86b91746047618282e681d7014c240813711fa014c26280450e822cc45a889b908e62e8a029c13711fa014c02d81a1105a03ac171887b068e27bc424816f149e24bc124859d02390b8e0d0882d145e014c2ce80ea834304dc47e805300b605d419c833d049202b442484d10f32347c3ba887a81d704dc47e805301d63b5442440eb82de293c497824901d604764318799081103ae49782fd149e09ac029813711fa01d443d89a5068e26c44488d5f0d120b5c49a87f480eb02ac515405391e2070c478805300ea24bc527824904d62694448813711fa1a4405683c102be070441688ff0f6a218c672807317ce1a2c1588c57002d01d64d2889110f604dc47e833310920bd426883c1038223fc43181bb0d9a1dec5a88741085228645dc85b900ea202c0048e9300363b6c0f081a101d6081203ac13711fa2694448884910f60bd4366877b16a21d042348429090e1abc348804511a61a34416852902ea02a433689a3067a1c543b38079017e112c07240538d7223c409b88fd038621ec02985bd0b4e27bc424816f149e24bc055824919b21e6c3f08cd70bba01d425782e30239014e47881c3134a22440dd8adf0cce04dc47e833300a6212405585910eae12a425786c907dd014e43d86670d7223c417a877b09a236e45a887430e8210a450c8bb906d616e42a4857900a607941cd82088b23224447881bb15be070402280ad02de293c49780ab105a09ac1248cd90eae2a246ea8c6b0f5a1524235838306d6237c2b28590826f1b0409b892311e228fe3a489510dbd248e3608a3f10c616741ba89230aa128fe36081370dbe1b8453a83d7094e04ea09bc1371092131c51f8a4188fe0cc2218c59d086128fe09b8a3d910e23c251bc4c3120d04de09b8a13815a20b229fc195030601c209bc4810a7e131c0c5833115be04dc16b8a128a7f2694448853f145e2594518caa3123d25960218465194e0084311453f934a22444248a310a7e259451ac29f11e125960dd896494632124240886315be1a4c1ba8d01055a16f46138554940f10ac1b3453f8af2281c29f4a2f837a218a314ce6b09a618a2515c79903721d3c4e28750942f070c4784a13934a)) (q (ReplayFast.packedGroup 6 0x916318861710fe138c43588771c9627f44bd859f0f62206405680a9106a336412286c10d610f961a883e491931aec4f585c50baa2a6c4a8854519de0eb2413c5730cd92006213835114711f1e2e48585191516b62138479087916ae23f892689bf16b42d5402d805a38920a2c0b70272137c0a2470f907a386c6ff83090f711ade209806e818f120c06382d9109e1c3c25286b68e1f031c16c884f09061f1c35bc43b06ea2dba1c7c3d90e51031e06384a50d6d031e40084270312120c07880c701ee10ec4138bf5071e19bc1ef870e8d6f200470386b69003062424180f101ee00745998801104f10ec093837706de2d72400c4a50f8f134435bc9a110f91aae74480f081db3a24076424b8c76092c3ac46718cda122c3704617803a15ec43446118cee311a2c9c6871169138e00e89a510d11286390815909f112662a48c070a56185a239c06d12c50916263847f048a0cc44fe42458e62131c36c801d048a273c43584e31031118e35e86bf0759073e31e81cf0c750de605c8dde83eb1dcc14181f5075e030405e82be83ef1a742c1894881c7016c66340a5829201c200ec0e3003a0bf4170887e810b07941668378803b021400e887b014a21f403681f703420f8c24c881883ef007443d80a510fa01b44fe869112c616641ba84cd097a28045a140a5803a038c43f80a503ee0214199897b10f60b4c23181a1103216f4022859f093611cc43986b515ee28b43e38d3100763b0443b449b8e7a2362239c46f0b7a1aec60f84db0c06168c308865b07fe142428883d7094e05cc5c28bdc83ef029400e81f713f90f9621384750d6d091639e8191098e27a20fbc87b0b7a3afa052c0e313d621fa00ec0e310fe007443e80a519e221da052c0e3003a029443e41cf81021d62052c69310fe02941ba83d2803b038c00e81cf0d0e10a43348826839f021443f82450942126c348804509ea11cc3e3837f039e1a2445a8a190cd1073e02280850d1a0f9429485810c12158c0e381a505920b4416982d50162213c40c81f7039e11c40728cb302c619aa239c08505621a341f285290b0218242b181c705920b4416a80b1019e21cc484847289eb0abc50f44a18d22131439d89bf0dea20d433480ad08522064240843c89371a4404281f10d6a160430488730d8e307c262873b137e1bd441a85bd015a26642408818878f1cec43a401d81c621fc4fe808510ee1614348804503420b4c40c801d0cfa07c435a860910e61ea423782c70162267426d84c508fe10f200ec0850342206416988770d2209143188a2d072a1a2c15887c7015a20d417984d10ef622bc45d801d0c0204bc09683c702fa0442122c0850d0a19e4122805b10ee27f416983958c563914164424590fa328c4f0837510ed038e0718245010a068440c887b072a21f44de8499815a20d21cac6c10dbe172443b89a106f712942184245848a038c43d884f06f60e5443e8ca310ee10d61ba816a872b105c4fe437b90f61abc3808085168610a436a837b0d221cbc25e8d790c0211042a5837f0d550dee21484870d5e011443e86c103821b7c43b85cf0b821a4c0b583ad195e0dfc6c584351016027454b8b0a848b0ef41dd8085048a213c1bd887d0e5e372c567437b93fa0dec0b5424581c621ec04281a1103202b441a89bd099e21f43608a21119105ae36086930dbe16f41e940e382d6038a0d5c7330c5e25cc29140e3810a0e545a1824501c621f40d5887706f617bc1e9c9a1094a34ea0d5c0850356164c34086a50382213a1cac7330da62a2a0d5c52b01c621f431883cb0355091607180850e660c8c3388693133621dc30d8b4307961ccc465852b10fa18c40d5c6c1008a1b7c2e2866d013a2684245888a82d7021439986af06461b543918d2109ea126c36b816b03561a4c51989fc835705ac357808506461ccc36a872309ea1b5c24c8429072905ae0718c4110f9038e04287330c621c0436681ab1336186c122887701c613d40e0884f05a621e2071c69116a22d0c26686f4810b0214071880110ee05ac36086df103221ec2de8a4882d71a4c1e9887a810b038c042816b10d50f4e43e834700b601b41e9896282d705ac181830117d2391c1c6416b86720cdc723826f0941038e43580851766162c5d78ba9026a038c0fd8bcd04a605ac44dcbe90cd505ae042886b1766162c0718ba903f6094c5d78135100221dc40c816b071a340441a869306ea3b542418331087e21f42528a730ce905ae5d7817702d624e441a40e390d602145d78077175204d45c6838d01c61d7c0164801838202123d4c1c7162a079230ac7a90c29135e39884d68f53095c12583368eeb1d2c3d48789070616462b0856504aa075a1e0c0a9034a3752122c87f00da17b46e58d791685021642782451032021443e83c10d820b5c02184830dbe1724674887910f5021642782451032021442783c192ca21da042c86b103202143cc83c110fe1a4402184830b221dd434582af18ae1f1a3bac2d710d62f9c69f8073007a03dc0ae889b067220d4182c3010f71021640c84c509022cc440c886b010a21fc1828c5110690c1643581131b990216348822f0902131416b872d10ea0bdc46b85dd03161a2c1ef80f7010a2f9a122c77510d6200446680a9172206ec0b882fd060a0c0443f81fd0d5e1b3439689b90e4613b45a841719722) (ReplayFast.packedGroup 6 0x131442e8215092f0bc400e8091092d21a60e18497837a20a42188816842b131410a86f910522cf42ff849690bb131442e881d0be21bfc41886f5122617ac43b485d903a17c437f883110d220b442e86f50df216f443d858d09da21f400e85fb05ea20a440a887f9c3620f4182c15f060921f613e892b1206057417e85230e4a0ffc696487b8bf217fc43bc49710510856071821510b90996348826490d31cdc43488310be220742628b57003a258c3934873837a0072434c4c50d9a1cdc5e1882910d221ae2fa849690d31cdc36689b8845b0bfc116413b895a04ea42ec4bb10b9024e04980a690bb13242c64411882200720a8c5e30be605422d2c30d0d761694462876906790c3635d8d33061a0cea427c47f120d20fe5c3801c907731fc1fa48358e2a281a0b2c9eb067a173c2e0817702ca2ff44d48a9a9013038c10a80a68be331446e642e58be20072126c311132e093417247bf8906298c418445b84fa019422d47bb915223fc03288308f43131437e46e98d322982373c691099a3baa362cb89182e1cea353c41310b9161e49083310d1610ac21483e7112d0d9600a800b00260d92155c3b706d106de0e8858713ae17240db82ab04e2182c31e46758d4e32b2329c05b12f118a62148ec30ce9185e2e8863c8c032d2c31d42178a62085a2e1c37f0ed516d634c8dfa885b10b4315420b841607c40f2842d114515860cb873506bd145e19b827b19721e841dc84ab10de378c1f744e588261cc428e445d993e32d427284ad1cc900fe066866f0cee0b546c389d50a2e00fc3ff441f895a2f8a20ec691098a319c35684ef0e5a251c1c5851c856f369415b83ae839714cc0e58cfa873f2b7400e43939012007218dc2a100390a8e26682a280930b64024886d064a0a4c1ac42238446088412f8086819f0bc400e4009908a0024651884a80132114004809185e2125a004c009108901261ad8361064e211a004c009109a1cbc36681c3002f007434886f913c60432004c009106e012442083150d8e1a7458082bb11f2071c30185748013068440a82d30386007414c82f110e203fc426809106ae033c0048016819f0b4c0d081e503e218ac1638a2d056205243ef8d550339024617e89de802f2c5c0e38206801316742bc80ff07521a7c54e86c701220b4c199800911e221143048b631702307c17e88db0d6a28b457b87dd002e0106114812c802f0ccc0f9801d039e0a646d34009812215e407f83a90d3e1b1c23882d3066607cc29581c31b5e007420e82990b6a21241cf860f0012237c26d89c9083e0bf41ab815d02fa0634175851116ce1eec058831a80130a6416986b508ba0bf418f83210ffe1c2c004804109aa3a841c980cf002d117635a829905a60d5c5168af7101a005c0f08d22873f14ac2bc869f0f52158460f87070702237c26a86b508ba0e7c10245b58d3e2a743638609170231c42718c1f039e0e0c3d5889881230ea434f82d30e720a9c1ac82fd0ffe1b1c048870887530b4c43881a110620ea41f1c9d314c50ea61698871034220c453182d310e223fc2c0812311ea3b3429583e302470ccc096805b05a60a642fd8c230752048c41f43e385a621c447a83e30d2216d42de86e70a92312c1fc45b589a21a442d9c3bd0df9164e23c89468ad7137c1f844a18942144a271c4d918b112862448510892305940bb83ae882b095c64641d784a6075a1f5c61b0942300a0aac53d0712009c1a18155108e19621ddc05b0996347a1b3ce5d1165063e0bf818e85ef0bdc1ba85930d260dd4220876b12bd0bde2fd82f7025b007409682f309a206f442981c308622282083c6c7020d04b6268812d077a36e2096c01d025a10542718619082a13442d58616825b04b41dd836709c600721ddc12d09a2007439c83bb06ce0ef43bd8601142e13441de877b0b6616d44de83eb0cfa1a442688a6d008a26f40e188f5111a236c363846b09b61b145bd81bd0266079442f43eb877a1a44536844106ee194c405868d03e2070c47a82e311b50ef634886830d9e1b441a08440877704b41dd836786ea0d9a1ddc01d077627342b543bb937a007460b8e1886df20c460b8824825b007409683bb077a0dbc268847f08750ef64e586cd0f7e138a1ddc69109a212446dc42e38c120b8a096c36f0d220ef41dd84d1088222bc33e8683085618a43bd817d07d6044409644918df61a0c45d431d8c120e0c3d687ab0922277431e808108020ee418e86e88923170c2e98c3518b20eb210ac6cf1209027e363804513ca0ba410a870b153a027c248874c90331ad427a46698d8e20ea1b3c4d11da22ddc3488a19088223b400a83668c2f1efc5bb8b4489c7070c45044978386007220ac691082905160b1831d0289105639d88c087cb125c1f2424592e6148429384f10829031e318897b1b39007630b887f09c621ac063887d0e5e1a4400e83751b9628643348c0116850076271886b0c2e21fc063887d137a20d400e88690d3a02b440c848313fa0b640218ce901e6211c05889d8818f0074434824510f6031c37285bd0b9221dc3498375088e15542a88c270b3a11d442740c7848a21ec63f84e310d61294439887714421fac3e381bb0d7e20d41ea8857018e02a440c4873803a21a4223833112fe10c4427c48310e6213c40c88cd81723612122c24506ea16644a18ac10aa1))) (q (q (ReplayFast.packedGroup 6 0x6dc42684ab069e31fc4eb8de51ac506de05c88e3098e0a8447f81b712fe23d2150c19101721cf43b6427783a20afc058891506260bf459b8a291d3a180c161834f06de374405c82ad0542007465c88cf04ee2b321b7c81d05422f121a7c6c109561b7c37085a3096626ea161c60303a218144e0801d058620741fd82a08587270400e80b10172275c15682a1095637941fa42ad913a109c23c86ad09de1182150c7350e4a13bc278880704e20bbc1a74271902a02e44204225900e30820fbc2ff13a107d60da836e80f70ab403d844503ed04fe17b8874823735f405dc3750d2622d42eb88b10bd2161a03dc07b027e15fc08d858303a207d40fd8279050202ec11241f5823601ec15680db03a2160c0fc81f5005a1d847104225803a238446d889d05f21a3c02d873b1aa104fe08d813f03a2160c15680db00f607e40fa863d0c82173c2038761005907d61418224827f0ab42c181d101b6046c48a869d127a04fc0fd842f0eee07d42c181d1023607ec05dc271122a24f409f8283071a02ec6c5411b87c2008408d41f781b6074434e81f70a660dba08dc8730a5201ec15681d10902104c5848ddf122a07dc2bf813f0cce046c450873d0541046e15680db060e1b84271811b08110a8603d82ad0586104c45086a7054212e42618ac71bd914a62bf88f100f60dd42d581f7037a14a4272c01d116a17a42fe8bba87c3008403d82ad07c223f424084130afe2c2447943e189ca305447f81370afe23c41f0887289cb1394654807b0b860e542bf88a08b8701ec1568737098a1a9a272c4e500f615fc1ca88f489cb170c2fa801d00f60ab40df8ba5090212ec27684e48b8701ec39b86ff137116264d9801c8acf25fc470455b91b623cc703884488af07ec3a78cbf071901ee03d81f70a66074434e89af1bba1d3a1a3c9f30a2107d604c80c080f7115c0fb85310a66199c29481d10b0624542bf869d055a036c6ee8d8b0e961ac434e8ddd0ee6030460b81bd003a01ec1a381f51dd20f8647e8d07114907d648088a907c223fa03dc69d00f609240fa445783ee199c2bf82ad01b6115c4798a7509c5115e48a857f08ae0bfc450445788ae15fc36c8583122a0bf434e81d10ace0e040fb8531127a04fc05882ad01b61cbc2a5853d037a01ec1e8c2fd04d60924141835d071a0624680884480f707ec31e864100f60f4401685df0f821d7229ec72f11e214f42ad835d05422dba2adc6cd10da06043178d21073619bc4fa454b85e221ca29ec6ad19ed115e2bf82c3982a23d2156c2ad119a0ab40e885830d3a37440fb85670a660b0c1c1439580b61a3c39b85ed12c616642098657099212ec330864d0cf63a2a156c2ad0afe20a2156c395105e138c1fd84e3072a150c41781f7037a340425586670a620ab4717845689c7361404c81f70a66286a247cddd14350e562bf8829122a06f418a8e9d003a20c4683881c86df377461d419d8cf2067218ec6af0035087e0f8801a842f14ac30486a318e2243c2718383063a1eb43d5879f113218ec31e8405050d082e10a87010036206c1b78427062a1b1c23a8a38833b067400e805b0e4d0676366801b103620c4114857a82932cdc38481c7127d024e17889e31d6d006e049801d00362a9a049c093103a06740a48828833b016c1ba8c230ed6029a0a4c01b0a862b8207dcc230039006e049881d00360bc400e87270126207400d82f3102a0bc400e82d30d22011410a805b01f60ac4215868d126e029c239882d02921104418854b0e5e1bd207dc0fb105a01b42cd8963091e029a07dc093103a006c179881505e200741698045042a0524418872f0646372c51687f70b860dfc50c858c8037024c40e82d3008a08544388831003620a44048739105a03ec0ce801d025a052440a419d80b617ec14c8c2312fa08ec053821f0fed0526363813d04a2082c3048581042e06e405584e310ae174c30040fb8126207400d882900b60ac42158937014e308c43d401b8126207416988711062011400d882d054e01b44088359102a0bf43ff807301f626d200dc093103a0b4c43888310d8e08540f980450b0a2a745c081c3003a0524268801b05fa1ffc385870900e6181c3ac89a680370a641698a2d072a0d5c15888af101a1fdc00d828c829301140e1801d05322e0454e82d303e60ad440a87b9136a06ec03980ab05fa37541ab8b17033a07940a482c681271a4404944a984061e64137c75104e60e32049c04504de2054268832d0be220c404988171c5a162441688290e563112196c81509a217c441886cd042a1e64196882d040621a400e8b6113de0bd43a285bd0bd620a42c681bb1432286c1b5809d01361524333852c865b20c43958e6d188a21da137c5f110621b3410a804502de09bc049833d06720bf41248303015628ac00e832d105a1cac2fa87211af21b9c30d858c865b00740f9821502de17c441886cd050a1ee41dc88290e8e189c29981a50ac6180c31b86050e52135428784a9095e0fba049c093105a16042c284471051024e2bc85f110621b343958093105215f42ad853d065a1fea049c5f110621cac36683330bda024c4b1426f842a05bc40b833d067209bc1818408842b217410a487d8ffe0d6242ec72d0e7620c424bc5f1103908563488214885b02142164215898a217410a84970df521ee434801c842b) (ReplayFast.packedGroup 6 0x7434b812d136a134434882fd03d2106c406843d03c2216414641f5806e20b40db88ff025a044c0fa81f7193e2a6c252813903be224400e880f03d104e60548315020e04e4652874c83ef04b40fa8333022606440ed801d12f630920fac1b70db213fc0c884c711fe04b408981db003a07a41778891025203e408341e9866600744bd82ef06ae04bc02587fe836f053c4de81b711f9076e360891f0dc2171c2ec8651091a11220dbc1b7006e077c41641b7866606dc096801d12f60bbc1ab87f9009608f20dbc037105a06dc47e8137114a20340c886c10dda00741778037105a04dc4528293025a00744d0891f193e02a425685bd1116340c19788f0836f04dc380812d114a2e2c40682f3064a204a09fcc9f037202a46d5886f06cd04b60a782d311220ccc0ed812d0d2208a409f86c5139a237a09fc2f3036e2d4409f41db91fa00dc41681db003a077e3d281b91b55076e0a782d3112200dc416811305320bbc0ed84c7032204a407c81df11be16b43498a3c83bf270c08382fd11fe1cd41ae41db84521b0401b882d0dc2327c05484a5095a247c4458d03086223c20eacaa313d500de01b82d9029f04dc452409f862a027a01bc483026e22940c4847d01e203dc09b88a5006e02c40a782f305de23f400e8137114a068444881131c62279417e831311fe075439a8561108e13c42ee41d5993e1e94328877f1531053e09b88a50342224405881891c620bf40e6835707d2053c42341cd85de231a0dbc6d115d506ce329801c829b016c3c0413f85e6354c37b86cf0da22eea08dc2d900d6060443040e18e5e0122065c25504ae265a00cc57d0a56340c00c86e50a923b9c3d34019808a11c468181bb08d617242ea8a1b119200646ee87ab12a207541c186bf13761ba2061c4711036032c42880c311260a7c756888c8187032c42880c308d62224238881b1c0e03846a489ff111a01142be852b106e06ec055877481c31a4453640cb88d62224213846912422872061c46b1112109c238881b08d20e1c1a884370426032c03d885101c21fcc15580c3148607a431c8133073a10341f2843a81c313ac50e40c388d211c440d846b111201ec42880c3039a2872061c46908e2206c235888900f621441c383a706ea2872050c239003901ee1a88213070e010c16681df13f6200a01fc03310b6109c066803f18ba076c51d89d480bb22040198852805700ac02e80db01c1017634e80c314ee017401580db03a224541898a291d3a06f40da81c1003a07d46ee844508d6008403d88f30906046a03dc6cd00f6228434882f7170e120c1ba8629087d01ee34e858303a20afc058891505fa01ec3018d070e5e152c29e83d10e4a135422b405d8056074448a8b3703ee017448081bd0382007447a805b0f8a14e424180ba80bb00ac06d869d03a2030c53b82a080571a742c181d10186245418982bf166e28a403d814d00ba20c46e884710366240436080dd04ee0284280813f0dba168c566802b01022ffa050c0b9068e144c25087d30fa212b4050856a8367074459b805d10621a746e88583122a1ebc4eb8d8b0a6d01760a6805d01c31a740e882a080bb053434e858303a2030c48a831305fa0afc59b8a291d3a01ec3018dd108e206dc39284d504ee05cc070805d075e07ec3ce81b304f2089400e86cd1caa1e44138427786260b0c09f83af159a1de41d986c90b5e2bca0dbc0c30d3a074415f80b90162245418982fd166e28a474e807b0c0606dc26a82770d5a1ca43418475130109de2388583113a1ccc39788df11c218144eb86c1075e0ec420f83f10faa3b9c31986351b7a0d1a0dbc0c30d3a07446e8814d0b06245418982fd057e2cdc5148e9d036e258439982250b062454061847105860bac286869d03a20afc05c8dd1145201ec09f88fd094e09da161c02b017e2ffa13bc3130a6e0fd421284de844b2584238807b03a2160c15a815d02e6038402e83af03f61e740d9826b03e6181413c86370c6a0074284822505de2b4a112c84b1dce12b46a7414d8186245417e869d03a20afc59b8a291d3a01ec301858314ee053440e81f7114e02e4366889d1caa06de09f8b8a829b030c53b814d035b02b4417414d835a030c48a82fd00f6180c366872f1caa1c84392866f015a07cc15a87110df20b7c1cd814d06b506b60e88b37133d04fe0e889d70fd1030e48a82fd0d3a074415f8b371d3a01ec30181b70186089409f899f0d3a0afc59b82770e4a13bc0d682ad815a0852112c2fd103a07dc45380b904ee1b344ab889c827f04fc13b872509de09c44de81ad9d2a20ba09fc901109a1cec37f89be818706dc0e88915166e3a7403d8603018604fc0d68901109a1cec58f82f301c6297a0d6c07b0c063a740e88b37122a06dc061813f032e0bf413b8725037a13c400e8225100e212c2a5835c827f0bf40fb8839114e09dc26586cd0e4a1c84276866f0dea06f463b40c3836e1a740e882bf0162245459b8e9d00f6180c2c181c1018607dc45388a104ee1b3409f40c3837a00740e082fd03a2065c06182770e4a13c4403835d0a9623cc68084810a6e03bc01481fb050606b447e40c392021cec2a58691018509de4b68735114d06de34e81d100f606dc06d8b37145209dc150c1b5091d09de1fd834e836f1a7448a831303a20afc59b8a2900f6160c13b883103ee)) (q (ReplayFast.packedGroup 6 0x144422800d0a5615f434c81c1095220cc0dd878b0e9e164404b80a90702205416b84830086184c674819f073a00c41e242af8b8620dc42586911072014442281f700da07041158833109a35e437f8eeb01c61abc3328ae307d60bf423285e5067109d64f586bb0e1225d4244893a805b0e343af809d0132160c34c8baf050205e4235845508a61414537802c84db06d45c68b91113501461ba80510d2609b43438539088205ac332426d8d260ecc17888b48463071400080ae82c316040aac27d079d0146028884902aa058413684a50462199413a80e8846320e400686991972327c37086e50cce176411883f1066e0cf420a849084eb1a4c4a5426d80a221242398435109505860aa8051109220e4349800d0af2160c4198375053e280440a80a902ea11c419c833d09d2212c332847282ab20e40b08155066e09b474183010f8509b602888490d2620540de8481106609b426184b91296264a136c59b0d2638ec4a287df0a76261c2a941e99d060e320b0c05110920e54425883906720cf4181826d04f60ee43d24155907209d4419805110920e54425833502aa058414f881482ab09b44e28e830a2d014641c8693001a160413e8903067a0f3c0ae81351096016c028815514221e820aac83908b60a7c074c1bd1065038e39689b880a316042de85e70bf218f432189930c12182c30283ff090e21345a5872d0691003600681c300a100360068051888e2112006c0e3109a003402885430b0a22b442482af0d9a0552071c22b107101462bc85bd0a8e23bc422400d9072280c41980510ce61a44349884b108a003441b8ca310921a9475d884c80a3280c419804501d21a24028884b001a117c41b88451192328c42686a510910146074868b0d0a280c41980e310720d3c42285c3106e079415887df045621340aa884903d212a466c80a9102a0b5c17a805083d3131439684410dea16e41be82930216264c276880481d303a42e18836801b20e45018833008a1c3422f800d109a211417e83070376328c42481e90ad2118a074ca03106620e40f280e910920d0c0db81eb040e211416b8815023a2134352868102aa212c2a5888681d3280c419883908be211441980451946212c115884d01d20cb40548b911bfa07f22b4c78b19b207646ee445f8ad20d3c178c5bd055f247c42540e3907217a441981bd0382211434980e3109207ae172856c81c7070442281bd05e21a4c5d589a5109a20dc42a81eb055e117c0718429132517a60d188390bd221242238845134a20dc47b881501522e440b8830103f917a641c8695109a17a441b88f7023a20522f4c69513ce21322f2c1751029177634b8b808467109c11944f78556017a0f4c731004e232c27b87250daa264c27881fb081e0a420aac06d03ee0552074c1e505ae2f9c07481e90409174e36488b88b8f06dc46c45c3934a20e22dcc6af130516be39e86a68ad7070c14d439385aa033c1c9886d063e0a3c1ac452f835214bc3a345038dc21b9435e87b287c718c41f189010a0615ac2d788668ad715ac47a83e31202077c1b7456b8a060f8c2a589008a07140c2b588f489d332e472e84e88b5f327c056813a8b5b0d9c65c8e5d025a1ac22bfc40f1d3515ae056884d13a6221c480450388fe104c349859906ea2c242d5856b1402359401085ef0a0515ae349891c8ac3327c09dc6c1134204ec48f454b81523364231c7491b1e118a2a0c7011af21b9c247453d80e213c4507806e8a5316a41764501806e218a275c8a910620684433407d808a15f429583370672338403e8cd689c724640eb8562891f0054247414182822f2226fc29312bd123e009800b0eaa1fda114c7670879073636783e4803b073400e414d829a007205dc0bb0039024e049801c844708a411143a584520e92146c28d0039115e4c4801c87770eec00e443791a20072148c291003910be582801c884b1f1400e44099c460072203c62d003906c611481b087f30fe400e440393de00721f4c5b90039015e02b801c87cb278c00e43e18e8a00721b9c3730039003e007801c86ab0d5400e43d194aa00721d9cc0900390e9e761801c873b3a8400e439b9c660072071c0e300390dbe747801c869f189c00e432f96c20072189ce0300390bee3c8801c85ef360400e42f5960e0072178c7cd00390bbe53c801c8587333c00e42bf84522dba150cb2300390a76403801c85372d5c00e4299951a0072025c04b0039087610e801c8437086c00e428f851e007211bc23700390a4e2f5801c84f317a400e404d809a007213bc2f5003909c614c801c844308a4110404f809e007212ac5fd003909062ff801c847708ec00e423d8482007211cc22905f508962f2801c83f717dc00e41f78bea00720fac5fb003907a614d801c836f0a7400e413985de0072096c5d91cba118a01bc0371092053c0968139112104b60a78037109206dc01b8849015a04b401b884903d220b409681f511fe0c541c288df08ee010c20189e483eb053c41680e105e200740e18a3483d329dc47e41b785b2284a09cc1a1142504b60a78037109202b44168123832e0b6430940e38a822bc201bc14f066604b40fa88fd05e600dc0c8873b0996038c1b088f1038625ea01bc037105a06dc47f86970226048c448831500d204e2091c333006e06dc47f81f511fa048c47881c312f6) (q (ReplayFast.packedGroup 6 0x2be0e1802391ea007400c8831004602bc123890100b601dc262800901f622a417f8a46815f007400c8831037a219c020c0ad05a2002200ec01910620f8c47f801d0b0a160422388f4803b0074433801910620f8c47f804112021b044d08a21094a10c447a4041803220c4056800907c623fc0578065008102be00c88310d2202b400480a9003a219c01183e311fe011413b82fb00ee272c47a833304e233641e887e7180a02bc3bd83f90b7a2864065836b0932073a057c6cf0da2359200ec019106202b400481c1037a007447a409180b620fa00ec07704ae240200cc01910ce070447a81bd090635f405d4019815e00740488901003207cc0ff800912521f1c280873d01e500760768043003903b600c8480803b07cc0768501033e008c07b82d90039067e04889010032008c0c58197001222fc45440ed8032024448080ed031600240ff88f503060a54240819e81db006424080ed01e703cc454419f8b3615fc349894b1236261c6b240ed85b20a9c1af82fd0d56008a048c0ed11ea006424089f701e622a404883c681db006407685e70bf23594240874081db0064076868f00b61bd44b680f3934a008a076c4c500330064057c29f11e900f601e80ec803b269445440198032240401181c3003a22a44e582fb1bf2002200ec2d9004609c40dd801d0f7e010c030c0f31416081200ec0db0226007450d82fd013238c200cc01903fe002403088a905b201fe0c4861280c3045c011401983e623d400c85010b3627c200ccc9f03e6036c63f89a1096212b41f9876f13820064057402380c2219c44a819f106201fc480802312ca3ab447a419f833e22a403f8901004601841f181751262140411f833d193e09240a18c7f1045067e03f89010046018444a8867034220c41f1850109fe02b464f8009102202a409c85d106cd01fe0308867112a01fc47a819f05a60b6c16681c304e217320cfc19f004620c41f187bb13960bec04b407f833e20c4531889500c2219c0cf883107c6008c0d987bb00fd06ce169842d05e60ea20cfc06110ce22540d9869100c2219c44a81a11152008c4e5898505ae0bc42418009125e293c124804302be1ee43098ce900e6067a178c1c304ee1be437b8293136d0b6e0308867112a0ccc1d484eb03cf0bcc04b402380c2219c44a81e705e2016c17a82db0046165450a883485eb0bd417881e700c2219c2ce84c513fe25fc1ba85ab08fe213c01083a1091e0f7460842f585e20184433896511290bc647a81e700c2219c44a81c305e220c416b81a1098a1a44240822f02f210f44e381e1051a19f46c68e9e85e323d40e181e7015a002458f869108fe18644c383f883cf079c418809700c2219c480819111ea0b46263884f0d0e18fa157c4c70011079e44a806110ce24040c881b392ca23d20c8c1ff110d05e629f80f701e200f446e4097815a0022030c2af00c209b4418407784ee0f82030c2af032222540de81c111ea0024178828106660cf40ae807f120201dc030407f84ee06cc4e583ba80ef247c2de869306fe0f4a030c9ad01b606d403087db012e286a030c2f10502162c5d482fd00c2036c0f38071019215c403b88e30d6a0b440e38e25005211dc0774077808a06d4140833d175204d4004802d191e01dc03f83bb189a389432089010b9e17042ae86c1104d00b65c68ba9026a05e401688bc83cf079c10d8af880c30a0406d800900e601840c3804b05ea0fdc5c68277067a2ea4480813518fe0fb40bc42f58502025c5c6833d1752362c09a838c85e3297c47f82e514910abe0c8800904ae2404454804105e60f8452f429983120a643ff835484af0704123c43511e9064652f81911202091c47f85ed08e6296c29c8ee8848f162c68087bd038223d412388a90e362ea471c8281175e1d9412b8e20848f064448081bd00b6105c212419187f623fc1f18831032222a44d084a5096216ba0c8cb8d1c7234040af838c81d306440044051905e270c470400d8afa16140138500801301444228009038220ca004c0e910920144004800c8197032c31e82470492265a074c051108a0034074884b0122003442587390d220abc37b86f90bc61992157c00d10961ce43678ddb0cca325a074c0e9109a014442281c58d2e2322074c051108a03a40e282458d8228fa0e2c051108a003442581c50cca15aa0e2c6cd0d2200343998051108a070c1f2410d8b3e3af2074c00d01d220cc08684ed0e6611fc2098991131e0912086c00d0e6618bc4b9847f0d6d03a64558051886a212c02880e9021a06f4218883281d3014421a884b13fe03a203ec73b1371014600684351096016c07d84170cc9006648f86c10002026c0e285290f0e1ac2006c00d00a2070c422400d80a22114006852b0afa1a6441c82af1a060bc42318c9f1b1e1e2c1f783f10f3e1f9417a8a9b0dca17240e081bb00fa105427187690c3a006428980810bb50bd602888451b1e327c23182f50db6254217ac051108a340c006852b0afa0db42a442f180a221141578d03001a14ac2be82f105ea152437283d508910bd615782f100a2211468185bd0b92175442484491536140c42688330e62171a178c051108a003429586990d7e19c2157c83900a22114006852b0afa212c157822b109a1b3407185bd04820a4c2a48c4b13250abe41c82af1092170c41b884b0d22) (ReplayFast.packedGroup 6 0x5c623589ec82cf1a44151410d855204320a8c2a70935052e34888c0828714e410741378a8607b208ec0cf06e503ee02d80fa817f1a44117409786a2084a03cc5e30b7501de35a8af680cb033c3314053806e3702020c00d09521dc43c38230801b1e140068079008204dc029826d06de2192029c041026e003423984d1012d01061368785001a01e40328865001a014c020406581b6016c011405380a624c417e8175176201943188079001a0ccc056800904ea01dc292886506f6143426a8d9f0c7d01e603c8931193e2edc12480bf047e31fc5d88823028502fe03c80a9193e16b4006813705ca02fc2bc8c7c817f04dc03c80a9193e16b4006869303d602fc33385330a621d3c35840bf80f2011402980a902ea327c2d6800d0d2604dc0f58bb71262150c08e827f010202fc3a38513034a158c49d87050dbe1af4144411d80f2011402980a9193e16b40068693026e07ac5db89310492150c0f4814b0612139c0fc83c10512158c35e86c282070b6c4d040eb89da006203cc15114820032029c00d01b611a4238846f032204dc075807900a605842234079898a0cc2029c471001a064409b80db08d211bc075827d0ace131c17d400d8f0a02b408e8167001a23cc02980a90d822e4413689a1123e1d1c1eb81a705da123425a81030efe1f3a029c045023a059c00688f308e202a40ba833d1262092464f80ad00121b043cc826d05fe0b2c3a381e9034e06a403c80bf05da19b41df80e4801b04740b380ad001205c414c8429097e1b545dc8471001a05d419e833904920bf4054879905fe06ec0fe88930cd6014c3578073017e01c426a86210e510a66238804502ce00340ba833d0672092417e80a90e02036c3cc82ff037607f466c88930cd61f2c3e987e718d61abc0408079017e0d1c25080e509aa113c22584b70ba60f2c30a848f0dd21b4c1c74171823a059c0568009098e003419980a917221f640dd817105fe0c04449866b03fa1abc03981370e6211fc2098b31132214f208ec11d003109d644f801882cf036c366802282970bd41868275061e1ed2075c5ab01d605440a540eb84aa09e4247402386920d3c14c8367004611a4238846f083a0be2011c2990692008c178809680470d2414c8167004612f41a781f701d60ce419e827306ce07d45d7885f047e10a424380ad00122e44168866b07721b240d183ef05d61354251810908120f0a1b3c167069e07dc07580a9067a09cc5c881fc82cf05d40b382f100110d3e2018096869317c418ec31d0031008e01180090692314400c434980460024056831d863a269440d432f8d22133421740238d22100c1978022866b1cb400c432d8156215a183c5331cdd0806022820084eb1aec34b82750dc10bee4a7800885eb0c345f48e470f86121419c42cf8e6200620f4c1e91185064634985ab08fe0dd42098599161228041b2854d0d0e28da006c54b012e011468181c30152044c19981c105ea199c35d86bf00320b3c372844907aa15243e3857d001a053c2038190859f06ec0e082ce85eb340c37086df0baa1514677844885e31c0439682fa85cf13bc00c42dd8f2e1eda165c2cb02261b043c282d185a202a43a342d186020c0c00081a705a20bb216dc91f07ae1122168c1030efa08fc1d842cb8d820b9a14cc22b0031048655187ec80f7120c03d407f8342223402482d9066601fc0048b3b12d6038447889eb0ba20dc441582a081c30a9c39e812080ff01240c486bb0342223416c807f11e20a9c3548aed05fa1cf41c288db1536109c23b84a5147219bc5fa407f834222344f585d10af5012616c801900fe012439a80e111e629dc00441398342217c4d08a77094a002409c8298855b1a14532425f974a1bda050c0a118f208f2097c12f0011095e00481390251083e13c8e1083db2e946c488fc83cf0a5c12f865b0716037a0d9c4c1001106ae64f893b13d5066e35d8c1e831f12fc00441498cfa1a1c363814882a3131c04b414b8d26241c4bf81b30d0e10ac70887ee828f108432c40e3937e025a031c47f00c612ec348898680c7018c00c873701c605440a340a585920b2c0f680a4828f18644dc40e381c6178c367807c8243065c56240e38e6e0484264896301c6354c004829b081e2ad439b8063054e198432e83430ab20ab416c89f88243038c044821503ce1cdc26286fa81c718c44358b4e8113131424086911d95018e31882d104ae07dc03184ed1ba5018e26280630e6e06ac4ac808880c71b34071886b0be617b403182d10e6e37b427688e880c70b4403184ed04ae17cc047c481091d022636687230e4a19bc32489aa80c7104c16886cd0e6e018c39187250cfa18840448071011e146c29f814714fe128c247408f8e6e0e8a044c73707461b3403187370e461c9431086af0cde146c29f808f01122f0c4d581f70c8a0b741078ab480c7120416887370a820484031873705a217cc0fb848f0692063c3668a1110e9048616886cd0e6e21d426280e30902148c2f9814b03360484402848e85a3178c12bc6cd01c5091e22e88f283ff258442941b386ea16ac2c4419f89721f5a0c8c41309ad062e0de850081e716a43ca40ed8316002205dc271019e0d82057c4a50875008e149848e803b04e4004401980461a44057801d003220c405680090c3211fc3a083f88047008c00e81911201))))) (q (q (q (ReplayFast.packedGroup 6 0x362091c24d02960bcc0918140835f06bc08a424d90be06f40e6c115019e06be1498241071e37b208ac1af0d2207345598691035e1b3c37b82f3022a05060568828822b1a440d786cf0dea129437b82f3039a01f42d082d9022a1954478411583422234022811b11b611ac0558141044e06e43a5874f075e14dc1268297022a243208dc1a1111a0b6406d8045088a030623b81b901561d2c021811b0ee6211c67f80c0835f1a441d88ded099a06ba1d8c6d11aed023e04785268027148c009865c87530d7428c865c87470bc46f643a18656013c097405f804e197c557841900bd0e6e23380e480af015c0be818d053a21f21cac199189d0e460f588f1174a08fc37a438385960b221c0c20f06110da6151836383f20bfa11bcab905fd017e11780270392017c11b43418d361a74019889286530b3c173822105f60e0430186e9004d0c4e11988e0852f215c07e86cb05d10a4647981171119099e006889c846f009c13682fe84470a8c17a835e840f10c431f85390cc9079e00688a682af23cc11588a7038609c40dd804503ce20bc0568dab0f5a081c1698156840f070c032804504e208dc10380e904460d5a103c1c300ca09c402283250b3e081c0e3826702fa0d5c17e8321132e224a133c1c7111e21e40f188930a56159460b8382846f01941ac822385fa26d20f3c1f3114e1ec40d082d900860ff41668893042223f460b821682af2894449413d808a094409e866a82a31a4413b8741073504de23a8156802b00540a8408f802a01bc32e8495061e09fa00ac01300c612e417b8631026e070c4794013889a002e25c800b0c96191420982cf08fe155a005c4b90446002c0098015044a018c56081e6802b104c167865f0b7a12940318413059e005414882f905f61ff423f806e8027002c1128063044616f4252859f00260056372886480271b940f3400b84460f9c6f6800b0b3e07043eb400b802a004c005836306ca104c047422388260f9c2f085991cee0d9400a801306c6023e04783a084430b9c0fe859283cf06fc479413380160d9400a801306d204ca070c22f05fd025607080630392049420c82370129072616d82d100e1051e2cf84130e7a259a06fc213041e37b2069c1f905460c2202fc22f0d02084c107836500bd01e603c822f0e7207ac01382ff05b61b5c168831300e101e639c81c901a6033c0a3855f03ce347406f807904ce25a41104079839207c426e807900160d9400984f680f3009411180788443099c11086cf19b9099e03186eb0bc61bbc6ca82b30016004c00a8c1706a21fba06fc1e7028e157c06980cf03921ce414b86d70626197c038826701be078c55a429788521b440a38b59052e1ce44a0832884cf0e2c1c8826483cf051c39c82670c92079a133c267052f034c0a3855f156a033a133c0d304ce1bbc2f9814703920a5c194848319b50ca60a3855f01a60bcc06780ad0e4d0a5e1e48365085237aa133c1470e72079a110c7d7038237b20f3c691035f0ef437a414781a6072403187390de6133425e81ef028e06bc3a986571992180c3638394828f0a5c0a341af87fe018c25e81ef099a034c25280cf035e088403c8cc90eae11ac28441af83ce12f426681c9076e00541e48079035e037c04383910bad079e25e80d30de21bcc06781c90e720d0421983c900f21d4c0f38843044206bc06f416982d211b2069c0630e721a441c783a3099a0d1c06986f70bc607bc6648c171a92016405680a683df08cc19488d481a71ce41d18347099a0e3c0e480630d0219e436783650026002c00a806700be099c1d48d4903de305c15387ef046601ec06943a98e720164056820a87470e3c34881c91b521bec37c83410be61a0434186790d7210e41b2805f08ea180c66483958eae06921c7c69118a50e2616c818906c10c4e0e48ebc840b229403188a683bb07742418043062608140648ceb0ffa0b1a1c2c1fd05ce07b2095c04b02550dfe26a80b10aed0df6025812e86f7063c4c34373855e10ea0abc23311aa055c3a0832286db220c26f86f68653055c191429586520a521b3c60305fd0d3e0c38070852b06cc5a2417f8a4223ac0bf807085230a5472d4239844a0a42089c1131421049608982388217044c085410f8226043a004c125001104ae0958008824f049c00441298252002213bc277001105fe0bf80088693132c004417b82f600220bec17d0011012e0258008809b0134004418d831a00220c3c187001106260c48008868f134400442f385e60022027c04f00110cae26780088653134c004411f823e0022084c10900110c9e3808742864b1c0427f43238e0213ea187c70109f900663948018861b1c7c00c43098e46006217fc72100310bee392801885f313c400c42f58e6a0062178c3d900310b96312801885b70c9c00c42d1864a0062165c32900310ae61958018856f13cc00c42a9881a0062151c32300310a6638b80188517188400c42898c360062013c027003109fe38e801884eb1c4c00c426d8e66006211fc72b003108c63978018845f0e2400c42138daa0062107c6d3003107f6356801883f31abc00c41ed88ea25320f5c6cd003107a63ad82b683971a8c33441a985720a2a01fc2d5007d069634b870682f31a4c2c340938d22024a052c1f1014905d616b8178806b1a7c0e54017819e005a018c0350061) (ReplayFast.packedGroup 6 0x1b8464f833b095a080c410404f806a23cc14081648083013c015800d105201640c3817b00e200b402080a5059600d4479856110be2d9c073828c80b300ac0168041009e00d4479800d10521584309885e808300ac016803511e61b043708c9f008212b40988203171a20ea027c02b001a20a4016803511e6013c05282d70ac2217a027c03511e61b04015800d105200b402782d710be0a045d486df067a17040bb83ec809f0294015c03511e6013c450802d008a00ac02c835302fa0c943188c9f144a04ec446887910bd016601a88f3005a22840278059094e129401583250c6200740978129009603e4083888d0ffe03c409d885e80b300d472b402b809e228400e802d006a23cc022802b031220a454d8c9f01522894256888d00ae0b4c42f81b5027631fc42b402b806a23cc02786bb11420074022802b10522a6c25280a904a227ac09480f9011a0bb2015c04f11420074016804500560164512888c809f2284027826d11e200b401a88f30106062441486c1083e327c0548c7f10ae0fbc0d3877f17d5020e450804f04da23c400e802d006a23cc360802b105202a43708c9f094a12b409480f918fe0bb40d38856805700d447986c111e201fc42f8aff02721b7c44685cf0b8200ac64f81b50a69013e4508083031a05f4038829d0392062401a88f3003a247c2de823d0476047c027804d043a098c10d80df1bda0da417d87dd05fe0adc33f80d712dd020e01a88f30d82228400e808310521b8425280a9025203e448f82e905da093c046c1a701e5020e01a88f30d82228400e802d008a01fc42f808306ba0d6c18d82d511e2223436f802b0b82173c64f81b50769020e01a88f311421b04502808281170b6c14e402d811608ac045800d10520abc2408611006a23cc36080ed005a01145f282cf011a02940fc80c110be2bfc1408ba90dbe0cf41818301110a17043818e25179a26840818641091a122c176866d0432157416e40c185ae342c3fa408d801a20a407682990a3e029415c82cb00e2023407782c101ed029601a8290811700b4450801d01d20bd439e82af011620a40608317014a0362078c27105a60d5a06cc03511e623c435d89eb0152170422182ec818300d44798afb014b03e4094408b805a228417a80e9003a022c16a80a38af62232045c2af09020dcc07b80f102520e5c05183df0a3d00b6045800d105203b4157848106e614842938b3107b60304052888d0456003441482f905ce03ac46d8ded03f20bfc14482f105ca23c4038817500e6217c0168bae8183022c006882901da0abc24085210a4e0294446822b02b203b407582cb00e2012c0468adb024d029601a88f3022e022a04bc581090208bc290852705fe03ac20583a28117228400e80e9055e022c1ae829d051e04a40a9847f02fd022e45080e9055e0074045888d06fa1ffa045c8a101d20abc04589e911e1022e01a88f3114203a4157808305fa1b0400e8b01011620a44e188db08f22002045c2af09021484094815907be127c04b830e81070bf401a88f30d8200740e48955025500d601a806d011623c201ac0351142020c11581eb01160294089808b006a2284348822b001a20a41a3804907210296348838f04bd022e01a88a101060034414808b111a24ac0ae8ab505ae184a045c035114239cc041c035114200344148083011605bc052806d11e21c6c42f89a5111a00cc23580ab067a0a141398799121624343a3852f07ea069c36482ed19ce046428940a5806a228411580a511e2022c5ce83b103d61a4437a84cd1bda0a24041816f134a22340fc8236814b020c01a88a1011605bc11581eb001a20a438d885f134a22340fc803308d602ac19e828504e624bc3cc890b121a1d1c17e852f07ea069c18486c919ce31a2045c083006a228411581eb001a20a419a84c5090202fc4dc8293048237b421480eb0946021629081830215020e01a88a1045607ac006882904ee1a441a3832f0dfa0a4c6f6804989060dea023c0eb0902148201ac045009208c439d8035010602b44148047111a305c46d81bd10be0b640604083806a02b4024873911e21cec11888290106217c0d0888d182e236c692807a8107012401a873911e21cec11886d9008a2bfc54e85dd1a0226d43f0838d080a05b414186410c86168c38285df095e143a01ac0490e7223c439d823101b2223401a8047105211c407181b911b604f426d840504b1011e0d08ab4806b036444682f300921ce4478873b0462045406d84710d220d1c01a885f04e20b4c042835702ba06340be841b00e22d9c0f080b101ca00a4220843d0732083201ac3470d22012439d811501b60364446873911e208c401a83530696063420d8441087a11d41bb88db10160b8c0524035822a02a4024873915fe0d1c348873b046223c42ee8045153a036444682f3074204bc0948047009a020c1c6874f034600d450387dd03e20ac4084808b1bd9021617e8b630109045606c888d05e6012439c873b04621b6441481a10312217c57f855b16ca0bf41aa40d980921cec1188c1701c6236a024c24d0246012406c80ad105206844468c1711b6046c0e640d9849a0bcc06c888d05a600140c6817d0ffe276a071c691068e29b206cc0d90092027c09140d985e606ba024c049105207ac0714049849a045402486f30dde068416c80430906)) (q (ReplayFast.packedGroup 6 0xac17a80270392004c0cc82fd0082106415785228083001401b85c90119004e01581c9004e0bd4009839501b20494020408f8332023a020c0d90056072417a802704fe03ac17382db05460bf400280950fd600dc20c8041082208e44e18cc8812b00ac00280950149023e240808e812b0b6c42381c905ea106432e8411047202542c640df812e001206cc02b03920bd40138013072a00140e1801c802700ac0138005002602b4002802b067e07240cc81c3055e0df2009c33f05b209fc0e481990d82288401b81c30025035e1458146811f0b64685408d8d820ba437180f90232129412b4027804e1f62037c0b10709009e00281c3004e00ac17a8035010a140418d808d011e00ac17a82fd054607244288199083201bc4e1847910b5023601580850a020c6c17a808d011f02b4041408d81d60be417a81c904fe106420882390fad0216651800480831064075827f082208e45b44027810a001401381bf102d009e042802700560bd4046885101160102046c2bf010b009c015803505ea214440b81f905460b540cb8084810703a400e835c804f011c00280270ec5004e18d82f506ba0b6c00981c8804f009c01582f5000a00d440b87eb032e1204280831b011a023c04182fb0a420a240cf408380560bd404780eb0fae020c4f4408f8986096a046c19705ea0b6c0e4841901ae0b9c04740138832104411c801301d61632013c2b5004d022e17a819705aa0a8c092835a81130be40ad408584460a7417c80c9125a034a020c2af01d2120416a83730a4e0e5c1084027805603a400e82f5004e0b7c007808b06c1009e157802b01d20bd424083730a4e04a41cb8026805b0b5402b402b800a0104016802b03d60cd403189b9006e16f4044808504fa02344a78214811b018c01b84c5090209f42c2892b02ba2d6c293408583d6008c0f58335137209041498084811307ac19a8875038609da015c02d001a0014015882f012e221a015c005038600b40208089000a00ac44980d910fe00dc167808c81b30b5c24082af02ea18440604089934a00b2015c005012e00aa042c08901d6021440240d7832a2572046c1b70902104c04688d881ab38a403840c183f20302052c7eb006d00b602380a5114e0cd40f5802d137231dc0758805010a0336056881c810b131424080bf010902960028097014903060f08382814b221c00240a38d361a7402e4041808e001401a88530082028c43281eb066a018c280883d0e1e0bf442889b903f20a4c120830901d61f5a051c0050082025e04b80ab19b212ac68183ac813f0a4c3eb40978966398a046c00b05ee03ac28e408385120be428a82388083010401a8853001a205a03fc215105d016615789e880830104023c1c30009010601580ed006a219419a834904ee1bec1498241008e1f5a01ac1c1000900b60f5833504ee21d2015c00509020dcc1b5802b0f8e053a015c2af01da0b3c4f440278a4203bc1738b32800b00d4479802b14ee009c015802d000a22840d08140800b08ac002402d90be06f40158141006a23cc015800510be1e0c450802705aa0fec478831b13f20bf417040278056050401a88f3111a00ac0028041004e00b4092807e805b2acc013c0a3000b00ac01a802d00b2009c45082d305ea017c1118005024a09c202fc2a305ea0b4c0d081f9030a25cc0f0899505920ab415880d305ce0352013c059005a0034414803305ae010c240844512ee017c04188f1058a0eac0108377004e13743ee4083806a23cc006882902c223da02fc059005a003441482d700861204146817480b322340418059114200b404682a700bd02360158035024223ca041c059114200b4138805f91420bd4016802b015a20a416c896b09020d7c23e81c880b300d4479802d03e60164318822c80b300d4479802b117e23c2016c02b015a20a442f803511e600b4199896b00560fec4788ac300b100b642f88a1006a23cc0158e391a021b040988b8d071900ae016802b006a23cc041805f012e027c45081a10119027e04b8083005600d42d288f2812f00ac01a81db11e502363598828810700b4015803511e6017c04181a103be20a2041c05f005a2284006882905ae184c01a88f30056020c4508cb902ba0cf419c827b07d9020e01681f900be020c450800d055e20a407684810c2205d416580c0810707e417a80e905460b4c1af82a7108e0be418482fb00cf1a14107825d0c55017e55a802a805b00ac446802d013e00b4015805f1052003445080e9055e019c39e89e880cf00d40ea88f280bf00b4446802b1566010416c8b4d06e101064f388a0805b00d4479802b008220a409f8829001a228417a80e9055e27a4016404f854e0d0c027405985ea27a2016c8f1006a23cc016802a809f0bd402f4041911a00ac02088a1009e223401a8246809f03b4157804f11e22f944f4404f8056223402081bd10be228401a88f309020abc59889c706e603b40b08155045e15e403d890304020bf42c78067012e09d41c5851e808300ac0c4804111e209b40de885f05b20a9c1af803d85fa00f40e44041806a23cc016c631146100ae015800d105200b401a88f3008a010402789e7111a016446d86b5084e11dc066846109aa27ac2d88a9b193e24ea02cc6bb033606ac370404f806a23cc35d800d1052279c446804f10be00cc0cd86090c0e) (q (ReplayFast.packedGroup 6 0x162013c387062a13844f2814906fd00960568496802f07bc00b88d4803f055c4324017831e127c094400b82c605cc28380648007002c0208002801f06243094003800a070400780ad0006011c00b801e80470b343d8401f90ca20bc16c81a1112609c4021848300c1003e00281c1002e00f4417800b08e2011c001801d10ca09c4007889303f20a8c1698a2d01e205740be818d00e22d9c06081e101620ac4072881f0052007a007c017001600f44178003008e003c4328471059a013c6ef8e31038e094c0128271003a02a401180e500520822011c66502ba05cc0b183a1025e04a41d78bc7009a04243a581a3103d003e00b8005007a20bc005800f000609b400988fd0a5611c448781bb015233643a5875d0046009c03780e500aa00ba013c1730065008e05b80dd00dd003e0018047002e2194138803d00160074002802305a60114117800f02fa06341a28071004e0aa40f186810aea163a007c893003a003c17e80511c6202c4119404584e2007401182d3112620bc022852b0afa017c007815d02fa06340388243180a012447e806f88e206ec0548dab0e9e19ac3e784050942144c44c8da3096d012600e82710a5615f4417802305a6224c02f800f031a05f4038815d08e20a2c19980c7009216f417b84a50a92084c214836b05fe19bc2204025845e00941788086807b001400b8003008e00f43b1406785fa0b6c1688e31148637ba01ec189003a068416c82a1007a224a00bc047000608c40f5801700ce02b404940678d22011c0018231019e07ac002806f0382019a037c2d9046202ec17781930391017e17e898d039100b600e802c80a700741388388809f02c405c8312803307ac11882f300310126153826d0b3e043432f81c907fe142c17d40338a6e1e3a011c35906c206340e44019868e0c2a001c047009207cc005803303d6000c00c803703ee08fc027816f0d221bd42528339067a37e40af82490f6a0204289846b0106008a027c037047e07ac348805e8033000c0058005003205bc0374019800600cc02480050b0a00640f580228033001413b81eb0d220d1c19786fd0b7a0a4c018836b0a9214ac11788f7003100c63488a19115e3b1c22040198d2209dc0f583470dfa0a4c197807f0565000e019804900062e2c01b81f703d61a4437a895f0512031a001c003015a001400c852b00661a442c281eb04ee0d1c37e85bd18de31da00cc003015a0014005800308e200c444e822f00661a442c281eb009209dc1a386fd0b7a31dc21482cd003222040f28597088100660f5827700a61a6c348858503e630144e1837905fa0c4400c84d504ea06a2018c003006602b434881eb04ee0d1c37e8c77056e2352001c0490016001440e808d009e11140018021011e220416b8483008633a44bb828d00e20e7401887f0811f14ac23581f30146161448780ab037633643cd808f0a921e8c20084af0c86089c1434003903a07cc051800311ee220204acd47115d000e2358585015606ec66c80030fce1e3404780cb03b2377c15d80bd0a6e073c0b68499121a1e8a047c5bf0b96151444c85731ae1013e40e808d009200cc0f98691000a161444e805d03fa109c23b808f0a56243c33a81d301562fd421f8cd912be0dac3c985a10a9208642e5889901fa013a047c81d00f62272046c0330d2207ac13b83470dfa31dc03fc4830e8100660f5822f0032180c17881cf052a29c2027c6cb05d900ce027800d009e01240058005011a20bc019803700fe224c16b845680ff00dc6fc81b7105e0d040dd8a1b1bba010c6764033905e18c429289a5112601fc311803280ff224c16b84830086184c674828d069d00ce019846b04060b5c0fc834103ca1e640dd807f013a026c04c852d08a61ae426a830d061209a415c83e901a90236020800a810700cc061407f8f323364137404f8016013c00240658496190a027c245114d007e0268d47003d012601a8853001a00140e1803510a6002c02781eb009214040fb823f07621a4437a8065099a05bc3eb8289134a0ce442882fd06c5012601a8853009e07ac024800b02de0014037c339067a0a1418240498d22205c13b83470dfa0124035c241013d019e19786f7071e027a032c2770dee2c0c37c405f84ee1bdc37c81b316a1014e348836c809f002c01a886500830914002402b85923514163402785520382005c047001607ac01582f5019e21d2009c0050b0a014a005c02b05ea009c00582a305a6017c11182a7108e0be417d806701a5002e00281c30082004c015802700160bd4138808306be065c0d64041800a00ac013800b002601040e482fd1126013c0d6847b1d1203d2027c89311c2270c047807e80830bd40e4839503860192009c00b11260014015802705b220bc00980ad05ea070c1388082802700ac17e800b004e0b64417869d1386238403782bc8017004c013802b05ea010401b82a70016169c4fc835f00d60a2c07482fb0a320e9417a82a70cba0bec0758239009d002e0028027008200dc00981c300560b6415382f50106002c4b9834d05160bec1d480eb044a013e0fd80ad0b19002e002832900560a9c17a804f11b2104c0058522809f00ac06b82f9005601c423f804f004229aa020c013004e00ac00287eb0b0a0bd4020826b04e2211c17c82fb0c06185a020c1c30105004e06f80050386) (ReplayFast.packedGroup 6 0x3e004800b03420ad406d801500061a5c00280010382011443280790c3e140442d846b09b62d9418b83191c16000c00a84db15ae0e343508c7308a1002e00580291101002e00281c10012000c0028047001600a4428827105b20104280800f162e071c67a400f808e008a005c001002a000c0058b3b1125002e00a8003000a0004005857d1676007a005c003002a00046868003002a305c000807b16762382004c0010006003c012800b002a000c02380090022087a007c0010006009400281c1002a000c00280090016011c0ce809300da20b4009881b182e085c00a80030012014c005c015000600040048b3b105d00260568001800200540238003001209dc1a386910456220c0368326801300240008051000d002600080070006006c54d4007800608ac4534001806a000c34b8005002a000402383470536004c199800f0d8e177454e80070c121ba45bd81cf0b9616fc61a400780061a5c00380150002011c1a3829b00262a7400785dd0016036c1998017088a2d9417e80270056002403584870ade05c43ac400983e2007413882d303ca0022015c001008e0d1c348801d0b65009e000800f00061b1c00a8697000a001c2388017183e181c26d8a9d0bba1b642e586330c1a14443e4817315ae2a4200bc001002e038c42d40178002011c00b8293048216f400581f100061a5c003801508e20d1c14d8013153a003c2ee833305a607940138015008e000c0e787590c0615bc2438132804f01cc0b98cc50ffe0e6a00bc0010d220d1c0058047003a1bf4342802704e2012400b40278002011c00e8691068e1bf436886cf0fae289c42d401785a618aa005c0050382000c34b8005000e0054000800f0b0a1b6402383330016005c36385dd153a073c3048607037602cc0168173075e1d643a5856f0202108c249401780061a5c0028007002a11c40008691068e011c00e85bd0b9616fc37e860d0d72009c0d2400b80061a5c0028007002a000400785850db20ccc02380170016177454e81cf0c12181c0dd802b005b005423880030d2e00bc26d82eb0ae602d2015c0050376000c34b801508e216140238145019600f40e780a9080a1d2c28887890e0a191a00bc0010d220d1c0018697000a003c36c8047003a16f41eb85bf0dfa1f2435c8e70801f011c2808347053500261ab817d0055000600281c1000600540038045008e00242388697003a0014432827105a6015c19286c70002324c47086b50096005c00785a10c1e08d438487a905fa292c1648a2d012a207a007c005000e00240228865002e14ac00a8003008e00741698057064a012c363847104e2000464988e10d6a1a5c0078631005a013c2a483cd0a1213540f680d110f1013e0238271000e0054238801d0b7a1f8c289815d01e20126024823c809715f4492402d808e007400480030d2e00540038471008a2194000800f000a1b1c1f881e9004f02a445b4001800a01140048003002a21943638697056a005c295857d1b5e122c01384b70f921f2c307878b0ac61c2460f81d70002316a013c3d71b45006e00a84ad094e000c35d80050b8a25441d6401780060054023801d05a6015c4928324801f0054023800309b201a428682fd02ba03c2004c00503820014022800310ca00242be8156801301144498003002a305c4708697004d001e02380150006003c0038009002e004600d811d0d6a013c416400980aa001c023801d002a000c016818905aa0c9418d8357063e1ffc190804b025e00240c7811100220282003c00f008e000c003805910360d1c14d8d251059016600b80078006001400381c5105d001e00780030d3e011c00e8015031200d40038c17008a219447082d9054211dc17e8ad4800f011c00e8333002a001c001400f801e07c402c8017003501660078055008e007400a8003005a062416a832506360d5c18f87ff009604bc004818f12220414161400f802a000c007801700a7206c60b882506a2082a00bc0470d220d1c24183bd02a208a2007c035001e206c40b8003002a305c4128047003a0054001801703de11d4166817d031a063c4e382a50c71003e0018047006a00741998015001e001e003805310a1003e0018015182e0164007885a80b3011c0c4801d002a005c001405380a618c41924055808a20ba027c2e31049008e1388022802b00d400a404980961ffa00ac003009200541158852809b03141b84015809200540018047009a013c432404d819e1cec262838f00d61bea024c0150092000c0028cf10006013423f80470456229c26280bf0e7e1fc402a82d703b901563f888811a4a0aac30881ca809b00142c280850099013e35d8a210009012600a80050092013c001822b114e18642628691092e11fc02380ad04ee1bf43a08c76809f00540028049009d01464f58002809f001400a8585009b000c34b804702ae033c39d80ff098a0e3c37d8a25086d01266788002802b011400a40298006011c2bd40158a02018c001822b040a219401480150b5d00a6031882f015a00a2022c003038a0012020c31b05b2033c0fb80408087153c0018005008e229c440805d03ee01b4021859f05ae136c063864f041a180c2be81c70b6a0692020c73905de02ec0c982610475003e16c800e807b0ebc1c6874b0f1607646e8403383620d7a017c893026e2222014c73d01d2)))) (q (q (ReplayFast.packedGroup 5 0x401d80ad102d00ee017847f00c6011c01d8a0700d5014601786bb140a010623f8052807300bc020847f084e024402f82f504420b9c0fe803906ca07241c0402f80aa01440038865037a020c0078009188600bc214809880af120c0294035801e00d202ac0510002020c00784b10dca16f40174051800206b40008051001e12c4056881701460fec4168035805200d2028c00b0002003c25886e50b7a006a022c1ad000100b60048077193a0c84151849d06450006000801d801e11fc1b94001800200b40038865037a0072016c01d001e120c01380af013d009e0148009001e120c02280591162175c039401d83120074004800f0906020c2eb83a106f6025200bc67b00f5000600080a100c221940de8005001e0024013801700a20154214818f11fa01c41718064804f00140078009010e009c4708665002a023c0168a0700ae027447e82e303f2083c346406583f2084c03240a3837a1b943708817015204b2050c00500020184417889310ca07441bc808711c101ee3408689002a39aa013c009088219f40048441115e1a1c3418429140e01ec04780271cd500060008061801e0182020cabf0081022614e810f0192022204fc1bd0dca1744280409d8cee007a04dc05b0022008c4c5406d868e09dc0364099804e00b45e3409780b600241a382f30df901fe118807e805700ac7654095801200bc21f88b1005a16da049c4a502d100061038000812328dc000408f82860002046c8190001021e38c8000810b27fc00040839afa0002040c1f5000101fe0a6800080f73844000407989ca0002039c179000101c62b3800080df03ec000406d81220002035c921000101a6239800080cb13d400040638e2a0002030c16b0001016e02d800080bf16ac000405d8862000202cca010001015e774800080ab254c000405386620002028c5890001013e668800080970e9c000404986de0002023ce2700010116524800080871dac000404192fe000201ecb77000100d61cf8000805f22d4000402d84f20002015c5e7000100a62cc8000804f095400040238bf2000200fc5550001006e2a88000802f14ec00040158a720002009c5ed000100463478000801f0dd4000400b8b3a0002004c6930001001e14f8000800b111c0004003832200060028015000630f40004005801200540018005008e002c15a800f0022001c36c81c110a6017417188a512f6010a003c001000a025c0034011801e00240058005038223dc429400f8016002400a8003000a011c0d0800f0022004c1c981c100da216c3638d350a01004e00281a1002a000c0008b3b0ec500460018697000a111423b81c1007d) (ReplayFast.packedGroup 4 0x44304819b010e099a001c001092e000c0088069004a0d1a001c0030002125c09f8049001a000436c81fe8023079c000c0210032000402d802303420b540098631005208c403f82a301a600b40008011001e120c24e802b09f100b60c0803280570b5402d8011084e00b404684588053004c00c8023090600a40de80050d320b8c01f40298002007e041800f0022020400f40138032000400784830106004c13280790026062a011c0190002003c241826500b600442eb843b099a010c159401980320086000873b0136016c008805f08fe1314015807c80330004010807f00322a9c04280a700b900660008021015a0062010c001001e004c04380290042016c1798347012e00f401180308053237c416818b00da024c0374013801e000401480128043001417180ad1049005e1a3805c8027016c00887390026059c02783b1002d00060008021005e001c02b84c31c3e017c5e3800f09020052010c04500030084028802f0002017c01c819705aa0a8c026808b0112088a01cc001005e1204007805f0006020c01c82f5032e0fec0028699000e003c4288de518fe12ac19688b10bae019c0e98367060d00e60c58078804300bc23f805f001e008401c84c3007500562eb8015012900ee0de8c270bae025201cc02f0081008600280390042)) (q (ReplayFast.packedGroup 3 0xe00881bd00c2000c0368009001e120c00c837b046a0cac00a40138026004600d8011001605bc4958007003f007c00140118036004403a800a8037001c1a3801980ae000a003c00300c2001c432401780022582006c00d002706f4008c001006a053a006c003004e1402005c0010006001c429400380c200440058003001a0c72008c011105d002e00080cd003a000440e80ad0002002c0ff801900d9002e000881d001604fc00b400b8002003c02e800b0036063c02540038002009400080030026125c006801980022aa2001c001000600dc00984971a6e005e00b80108027007400084970006053c000800500da) (q (ReplayFast.packedGroup 1 0x1ef41c6860b1c41001e0018009000d000600180010013131400c40018002000c00588a7001a0fec00e4003802206f4001801300221c6c008801f002d) (ReplayFast.packedGroup 0 0x5000e160c0008003001a0a0400c82af1c360cf419b81351a02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469923 : (runProg 6 (evenMask 217) (s2469923,get4 s2469923 0) p2469923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h29 h30 h33 h58 h60 h64 h90 h93 h100 h106 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2469923 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3914,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1004,Z2025,Z2802⟩,⟨⟨(R u7 Z344 7),Z4035,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1200,(R u106 Z2262 106),(R u121 Z2939 121)⟩,⟨⟨(R u29 Z618 29),Z4167,(R u29 Z618 29),(R u29 Z618 29)⟩,(R u29 Z1555 29),Z2437,Z3211⟩,⟨Z790,Z1765,(R u60 Z2652 60),Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3949,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1070 u69 69) u93 93),(R u57 Z2080 57),Z2841⟩,⟨⟨(R u1 Z402 1),Z4073,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1223,(R u101 Z2320 101),(R u57 Z3011 57)⟩,⟨Z681,Z1585,Z2484,Z3259⟩,⟨Z809,(R u100 Z1865 100),Z2700,Z3613⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3972,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1128 u82 82),(R u106 (R Z2168 u74 74) 106),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z515 u3 3),Z4118,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1373,Z2365,(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u7 Z723 7),Z1635,(R u121 Z2532 121),(R Z3312 u124 124)⟩,⟨(R u26 (R u18 Z879 18) 26),(R u101 Z1896 101),Z2755,Z3699⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3994,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1169 71),Z2219,Z2911⟩,⟨⟨Z551,Z4145,Z551,Z551⟩,(R (R Z1446 u90 90) u124 124),Z2394,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z764,Z1658,(R Z2615 u179 179),Z3359⟩,⟨Z948,(R u101 Z1936 101),Z2780,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3926,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1019 u82 82),(R Z2034 u36 36),Z2811⟩,⟨⟨(R u71 Z365 71),Z4042,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1205,(R u37 Z2278 37),(R u121 Z2943 121)⟩,⟨Z632,Z1559,(R (R Z2456 u64 64) u176 176),(R (R Z3233 u64 64) u191 191)⟩,⟨Z796,Z1817,(R u60 Z2662 60),Z3500⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,Z1076,(R u121 (R u106 Z2096 106) 121),Z2855⟩,⟨⟨(R u26 (R u10 Z443 10) 26),Z4078,(R u26 (R u10 Z443 10) 26),(R u26 (R u10 Z443 10) 26)⟩,Z1227,Z2333,(R u57 Z3015 57)⟩,⟨(R Z701 u74 74),Z1597,Z2488,Z3263⟩,⟨(R u18 (R u1 Z821 1) 18),(R u100 Z1869 100),(R u37 Z2710 37),Z3644⟩⟩,⟨⟨⟨Z284,Z3976,Z284,Z284⟩,(R u7 Z1137 7),Z2181,Z2888⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,Z1389,Z2369,(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u71 Z736 71),Z1641,(R (R Z2562 u58 58) u178 178),Z3318⟩,⟨Z919,(R u101 (R Z1904 u69 69) 101),Z2764,Z3742⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4000,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1175 71),Z2223,(R u57 Z2924 57)⟩,⟨⟨Z581,Z4149,Z581,Z581⟩,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u157 157),Z2408,Z3192⟩,⟨Z771,(R u101 (R u65 Z1704 65) 101),(R Z2620 u179 179),Z3386⟩,⟨Z956,(R u101 Z1940 101),Z2786,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,Z2053,Z2824⟩,⟨⟨(R u71 Z369 71),Z4046,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1212,(R u37 Z2291 37),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R (R Z651 u69 69) u93 93),(R u29 Z1564 29),(R (R Z2460 u64 64) u176 176),Z3240⟩,⟨Z800,(R u100 Z1849 100),Z2677,Z3519⟩⟩,⟨⟨⟨Z178,Z3959,Z178,Z178⟩,(R u18 Z1089 18),(R u106 Z2145 106),Z2859⟩,⟨⟨Z493,Z4090,Z493,Z493⟩,(R u121 Z1277 121),Z2345,(R u121 Z3039 121)⟩,⟨(R u7 Z707 7),(R Z1605 u93 93),(R u57 Z2499 57),Z3298⟩,⟨(R Z859 u82 82),(R u37 Z1880 37),(R Z2722 u181 181),Z3663⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3982,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1145 7),(R Z2191 u171 171),Z2900⟩,⟨⟨Z538,Z4128,Z538,Z538⟩,Z1393,(R u106 Z2374 106),(R u121 Z3137 121)⟩,⟨(R u71 Z745 71),Z1648,(R Z2590 u82 82),Z3323⟩,⟨Z926,(R u37 Z1908 37),Z2768,Z3752⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4007,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1189,(R u60 Z2242 60),(R u121 Z2931 121)⟩,⟨⟨(R Z595 u74 74),Z4154,(R Z595 u74 74),(R Z595 u74 74)⟩,Z1541,Z2418,Z3203⟩,⟨Z775,(R u100 Z1750 100),Z2643,Z3415⟩,⟨Z969,(R u37 (R u7 Z1971 7) 37),Z2792,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3941,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1046 u5 5),Z2057,Z2833⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z4068,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,Z1219,(R u101 Z2310 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u10 Z659 10),(R u29 Z1569 29),Z2470,Z3251⟩,⟨Z804,(R u100 Z1858 100),(R u100 Z2685 100),Z3545⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3965,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1123 u82 82),(R u106 Z2164 106),Z2875⟩,⟨⟨Z503,Z4100,Z503,Z503⟩,Z1359,(R u106 Z2356 106),Z3105⟩,⟨(R u7 Z716 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2519 121),Z3305⟩,⟨(R u26 (R u18 Z869 18) 26),(R u101 Z1890 101),(R u101 Z2742 101),Z3670⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3989,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1161 71),Z2201,Z2907⟩,⟨⟨Z545,Z4140,Z545,Z545⟩,Z1437,Z2385,Z3158⟩,⟨(R u71 Z751 71),Z1654,Z2594,Z3328⟩,⟨(R Z940 u3 3),(R u37 Z1914 37),Z2773,Z3757⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4012,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1195,(R u100 Z2254 100),(R u121 Z2935 121)⟩,⟨⟨Z599,Z4160,Z599,Z599⟩,(R (R Z1548 u90 90) u93 93),Z2430,Z3207⟩,⟨Z780,(R u100 Z1754 100),Z2647,Z3443⟩,⟨(R u18 Z982 18),(R u101 (R u71 Z1997 71) 101),Z2796,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z3919,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,Z1014,Z2026,Z2806⟩,⟨⟨(R Z360 u136 136),Z4037,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1201,(R u106 (R u100 Z2264 100) 106),(R u121 Z2940 121)⟩,⟨(R Z621 u5 5),(R u29 Z1556 29),Z2439,Z3226⟩,⟨Z791,(R (R (R Z1787 u3 3) u33 33) u36 36),(R u60 Z2656 60),Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3950,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1072 u69 69),(R u57 Z2083 57),Z2843⟩,⟨⟨(R u65 Z424 65),Z4074,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1224,Z2325,(R u57 Z3012 57)⟩,⟨Z693,Z1586,Z2485,Z3260⟩,⟨Z811,(R u100 Z1866 100),(R u37 Z2703 37),Z3632⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3973,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1129,(R u106 (R Z2169 u74 74) 106),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z519 u3 3),Z4119,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1381,(R u106 Z2366 106),(R u57 Z3116 57)⟩,⟨(R u7 Z725 7),Z1636,Z2541,(R Z3315 u124 124)⟩,⟨(R u26 (R u18 Z882 18) 26),(R u101 Z1898 101),Z2757,Z3701⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3995,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),Z2220,(R u57 Z2919 57)⟩,⟨⟨(R u10 Z557 10),Z4146,(R u10 Z557 10),(R u10 Z557 10)⟩,(R u29 Z1463 29),Z2401,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z765,(R u101 (R u65 Z1692 65) 101),(R Z2616 u179 179),Z3382⟩,⟨Z950,(R u101 Z1937 101),Z2781,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3928,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1020 u82 82),(R u100 Z2048 100),Z2813⟩,⟨⟨(R u71 Z366 71),Z4043,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1206,(R u37 Z2281 37),(R u121 Z2944 121)⟩,⟨(R (R Z646 u69 69) u93 93),Z1560,(R Z2457 u176 176),(R (R Z3234 u64 64) u191 191)⟩,⟨Z797,(R u100 Z1845 100),(R u60 Z2665 60),Z3501⟩⟩,⟨⟨⟨Z158,Z3955,Z158,Z158⟩,(R u18 Z1077 18),(R u121 (R u106 Z2100 106) 121),Z2856⟩,⟨⟨(R u26 (R u10 Z446 10) 26),Z4083,(R u26 (R u10 Z446 10) 26),(R u26 (R u10 Z446 10) 26)⟩,Z1228,Z2339,(R u121 Z3036 121)⟩,⟨Z702,Z1598,(R u57 Z2490 57),Z3292⟩,⟨(R u1 Z823 1),(R u100 Z1870 100),(R u37 Z2712 37),Z3645⟩⟩,⟨⟨⟨Z287,Z3978,Z287,Z287⟩,(R u7 Z1139 7),Z2183,Z2889⟩,⟨⟨Z526,Z4123,Z526,Z526⟩,Z1390,Z2371,(R u57 (R u29 Z3124 29) 57)⟩,⟨(R u71 Z739 71),Z1642,Z2573,Z3319⟩,⟨Z921,Z1905,Z2765,Z3745⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4002,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,(R u60 Z2229 60),(R u57 Z2926 57)⟩,⟨⟨Z591,Z4151,Z591,Z591⟩,(R (R (R u29 Z1471 29) u30 30) u157 157),Z2409,Z3193⟩,⟨Z772,Z1712,Z2630,Z3388⟩,⟨Z958,(R u101 Z1941 101),Z2788,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3938,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u29 Z1025 29),(R u100 Z2054 100),Z2829⟩,⟨⟨(R u71 Z370 71),Z4048,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1213,(R Z2299 u173 173),(R u121 (R u106 Z2980 106) 121)⟩,⟨Z652,(R u29 Z1565 29),(R (R Z2461 u64 64) u176 176),Z3245⟩,⟨Z801,(R u100 Z1852 100),(R u100 Z2679 100),Z3521⟩⟩,⟨⟨⟨Z179,Z3960,Z179,Z179⟩,(R (R Z1100 u30 30) u150 150),(R u106 Z2148 106),Z2862⟩,⟨⟨Z496,Z4092,Z496,Z496⟩,(R (R Z1282 u90 90) u93 93),Z2349,(R u121 Z3040 121)⟩,⟨(R u7 Z710 7),Z1606,(R u57 Z2503 57),Z3299⟩,⟨(R u18 Z865 18),(R u37 Z1885 37),(R u101 Z2729 101),Z3665⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3984,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1146 7),(R Z2193 u171 171),Z2903⟩,⟨⟨Z540,Z4129,Z540,Z540⟩,Z1425,Z2375,(R u121 Z3142 121)⟩,⟨(R u71 Z746 71),Z1651,(R Z2591 u82 82),Z3324⟩,⟨Z932,(R u37 Z1909 37),Z2769,Z3753⟩⟩,⟨⟨⟨Z334,Z4009,Z334,Z334⟩,Z1191,(R u106 Z2250 106),(R u121 Z2932 121)⟩,⟨⟨(R Z596 u74 74),Z4156,(R Z596 u74 74),(R Z596 u74 74)⟩,Z1542,Z2420,Z3204⟩,⟨Z776,(R u100 Z1751 100),Z2644,Z3424⟩,⟨Z970,(R u37 (R u7 Z1973 7) 37),Z2793,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3943,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1050,Z2061,Z2834⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z4069,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,Z1220,(R u101 Z2311 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u10 Z665 10),Z1571,Z2474,Z3253⟩,⟨Z805,(R u100 Z1859 100),Z2686,Z3547⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3967,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1124 u82 82),(R u106 (R Z2165 u74 74) 106),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z509,Z4102,Z509,Z509⟩,(R (R (R Z1363 u25 25) u28 28) u155 155),Z2358,(R u57 Z3106 57)⟩,⟨(R u7 Z719 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2523 121),Z3306⟩,⟨(R u26 (R u18 Z873 18) 26),(R u101 Z1891 101),Z2748,Z3689⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3991,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1163 71),Z2214,Z2908⟩,⟨⟨Z546,Z4141,Z546,Z546⟩,(R (R Z1442 u90 90) u124 124),Z2388,Z3166⟩,⟨Z754,Z1655,Z2604,Z3351⟩,⟨(R Z943 u3 3),(R u101 Z1932 101),Z2776,Z3773⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4013,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1196,Z2256,(R u121 Z2936 121)⟩,⟨⟨(R u29 Z602 29),Z4161,(R u29 Z602 29),(R u29 Z602 29)⟩,(R (R Z1551 u90 90) u93 93),Z2432,Z3208⟩,⟨Z785,(R u106 Z1755 106),Z2648,Z3445⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),Z2797,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3920,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1017 u82 82),Z2031,Z2807⟩,⟨⟨(R u71 Z361 71),Z4039,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1202,(R u100 Z2267 100),(R u121 Z2941 121)⟩,⟨Z626,(R u29 Z1557 29),Z2444,Z3231⟩,⟨Z794,(R (R (R Z1788 u3 3) u33 33) u36 36),(R u60 Z2658 60),Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3952,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1073 u69 69) u93 93),(R (R Z2086 u33 33) u42 42),Z2847⟩,⟨⟨(R u65 Z431 65),Z4075,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1225,Z2329,(R u57 Z3013 57)⟩,⟨(R Z699 u74 74),Z1588,Z2486,Z3261⟩,⟨(R u18 (R u1 Z814 1) 18),(R u100 Z1867 100),(R u37 Z2706 37),Z3633⟩⟩,⟨⟨⟨Z188,Z3974,Z188,Z188⟩,(R u7 Z1132 7),Z2170,Z2886⟩,⟨⟨Z522,Z4120,Z522,Z522⟩,Z1384,(R u106 Z2367 106),(R u57 Z3117 57)⟩,⟨(R Z728 u143 143),Z1638,(R u18 Z2548 18),(R Z3316 u124 124)⟩,⟨(R u18 (R Z887 u2 2) 18),(R u101 Z1899 101),Z2758,Z3703⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3997,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1172 71),Z2221,(R u57 Z2920 57)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4147,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R (R (R u29 (R Z1468 u25 25) 29) u30 30) u157 157),Z2404,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z768,(R u101 (R u65 Z1698 65) 101),(R Z2618 u179 179),Z3384⟩,⟨Z952,(R u101 Z1938 101),Z2783,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,(R u100 Z2049 100),Z2815⟩,⟨⟨(R u71 Z367 71),Z4044,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1209,(R u37 Z2285 37),(R u121 Z2945 121)⟩,⟨(R (R Z649 u69 69) u93 93),Z1562,(R (R Z2458 u64 64) u176 176),(R (R Z3235 u64 64) u191 191)⟩,⟨Z798,(R u100 Z1846 100),Z2674,Z3505⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3956,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,Z1080,(R u121 Z2102 121),Z2857⟩,⟨⟨(R u26 (R u10 Z452 10) 26),Z4084,(R u26 (R u10 Z452 10) 26),(R u26 (R u10 Z452 10) 26)⟩,Z1231,Z2343,(R u121 Z3037 121)⟩,⟨(R Z703 u74 74),(R Z1600 u93 93),(R u57 Z2493 57),Z3293⟩,⟨(R u1 Z827 1),(R u37 Z1873 37),(R u37 Z2714 37),Z3651⟩⟩,⟨⟨⟨Z290,Z3979,Z290,Z290⟩,(R u7 Z1141 7),Z2185,Z2892⟩,⟨⟨Z529,Z4124,Z529,Z529⟩,Z1391,(R u106 Z2372 106),(R u121 Z3132 121)⟩,⟨(R u71 Z740 71),Z1644,Z2588,Z3321⟩,⟨Z922,(R u37 Z1906 37),Z2766,Z3746⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4004,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1184,Z2230,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185)⟩,⟨⟨(R Z593 u74 74),Z4152,(R Z593 u74 74),(R Z593 u74 74)⟩,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u157 157),Z2411,Z3198⟩,⟨Z773,(R (R (R (R Z1734 u2 2) u33 33) u36 36) u42 42),Z2641,Z3390⟩,⟨Z961,Z1958,Z2790,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3939,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u29 Z1028 29),(R u100 Z2055 100),Z2830⟩,⟨⟨Z386,Z4049,Z386,Z386⟩,Z1215,(R u101 Z2304 101),Z2999⟩,⟨(R u10 Z653 10),(R u29 Z1566 29),Z2463,Z3246⟩,⟨Z802,(R u100 Z1855 100),Z2680,Z3524⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3961,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1118,(R u106 Z2154 106),Z2863⟩,⟨⟨Z497,Z4094,Z497,Z497⟩,Z1341,(R Z2351 u42 42),(R u121 Z3041 121)⟩,⟨(R u7 Z713 7),Z1614,(R Z2511 u33 33),Z3300⟩,⟨(R u26 (R u18 Z866 18) 26),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u101 Z2732 101),Z3666⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3986,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1148 7),(R Z2194 u171 171),Z2904⟩,⟨⟨Z541,Z4130,Z541,Z541⟩,Z1426,Z2382,(R u121 Z3143 121)⟩,⟨(R u71 Z748 71),Z1652,(R Z2592 u82 82),Z3325⟩,⟨Z935,(R u37 Z1910 37),Z2770,Z3754⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4010,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1193,(R u106 (R u100 Z2251 100) 106),(R u121 Z2933 121)⟩,⟨⟨Z597,Z4157,Z597,Z597⟩,Z1546,Z2424,Z3205⟩,⟨Z777,(R u106 (R u100 Z1752 100) 106),Z2645,Z3425⟩,⟨(R u18 Z971 18),(R u37 (R u7 Z1974 7) 37),Z2794,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3945,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1053,Z2064,Z2837⟩,⟨⟨(R u10 (R u1 Z396 1) 10),Z4071,(R u10 (R u1 Z396 1) 10),(R u10 (R u1 Z396 1) 10)⟩,Z1221,(R u101 Z2313 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z676 u30 30) u142 142),Z1572,Z2482,Z3257⟩,⟨Z806,(R u100 Z1860 100),(R u100 Z2689 100),Z3550⟩⟩,⟨⟨⟨Z184,Z3969,Z184,Z184⟩,(R Z1125 u82 82),(R u106 (R Z2166 u74 74) 106),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,(R (R (R Z1364 u25 25) u28 28) u155 155),(R u106 Z2361 106),(R u57 Z3110 57)⟩,⟨(R u7 Z720 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2525 121),Z3310⟩,⟨(R u26 (R u18 Z875 18) 26),(R u101 Z1892 101),Z2753,Z3691⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3992,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1165 71),Z2217,Z2909⟩,⟨⟨(R u10 Z547 10),Z4142,(R u10 Z547 10),(R u10 Z547 10)⟩,(R (R Z1443 u90 90) u124 124),Z2389,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z758,Z1656,Z2607,Z3352⟩,⟨Z945,(R u101 Z1934 101),Z2777,Z3774⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4015,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1197,(R u100 Z2258 100),(R u121 Z2937 121)⟩,⟨⟨(R u29 Z605 29),Z4163,(R u29 Z605 29),(R u29 Z605 29)⟩,Z1553,Z2434,Z3209⟩,⟨Z787,(R u106 Z1756 106),(R u60 Z2649 60),Z3446⟩,⟨Z1001,(R u101 (R u71 Z2000 71) 101),Z2798,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3924,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1018 u82 82),(R Z2033 u36 36),Z2808⟩,⟨⟨(R u71 Z364 71),Z4040,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1203,Z2276,(R u121 Z2942 121)⟩,⟨Z629,Z1558,Z2450,(R (R Z3232 u64 64) u191 191)⟩,⟨Z795,(R u100 Z1799 100),Z2660,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3953,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1075 u69 69) u93 93),(R u121 (R u106 Z2093 106) 121),Z2850⟩,⟨⟨(R Z436 u74 74),Z4077,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1226,Z2332,(R u57 Z3014 57)⟩,⟨(R Z700 u74 74),Z1589,Z2487,Z3262⟩,⟨(R u18 (R u1 Z817 1) 18),(R u100 Z1868 100),(R u37 Z2708 37),Z3635⟩⟩,⟨⟨⟨Z247,Z3975,Z247,Z247⟩,(R u7 Z1135 7),Z2177,Z2887⟩,⟨⟨Z523,Z4121,Z523,Z523⟩,Z1388,(R u106 Z2368 106),(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u71 Z733 71),Z1640,(R u18 Z2554 18),Z3317⟩,⟨Z917,(R u101 Z1901 101),Z2762,Z3706⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3998,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1174 71),Z2222,(R u57 Z2923 57)⟩,⟨⟨Z577,Z4148,Z577,Z577⟩,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u157 157),Z2406,Z3186⟩,⟨Z770,(R u101 (R u65 Z1703 65) 101),(R Z2619 u179 179),Z3385⟩,⟨Z954,(R u101 Z1939 101),Z2784,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3932,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1022 u82 82),Z2051,Z2817⟩,⟨⟨(R u71 Z368 71),Z4045,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1210,(R u37 Z2287 37),(R u121 Z2977 121)⟩,⟨(R (R Z650 u69 69) u93 93),Z1563,(R (R Z2459 u64 64) u176 176),(R (R Z3236 u64 64) u191 191)⟩,⟨Z799,(R u100 Z1848 100),(R u100 Z2676 100),Z3506⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3958,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,(R u18 Z1083 18),(R u121 Z2106 121),Z2858⟩,⟨⟨(R (R u10 (R Z462 u2 2) 10) u42 42),Z4088,(R (R u10 (R Z462 u2 2) 10) u42 42),(R (R u10 (R Z462 u2 2) 10) u42 42)⟩,(R u121 Z1276 121),Z2344,(R u121 Z3038 121)⟩,⟨(R Z704 u74 74),(R Z1603 u93 93),(R u57 Z2497 57),Z3294⟩,⟨(R u65 Z849 65),(R u37 Z1879 37),(R u37 Z2716 37),Z3661⟩⟩,⟨⟨⟨Z293,Z3980,Z293,Z293⟩,(R u7 Z1143 7),Z2188,Z2893⟩,⟨⟨Z535,Z4125,Z535,Z535⟩,Z1392,(R u106 Z2373 106),(R u121 Z3136 121)⟩,⟨(R u71 Z742 71),Z1647,(R Z2589 u82 82),Z3322⟩,⟨Z924,(R u37 Z1907 37),Z2767,Z3749⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4006,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1187,(R u60 Z2233 60),(R u121 Z2930 121)⟩,⟨⟨(R Z594 u74 74),Z4153,(R Z594 u74 74),(R Z594 u74 74)⟩,Z1540,Z2414,Z3202⟩,⟨Z774,(R u106 (R u100 Z1749 100) 106),Z2642,Z3412⟩,⟨Z964,(R u37 (R u7 Z1962 7) 37),Z2791,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3940,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u29 Z1032 29),(R u100 Z2056 100),Z2832⟩,⟨⟨Z387,Z4066,Z387,Z387⟩,Z1217,(R u101 Z2307 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z656,(R u29 Z1568 29),Z2465,Z3247⟩,⟨Z803,(R u100 Z1857 100),(R u100 Z2683 100),Z3525⟩⟩,⟨⟨⟨Z181,Z3963,Z181,Z181⟩,Z1122,(R u106 Z2157 106),Z2869⟩,⟨⟨Z499,Z4096,Z499,Z499⟩,Z1358,(R Z2354 u42 42),(R Z3050 u124 124)⟩,⟨(R u7 Z714 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2516 121),Z3304⟩,⟨(R u18 Z868 18),(R u101 Z1889 101),(R u101 Z2736 101),Z3668⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3988,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1149 7),(R Z2195 u171 171),Z2906⟩,⟨⟨Z544,Z4131,Z544,Z544⟩,Z1428,Z2383,(R Z3155 u93 93)⟩,⟨(R u71 Z749 71),Z1653,(R Z2593 u82 82),Z3327⟩,⟨(R Z938 u3 3),(R u37 Z1913 37),Z2771,Z3756⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4011,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1194,(R u106 Z2253 106),(R u121 Z2934 121)⟩,⟨⟨(R Z598 u74 74),Z4158,(R Z598 u74 74),(R Z598 u74 74)⟩,(R (R Z1547 u90 90) u93 93),Z2427,Z3206⟩,⟨Z778,(R u106 (R u100 Z1753 100) 106),Z2646,Z3427⟩,⟨(R u18 Z973 18),(R u101 (R u71 Z1988 71) 101),Z2795,Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3947,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,Z1056,(R u57 Z2076 57),Z2839⟩,⟨⟨(R u1 Z398 1),Z4072,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1222,(R u101 Z2317 101),(R u57 Z3010 57)⟩,⟨Z680,Z1584,Z2483,Z3258⟩,⟨Z808,(R u100 Z1864 100),(R u100 Z2692 100),Z3551⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3970,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1127 u82 82),(R u106 (R Z2167 u74 74) 106),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R Z514 u3 3),Z4117,(R Z514 u3 3),(R Z514 u3 3)⟩,(R (R (R Z1365 u25 25) u28 28) u155 155),(R u106 Z2362 106),(R u57 Z3111 57)⟩,⟨(R u7 Z722 7),Z1633,(R u121 Z2529 121),(R Z3311 u124 124)⟩,⟨(R u18 Z877 18),(R u101 Z1895 101),Z2754,Z3696⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3993,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1167 71),Z2218,Z2910⟩,⟨⟨(R u10 Z550 10),Z4143,(R u10 Z550 10),(R u10 Z550 10)⟩,(R (R Z1444 u90 90) u124 124),Z2392,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z761,Z1657,Z2613,Z3353⟩,⟨Z947,(R u101 Z1935 101),Z2778,Z3811⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4016,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1199,(R u106 (R u100 Z2260 100) 106),(R u121 Z2938 121)⟩,⟨⟨(R u29 Z609 29),Z4164,(R u29 Z609 29),(R u29 Z609 29)⟩,(R u29 Z1554 29),Z2435,Z3210⟩,⟨Z788,(R u106 Z1758 106),Z2651,Z3449⟩,⟨Z1003,Z2011,Z2799,Z3910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469923 ok2469923)
