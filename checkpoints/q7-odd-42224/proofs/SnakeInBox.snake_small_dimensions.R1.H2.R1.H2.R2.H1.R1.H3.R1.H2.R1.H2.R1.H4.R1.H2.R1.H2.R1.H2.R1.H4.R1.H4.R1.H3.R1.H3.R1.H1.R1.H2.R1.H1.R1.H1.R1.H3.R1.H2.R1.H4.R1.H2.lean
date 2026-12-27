import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 126457259802696) (lf 2113570) (lf 2113570)) (lf 1062946280693907620) (lf 122609976533143) (lf 1007699)) (node (lf 927837191354318982) (lf 101167352037526) (lf 105785658228184424664121374) (lf 3187075)) (node (lf 1302559) (lf 9445602264933327044768) (lf 1071984270166769830) (lf 3211615)) (node (lf 125905692565637) (lf 5436448837) (lf 139104127639781) (lf 11544100904))) (node (node (node (lf 13221798021) (lf 17046683727) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 729161) (lf 8389615723)) (node (lf 14026940553) (lf 67074236170266) (lf 53332690051105) (lf 3244303)) (node (lf 12819095703) (lf 1630279) (lf 7047258185) (lf 1245319)) (node (lf 10847144912193109418018) (lf 1695823) (lf 69826572574827) (lf 1597612))) (node (node (node (lf 92919001391241) (lf 139653278580836) (lf 92919001391241) (lf 92919001391241)) (lf 62125695639569) (lf 6376087579) (lf 16980484317)) (node (lf 118209782161559) (lf 4228309039) (lf 9445746397715736690848) (lf 3277089)) (node (lf 106113677893785) (lf 3837319128084159971336) (lf 132506789159081) (lf 17046757502)) (node (lf 26940786663461) (lf 62127843385361) (lf 140203773452463) (lf 117659958689846))) (node (node (lf 253969) (lf 106114751733905) (lf 139103053766813) (lf 141304359002353)) (node (lf 6107160603) (lf 1144019320927797406) (lf 486445941139210276) (lf 3211591)) (node (lf 11208532131) (lf 647245) (lf 16040943787) (lf 17046896766)) (node (lf 6789194545579406164104) (lf 712787) (lf 132507192107185) (lf 138551351017536)))) (node (node (node (node (lf 1597573) (lf 14362001487) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 118761685827734) (lf 2064612)) (node (lf 2214731785) (lf 106115288719513) (lf 140202833862871) (lf 3260675)) (node (lf 6375612447) (lf 1613893) (lf 7047274597) (lf 3342687)) (node (lf 1026915284316102788) (lf 7315497029) (lf 132507057823949) (lf 109962437656616))) (node (node (node (lf 1368199) (lf 126458199326806) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 119311441666201) (lf 8523833435)) (node (lf 7674638256168252833928) (lf 1024061) (lf 436900847076114464) (lf 3162391)) (node (lf 1318945) (lf 1468229559387799623) (lf 7584161833) (lf 12214919222)) (node (lf 100617059377319) (lf 909391) (lf 69826438324327) (lf 14362706006))) (node (node (node (lf 6198790635083801870468) (lf 138554572243056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318524526761) (lf 14967070875) (lf 69826438225983)) (node (lf 6715326495144419672198) (lf 8523341855) (lf 6778806307) (lf 3227943)) (node (lf 123708011454621) (lf 119311039013063) (lf 1080992018976014504) (lf 12215058486)) (node (lf 468400752277372936) (lf 101553901350691461298487312) (lf 9372026984762097385646) (lf 131953610063926))) (node (node (lf 647199) (lf 499749) (lf 139103053652125) (lf 141304358904001)) (node (lf 120407060603027) (lf 35738289143856) (lf 61029808365639) (lf 3342663)) (node (lf 1351717) (lf 876635) (lf 68727060930667) (lf 12886179904)) (node (lf 8560118009301034123400) (lf 761939) (lf 141303419314353) (lf 14362894422)))) (node (node (node (node (lf 1597587) (lf 15301640271) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 6510288983) (lf 974903)) (node (lf 5436088337) (lf 101717040758936) (lf 122610245099679) (lf 3350935)) (node (lf 6375858207) (lf 1459221259950293061) (lf 62129454243913) (lf 3211631)) (node (lf 30239724216359) (lf 15906513101) (lf 132507057627309) (lf 123156577386536))) (node (node (node (lf 145138219352073) (lf 125359358771296) (lf 145138219352073) (lf 145138219352073)) (lf 16040583343) (lf 119311374549144) (lf 2072701)) (node (lf 47832447049751) (lf 4362592303) (lf 123710025179345) (lf 3326231)) (node (lf 1297089471455674384) (lf 8486466157489704943750) (lf 128108608659657) (lf 1105999)) (node (lf 127005875298467) (lf 1958095) (lf 110621361574202983892762670) (lf 16107536496))) (node (node (lf 95117487743109) (lf 132503030849705) (lf 68725987057755) (lf 572024230268092478)) (node (lf 119307817394313) (lf 106115691372703) (lf 1876069) (lf 3244331)) (node (lf 123708011454609) (lf 128106595147913) (lf 8255283307) (lf 1245263)) (node (lf 128104447402149) (lf 132505178579089) (lf 62129856946225) (lf 109964048269376))) (node (node (lf 1302673) (lf 34088551759894) (lf 69825498701915) (lf 141304224555201)) (node (lf 121506572230797) (lf 106115691389089) (lf 4353900032388126785574) (lf 3260747)) (node (lf 6778331173) (lf 1794253) (lf 68727060930637) (lf 1695900)) (node (lf 96218878664867) (lf 1761367) (lf 8892402629997261095088) (lf 16107724912)))) (node (node (node (node (lf 11074084997) (lf 16107044943) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 6510288983) (lf 7986798679)) (node (lf 10805715085) (lf 8254890027) (lf 9371954918371161129118) (lf 3326217)) (node (lf 14966595743) (lf 125907840311429) (lf 57731273269289) (lf 3342703)) (node (lf 56628540137507) (lf 13758931085) (lf 139104127393965) (lf 138549740404776))) (node (node (node (lf 110510650499205) (lf 139653010145376) (lf 110510650499205) (lf 110510650499205)) (lf 62125695688745) (lf 6241869907) (lf 68727664771132)) (node (lf 100615582834835) (lf 35738356211743) (lf 9445746397716005191888) (lf 3326235)) (node (lf 106113677910169) (lf 3837319128084159971396) (lf 128108608430249) (lf 15301927012)) (node (lf 8486322021408760414342) (lf 62128917192781) (lf 132507192058031) (lf 13087719478))) (node (node (lf 95118293049477) (lf 132503030833321) (lf 8389369933) (lf 140754603065534)) (node (lf 972878684850667656) (lf 140200551833775) (lf 59930162274341) (lf 3326257)) (node (lf 6644080675) (lf 7969930299079227113608) (lf 7449960491) (lf 15302066276)) (node (lf 101716168319113) (lf 132506252353681) (lf 508967238281003056) (lf 123158187999296))) (node (node (lf 1433735) (lf 105015642742935) (lf 69825498701855) (lf 1157564759124213952)) (node (lf 120957017759898) (lf 869299194036617376) (lf 130857454854342) (lf 3211601)) (node (lf 125905692565667) (lf 1794243) (lf 13429788191944845590604) (lf 15436316774)) (node (lf 128654538793122) (lf 4353854988144777773078) (lf 1007735) (lf 13893173320))))) (node (node (node (node (node (lf 1106053) (lf 131954818023496) (lf 1106053) (lf 1106053)) (lf 8707655931444491223180) (lf 122060287959238) (lf 811091)) (node (lf 1187857) (lf 855785096552431766) (lf 105785658223678075989245982) (lf 3195139)) (node (lf 2214846491) (lf 1153027619828400288) (lf 130857387475110) (lf 3244383)) (node (lf 1026915284316102818) (lf 6241787981) (lf 130307900350637) (lf 100066832859176))) (node (node (node (lf 882795696314450053) (lf 17047347326) (lf 882795696314450053) (lf 882795696314450053)) (lf 12819243183) (lf 6510288969) (lf 8389615707)) (node (lf 11879587985) (lf 67074370387994) (lf 53332689952801) (lf 3260687)) (node (lf 14966579351) (lf 56630687899719) (lf 7047258153) (lf 1278087)) (node (lf 96218610196643) (lf 663631) (lf 69826572574823) (lf 13423181896))) (node (node (node (lf 110511187435657) (lf 131956831289446) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446929) (lf 4501428942933745877018) (lf 140754468831452)) (node (lf 100615985488019) (lf 4228309023) (lf 9445746396616225063072) (lf 3326241)) (node (lf 123705863938201) (lf 3837319128084159954952) (lf 1080992019110461640) (lf 1278104)) (node (lf 22542605918217) (lf 62128917192721) (lf 9372026984762366017742) (lf 123157516910646))) (node (node (lf 385041) (lf 132504104607913) (lf 139103322218701) (lf 141304359002337)) (node (lf 155037179559963) (lf 1581121) (lf 15638241445) (lf 3227975)) (node (lf 11476967587) (lf 745549) (lf 130857723322538) (lf 11275567144)) (node (lf 8560118009301034123428) (lf 745555) (lf 141303419363561) (lf 139650862661696)))) (node (node (node (node (lf 1204359) (lf 14362992726) (lf 1204359) (lf 1204359)) (lf 3288719403) (lf 999917878962077846) (lf 1040503)) (node (lf 3288473609) (lf 101717107875993) (lf 123710025162911) (lf 3285391)) (node (lf 2080595991) (lf 5167980613) (lf 57731273498697) (lf 3178861)) (node (lf 1368103) (lf 7315628109) (lf 132507057823917) (lf 11274936360))) (node (node (node (lf 1630343) (lf 131955757547606) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 123709622395033) (lf 1040507)) (node (lf 10403111059) (lf 8389140541) (lf 436900846807679008) (lf 3211543)) (node (lf 53330676293663) (lf 127008023060679) (lf 62129453998121) (lf 12886007872)) (node (lf 127005338443943) (lf 1712335) (lf 69826438291503) (lf 15033794656))) (node (node (node (lf 7379454313395251101828) (lf 139654083887216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751783085) (lf 122060556427418) (lf 572024230805094494)) (node (lf 88520954929289) (lf 69823216672815) (lf 7181492323) (lf 3309863)) (node (lf 106113677861009) (lf 114912455614601) (lf 1925227) (lf 12886147136)) (node (lf 468400752277356552) (lf 123709085556937) (lf 9372022478413690945710) (lf 138550679928886))) (node (node (lf 647215) (lf 491556) (lf 1135030266232520908) (lf 141304358772929)) (node (lf 120407194820755) (lf 35738289143840) (lf 61029808136231) (lf 3162443)) (node (lf 2751766563) (lf 1486246157188972620) (lf 68726792478821) (lf 1597596)) (node (lf 8560118009301034107016) (lf 680005) (lf 132506789224625) (lf 15033983072)))) (node (node (node (node (lf 1597603) (lf 15302516836) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 5973401673) (lf 8523800679)) (node (lf 5436219409) (lf 105565532782744) (lf 140202699612319) (lf 3178761)) (node (lf 3468267126628559306774) (lf 125907840344261) (lf 62129454243881) (lf 3244399)) (node (lf 56628003282983) (lf 14027432077) (lf 139104127590605) (lf 125355600674856))) (node (node (node (lf 145140366835721) (lf 126458870415456) (lf 145140366835721) (lf 145140366835721)) (lf 8781505959783715651750) (lf 123159866572952) (lf 68727732019293)) (node (lf 152835740385303) (lf 4362592287) (lf 123709890961617) (lf 3195163)) (node (lf 88521357631641) (lf 1646665) (lf 128108608659625) (lf 1695879)) (node (lf 127005875364007) (lf 1712209) (lf 132507192090855) (lf 16912842876))) (node (node (lf 95118293082253) (lf 132504104607919) (lf 8389369947) (lf 572022031244836926)) (node (lf 828750302635278472) (lf 140200686117047) (lf 59930162520133) (lf 3309867)) (node (lf 1335331) (lf 128107668906181) (lf 7315742763) (lf 1695896)) (node (lf 97318121824393) (lf 132506252353737) (lf 62129856716849) (lf 12885549120))) (node (node (lf 1433745) (lf 64875347238950) (lf 53332690034719) (lf 141303419248833)) (node (lf 121506840682637) (lf 141300197744817) (lf 4353927054535982366758) (lf 3293515)) (node (lf 1315106069458231330) (lf 1925325) (lf 68726792429645) (lf 14362574934)) (node (lf 129204361732267) (lf 47834326425623) (lf 9445818464107209818288) (lf 16913031292)))) (node (node (node (node (lf 13221568645) (lf 16107823216) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 5973401673) (lf 7986798647)) (node (lf 14026940557) (lf 34088887336986) (lf 9371950412022486253726) (lf 3326221)) (node (lf 10671579287) (lf 1026932878649893058) (lf 7584161893) (lf 3252619)) (node (lf 56628540203047) (lf 15906611405) (lf 8855504637150434525356) (lf 139649252048936))) (node (node (node (lf 92919001325701) (lf 126459138850916) (lf 92919001325701) (lf 92919001325701)) (lf 62126769446959) (lf 8255152219) (lf 563017030879117372)) (node (lf 118207768879251) (lf 69823350956087) (lf 8302034753247350751392) (lf 3178785)) (node (lf 123705863954585) (lf 3246987285079943315464) (lf 132506789388489) (lf 15436144742)) (node (lf 8486322024707362447494) (lf 53331750395921) (lf 140203907735727) (lf 109963377180726))) (node (node (lf 112711552966797) (lf 106114751766673) (lf 12839492374438441861196) (lf 140754602934462)) (node (lf 7969822190145161576584) (lf 140200551833759) (lf 486445941139456068) (lf 3350935)) (node (lf 2886000675) (lf 8560226109437932765320) (lf 7181459499) (lf 15436284006)) (node (lf 128105521160357) (lf 8265082710607389065360) (lf 508967238012370992) (lf 125357211287616))) (node (node (lf 1433759) (lf 855785096552431766) (lf 69825364451415) (lf 1157564758318907584)) (node (lf 990879889489084556) (lf 1153027620231119024) (lf 130857454854310) (lf 3244369)) (node (lf 95119098552453) (lf 1925315) (lf 132507057873125) (lf 16107405424)) (node (lf 97318390243469) (lf 4353827965996922093590) (lf 974947) (lf 117661166649416))))) (node (node (node (node (node (lf 1204357) (lf 138551887888456) (lf 1204357) (lf 1204357)) (lf 1062946280693907596) (lf 999917878962077846) (lf 67078128943186)) (node (lf 2214731789) (lf 104465886920854) (lf 123710025195735) (lf 3227907)) (node (lf 2214846487) (lf 1614019) (lf 1908841) (lf 3277151)) (node (lf 1026913085091496068) (lf 7315529805) (lf 139104127639725) (lf 105564391079976))) (node (node (node (lf 1122439) (lf 123159664394326) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 123709622509769) (lf 1024123)) (node (lf 14027071633) (lf 532541) (lf 436900847076180048) (lf 3293455)) (node (lf 14966841503) (lf 1468220762757857351) (lf 57731139051561) (lf 11275395112)) (node (lf 100616656707747) (lf 647239) (lf 62129856897071) (lf 1409103))) (node (node (node (lf 110512261177481) (lf 138553901154406) (lf 110512261177481) (lf 110512261177481)) (lf 11215908654132681310224) (lf 14967087323) (lf 2089087)) (node (lf 118209782145171) (lf 8523341879) (lf 6913040483) (lf 3178789)) (node (lf 106113677893777) (lf 114912455614661) (lf 1080992019110461608) (lf 11275534376)) (node (lf 468400752277372964) (lf 101553310987325458780586000) (lf 8855513644349823500462) (lf 125356540198966))) (node (node (lf 647185) (lf 132503030800529) (lf 123709890863261) (lf 141304359002305)) (node (lf 87421711769747) (lf 35738356260897) (lf 1062977070777794724) (lf 3260743)) (node (lf 11476983971) (lf 745551) (lf 1941613) (lf 1409180)) (node (lf 8560081976655523119240) (lf 6107619411) (lf 141303419363505) (lf 13423370312)))) (node (node (node (node (lf 1335431) (lf 15033172047) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 122060220711062) (lf 974951)) (node (lf 5435957257) (lf 106115288604825) (lf 140202833862815) (lf 3293443)) (node (lf 4228112407) (lf 6778593349) (lf 57731273498665) (lf 3195245)) (node (lf 30239321546787) (lf 14027432133) (lf 139104396091597) (lf 13892911144))) (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 123159866687688) (lf 1007723)) (node (lf 10335994003) (lf 1564735) (lf 436899747296051232) (lf 3227927)) (node (lf 53330676293649) (lf 7896134315035445444742) (lf 7047028777) (lf 1597575)) (node (lf 127005875314855) (lf 1695943) (lf 110620845065368920025317422) (lf 15302230116))) (node (node (node (lf 17985798157) (lf 139654889193596) (lf 17985798157) (lf 17985798157)) (lf 132503030849709) (lf 1810525) (lf 572024230805094462)) (node (lf 119307817394327) (lf 69823216672799) (lf 6913024035) (lf 3326247)) (node (lf 123705863905425) (lf 128107668906183) (lf 7449976939) (lf 1597592)) (node (lf 97318121824421) (lf 132505178579145) (lf 1974385) (lf 139650191573046))) (node (node (lf 1216014783430770704) (lf 1499191) (lf 1826911) (lf 141304224686305)) (node (lf 119857371906203) (lf 35738289045536) (lf 4353927054535982596166) (lf 3195211)) (node (lf 55528088969251) (lf 1695949) (lf 68727060930661) (lf 13423050824)) (node (lf 1400875) (lf 761925) (lf 9445818464107210014928) (lf 15302418532)))) (node (node (node (node (lf 873787397950718084) (lf 15435874383) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243499) (lf 729175) (lf 8523800663)) (node (lf 2951695242168969035784) (lf 4228358187) (lf 140202699579551) (lf 3211529)) (node (lf 10805829783) (lf 112713432342661) (lf 7047274569) (lf 3285391)) (node (lf 56628540153895) (lf 14832738501) (lf 139104127590573) (lf 126455112319016))) (node (node (node (lf 145140367032329) (lf 131956428636256) (lf 145140367032329) (lf 145140367032329)) (lf 1450033) (lf 1794139) (lf 68727664902236)) (node (lf 152837887868951) (lf 8523358271) (lf 141302345474265) (lf 3244315)) (node (lf 106113677910173) (lf 44535120453701) (lf 132506789404873) (lf 14362402902)) (node (lf 6715398561535624495238) (lf 53331750395977) (lf 140203907735787) (lf 17047060606))) (node (node (lf 112710479126669) (lf 106114751766697) (lf 6510321741) (lf 140203773386943)) (node (lf 972865490711134344) (lf 140200686117039) (lf 59930162520101) (lf 3178801)) (node (lf 2617548835) (lf 128107668971721) (lf 7449960547) (lf 14362542166)) (node (lf 101716168335497) (lf 123709085524113) (lf 62129722499121) (lf 13893107776))) (node (node (lf 1695889) (lf 64875347238934) (lf 69825498701911) (lf 1157564759124345056)) (node (lf 87971467575436) (lf 141300197744801) (lf 4353927053985891008550) (lf 3342667)) (node (lf 95119098552483) (lf 1794255) (lf 13429734148749317144652) (lf 15033663584)) (node (lf 129204227498147) (lf 52232641372183) (lf 9445818464106941382832) (lf 17047249022)))) (node (node (node (node (lf 11074117765) (lf 16912449615) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 6510288969) (lf 7986667575)) (node (lf 10805715081) (lf 67074370535466) (lf 1843297) (lf 3162383)) (node (lf 12819095707) (lf 918844288368394372) (lf 62129454227529) (lf 3187075)) (node (lf 10846928735012546469922) (lf 14832738445) (lf 1957999) (lf 12215222326))) (node (node (node (lf 110511187370117) (lf 131956697071716) (lf 110511187370117) (lf 110511187370117)) (lf 35737416572945) (lf 6241869851) (lf 68726725247036)) (node (lf 100615985504407) (lf 69823350956079) (lf 9445746397716005191840) (lf 3211553)) (node (lf 123708011454623) (lf 3837283095438648967176) (lf 132506789388457) (lf 16107233392)) (node (lf 8486322024707295297670) (lf 62128917192777) (lf 140203773485287) (lf 12214460470))) (node (node (lf 918820095555379332) (lf 132504104607917) (lf 139103322218715) (lf 1153061708313116862)) (node (lf 972878685320454280) (lf 864796144030826654) (lf 486445941139456036) (lf 3178821)) (node (lf 6644097059) (lf 8560262138234951729288) (lf 16040960235) (lf 16107372656)) (node (lf 128104984289417) (lf 8855378520966094717072) (lf 508966138500743216) (lf 126456722931776))) (node (node (lf 1695903) (lf 104465954168998) (lf 69825364418591) (lf 1157563658807279808)) (node (lf 120956816408716) (lf 1153027620231119008) (lf 1071984270166769830) (lf 3342673)) (node (lf 125905692598437) (lf 1925339) (lf 139104396091627) (lf 16912711804)) (node (lf 130304007577741) (lf 4353854988144777674774) (lf 974931) (lf 123158724870216))))) (node (node (node (node (node (lf 1335429) (lf 139651399532616) (lf 1335429) (lf 1335429)) (lf 1062946280693858444) (lf 122060287959190) (lf 2072805)) (node (lf 5435957261) (lf 106115288719529) (lf 140202833862875) (lf 3252619)) (node (lf 4228128799) (lf 1630403) (lf 62129454243941) (lf 3318163)) (node (lf 1026915284114751620) (lf 6241755205) (lf 139104396091621) (lf 13087604776))) (node (node (node (lf 1237127) (lf 125358687682646) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 123709622509721) (lf 8523833451)) (node (lf 14027202705) (lf 8389140541) (lf 436900847076180000) (lf 3326223)) (node (lf 8191210140627843104918) (lf 1468229558850879559) (lf 7584161865) (lf 1409159)) (node (lf 127004935774371) (lf 778319) (lf 69826572574767) (lf 1695916))) (node (node (node (lf 110512261243017) (lf 139653412798566) (lf 110512261243017) (lf 110512261243017)) (lf 11216124826914795094032) (lf 14832853147) (lf 69827243663423)) (node (lf 118209782210711) (lf 8523341871) (lf 7181475939) (lf 3211559)) (node (lf 123705863938193) (lf 110514274869385) (lf 1049465172316979368) (lf 1409176)) (node (lf 468396903785332744) (lf 101553901283135817486237712) (lf 9372026984762365821102) (lf 126456051843126))) (node (node (lf 385055) (lf 132504104607889) (lf 139103322218653) (lf 141304358904033)) (node (lf 120407194837147) (lf 35738356162593) (lf 1892455) (lf 3293511)) (node (lf 93469629776035) (lf 876623) (lf 62129722712165) (lf 12215091254)) (node (lf 8560118005452542083208) (lf 6241804357) (lf 132507191877809) (lf 1597519)))) (node (node (node (node (lf 1335443) (lf 15034081376) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 1777753) (lf 974935)) (node (lf 3288604689) (lf 105565532897448) (lf 140202699612375) (lf 3326211)) (node (lf 6375596055) (lf 6778626117) (lf 7584161895) (lf 3309933)) (node (lf 56627600613411) (lf 14832771277) (lf 139104396091565) (lf 117659019165736))) (node (node (node (lf 40134926016521) (lf 139652339056726) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 123159866687640) (lf 1007707)) (node (lf 1237015) (lf 4362592311) (lf 123710025212113) (lf 3277079)) (node (lf 1297071879269629968) (lf 8486430125394151096454) (lf 132506789404901) (lf 13422878792)) (node (lf 100617059360931) (lf 1827023) (lf 110621361578709332567638062) (lf 15436447846))) (node (node (lf 86321394720901) (lf 106114751783081) (lf 6510321755) (lf 572024230804963390)) (node (lf 119307280507017) (lf 106115691372719) (lf 7181459491) (lf 3195179)) (node (lf 123708011454617) (lf 119310502125705) (lf 7315742819) (lf 13423018056)) (node (lf 92919941079177) (lf 132506252353741) (lf 62129856946257) (lf 13087801408))) (node (node (lf 1187975) (lf 34638307581975) (lf 53332690034775) (lf 141304224686273)) (node (lf 119857371898002) (lf 35738154827808) (lf 4353927054535982596134) (lf 3244363)) (node (lf 6778298403) (lf 1679555) (lf 62129722662989) (lf 1278031)) (node (lf 1342130966160039970) (lf 50583441129540) (lf 9445818464107210014896) (lf 15436636262)))) (node (node (node (node (lf 9463472261) (lf 15436734566) (lf 9463472261) (lf 9463472261)) (lf 7449468971) (lf 53332287348809) (lf 8523800631)) (node (lf 9731940489) (lf 8254906429) (lf 8265145767599913156766) (lf 3227913)) (node (lf 12819112095) (lf 125907571875973) (lf 7047274537) (lf 3309935)) (node (lf 30239724199971) (lf 15906480325) (lf 130307497500845) (lf 131952670539816))) (node (node (node (lf 92918464454789) (lf 138553498501216) (lf 92918464454789) (lf 92918464454789)) (lf 35737416622121) (lf 6376104027) (lf 68727664902204)) (node (lf 87421443301523) (lf 35738356211759) (lf 141302345441489) (lf 3277083)) (node (lf 123705863954589) (lf 44535120453641) (lf 132506789404841) (lf 15033491552)) (node (lf 8486285992611741450374) (lf 62127843418185) (lf 140203907735783) (lf 105565330604086))) (node (node (lf 112711552868493) (lf 97318390276241) (lf 8389402717) (lf 140754603065566)) (node (lf 972878685320454294) (lf 140200686117023) (lf 55531981545509) (lf 3244337)) (node (lf 2885984291) (lf 8560262142083443769540) (lf 8255299691) (lf 15033630816)) (node (lf 97318121808009) (lf 132505178546321) (lf 508967238281003088) (lf 117660629778496))) (node (node (lf 1302663) (lf 64874877337622) (lf 53332690001951) (lf 1157564759124345024)) (node (lf 990879889489084556) (lf 141300197695665) (lf 131407143297191) (lf 3178833)) (node (lf 125905424130211) (lf 1925327) (lf 13429788193594314408012) (lf 15302099044)) (node (lf 128654404575394) (lf 4353854988144777773126) (lf 9445818463007429755056) (lf 13422420040)))) (node (node (node (node (lf 13221601413) (lf 16913129596) (lf 13221601413) (lf 13221601413)) (lf 11879702699) (lf 794713) (lf 8523849851)) (node (lf 11879456905) (lf 67074370535450) (lf 53332690051153) (lf 3211535)) (node (lf 14966579355) (lf 1026932878448541828) (lf 62129454227497) (lf 3219847)) (node (lf 10847144907794660253730) (lf 15906480269) (lf 62129856929895) (lf 12886310976))) (node (node (node (lf 110512261111941) (lf 138553766936676) (lf 110512261111941) (lf 110512261111941)) (lf 62126769446953) (lf 8255168603) (lf 141304224653533)) (node (lf 118208171548823) (lf 69823350956063) (lf 9445746397716005126304) (lf 3244321)) (node (lf 88521223381137) (lf 3837319124235667931144) (lf 128108474212521) (lf 16912539772)) (node (lf 1384489) (lf 53331750363153) (lf 140203773485231) (lf 13893025846))) (node (node (lf 918828891648401540) (lf 132503030833297) (lf 123709890977949) (lf 140203706269886)) (node (lf 1269787) (lf 1144019871287591070) (lf 468429893160960036) (lf 3195205)) (node (lf 441375855776923683) (lf 8560262142083443769480) (lf 15906726059) (lf 16912679036)) (node (lf 128105521160329) (lf 8855446076609906966672) (lf 132507192107241) (lf 131954281152576))) (node (node (lf 1695919) (lf 104465954168982) (lf 105784551419033653416149022) (lf 3162371)) (node (lf 120957017759884) (lf 1153027620231053472) (lf 127558852591782) (lf 3277149)) (node (lf 125905424130181) (lf 1053962173398220994) (lf 132507057873069) (lf 17046929534)) (node (lf 792728653582860428) (lf 122610110881991) (lf 1007715) (lf 125357748158536))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x934040455b855209ac0ac80010d0a1c6c35a868f0db61bd4312845308b228741b582c30ab6289607182a0944702dc056488580862212510c61112ea114c50e4a1f88ae25d250ec2a90c4a09d414e829f04d6055c085868781c6000434386b48ddb0dac2d686ed0e3e1c4250dc42b07a612ea50cc46d0805285e20a8754942b111432d4a1387360e741024a11804e00a41424a0f81821012506c04701b9282e30f863494131d140b88758940f0e3c1cd85f2940b05c441e4a038b161392500c2a910ed27fe1f080b493c7278c0e549fd88fa11ec44d49fb93860fba4fcc6690b6e17ba4f7c9ef00d927de252833507ed27d6210841f0ff927ce0c6815e93e301b409789ef8d3a1c7435d49ed8b1626fa4f5c07300e20b820efc1df06b127a62de865893cf06542d184f288170cac20549e5815e035a4f1c02d01a91a8e38a86a293c30f0c12085da93bf159410349dd8b3a14024a9c60b12a5276e20f875693b3062c0b481e493af05c43d649d5883e105441249d38c1e18443e0488587ae221218fc305063d274615682fe939f14d42db85f4939b04a417f49cb8b6a15fc2f949c991c6020412582fe938f0f8420a83ee938b048405649c38c060fac26f49c1889a25d24dfc17d09c926f6060840691bf09fc13e80bd11bd26ee15689b98b3a19324dbc1210101252630589489127167444948b385fa0c0c09088b2936b0b44167808093670c241ab49b1855a21524d7c02900561402444c8890a5a14543ca488991121e224d6c261116526ae13c81e093530b6416d8080934f030406d49a58c72268e30083ee93430f841fd499f8356170427d499d8c3e18e24cdc0af133311b4203499784ca265602281e893270f9423783f69323187c327498f80a604fc07f498d8e3a19fc000498b841a09ca4c4c04703d1261e18483ee930b14c427c46978e361a5a49cc63d0c6a09a449c49838b6e13e245cc2871171260612a82fa80bb0e7402e497f85561f8a4bec6f506d525ee0b8851f039525e61df8340916f0a0413f822d116d25de22b89198c4a24621a7c407069e10324bac2a9119125ce023835c92e3132c266886692d700b44b5496f865613e24a7c30d129d25b61de834292d7062c0e44969864613c24b3c25b0496020242fc3f506810916122885f00d91a7e34f806c92cb1314276496382e2244a4b0c195055e257e308827292bb0abc139495b835a09f24acc2ad04fd255e1de84ac92ab031414049538c221f32377c6ef06d525461f083ee929f131426d493b8182102228ec30d0a3a1382055c0ab12752536060827e92970ab413e49498c1a211a4a3c0c1051609fa1cfc1410c860e7c07f494584c617da4a1c0cb03c11bc60d2827c8d170dac34586f09283016c103493f83220b04139493d844e05940fc493b823603ba49cc5ff09b9222e09d888a926f03041404935865614c427f493389ba17fc31b41898a1a06540e241838306001c0c44931829609841468300925f15b431b40a38232028c040492d830205e400a492b817e101a494c5b5124f15f42f649258b6613e2491c4850805248605e8080923f121c32b491d82520baa48dc59d09f52466155863884a30944040425384ce094c040491787ae0202375c0a3044a0202340c6810dd60daa48ac0c11195244e152826a9223131426e490f8e3e1a0a486c3310a720cb2485c61f0c6d24262a6855509b5241e08f8449093124161f083f88ca70cfc04683388ca3194c2fc8650920718ac14e49018282050c3ec48ff8c2e0b1413a48c7829e231a475c42b11d523f645f879291f708b40f448f98b46175a47bc32b081923d6376836a91e714e43ee48f18cc623be244865a91db0b143f148eb82860352474c4750c9d239e1e9842b0985239633282fd11c70b5416b808091c307a40b081ea91bf06a404048dd85561d7a46dc2ab0f65236612c817d03d5235e0bb81e691ab09642c785f691a70b6c13f48d1835a079a467c5b70cb1233635786e58e2a1b92465c32b081123263128638918f19c418141a383460792462c8bf0fb5230e0d2828091830b4c32c48bf898a142426f48bd802a22ee182830706b922e60d488b4916f045c04048b5859e09ea459c24f010122c61af835d071a0c7a457c32b09fd22b635586b38e3e1aca455c8ab04aa09643ef48ab8f3e098c3d848a983de1b3c36348a782fa14fc0f246cf8e3e1b3a452c28d04aa0782451c6630fb122863c487ff0a7a200a44fc2630be91aa636e871d0d512276162864e913701b41b5869f0e3e1bb244cc0df053d225e29984fa912b046c05580c8912711b43254891835a13fa447c19509dd22362b286369117053404048898a2e2002443c61b04ed1a9e374869180da1a44353488580a602a2441c1650379220612e82fe90ff09643d1487d827a0544040487b82d209aa42ac61b10a921e6132804103d121de0b8826a90eb081c102816303f121ce1ec84be90e3014c103486f800201b4341871f0d3d21b600086878d0e1a12435c40d10d302bc13a486780020dac342871b0ddd2196146830290c71894153863690c301b4123885f8d3a1c7436a485d82920bfa42dc5bb0cb121662848523100206b43c448578a6e06b40f4437b86f6005242ac19504e5066e0cd85a509dd214e05882b904e9214620c8754909f213c41d850f1079213e28d85091085) (q (ReplayFast.packedGroup 6 0x19943e946ff87721154252445b8d161bfc22d4ad18d061b1a567c6710cde20d2566c2b305d52b2e11b82b105d12b2656487e30cc21f7a564c6650cde212a563c6070fb52b16303884095870f8c227847108852a96315810f15492b0608381090c9d2afe1d483a70c952af6315847915492aee0b684c913861812544c5dd0bb20ee45444ab98c560b1c2d3864c956f2a9c270830f0dbd2ac63c68ab0956b15bc3774ab3856a193a558c009002600443864aaf856a2a52556c2ad05f12aae0fe80fe9553168c309864a8ba712ac2e98650954f159c26384dc954b0b2432740f781de03da551c30305fa0b444b34aa1815e0a1253dc7d514f529960048a64953f0c842ce84f8953b131428684dc953715bc2ee4a998c560ad447447878f7e004c00480110f0d2a5e31588e8952b18ac5284225844a1712549c30d09bd2a463478a8f889e11544be4a8d856a0ba2545c16b10dd0ed61df83b515012a262d086de950f0c8419c48e98c2a23a2528c61314a12a1634686e3064d2a0e2c78642950311c423c889a94ff1e9c3d8858d14d700245354a7d80221c6a53dc013002200243b54a798c2e06441394a7780da1c5c2d64a75815e23fa539c3b9113529c62368321080929be2ac8a6d80021b4c0f74a6b8022004c38348ad81c622b405a4a69847e0bb2533c0110e99299600980110e39292e236865a93ef110434349bf874a1a9c19449578c2e09ca486c5bd09f123d641885230f211c2611d8569113507560c58277015e03540ea80d688ff187c4c882eb05d218e4084843708fe023c3488708910716f42b147f58db621ba3f9c255051a0be23f8c80f0832202a3f7c04307ae02a23f6c03701511fae26386048fd3132430247e78f2615b43cb47e58ec605c43bb47cf8846255a00ac73d00291ee639b87ce8f431cfc3dc474d8e421d323c3c7290f411dae39587868e471cd43b5471f8e761c7a38ec7230e391c6e39c871a8e2b1d0438a470d8e4a1c32383c7270e0d1bce39786f28e670eb4486437f8e660dfa36dc7310db50c1e01583068e5b00a44414331875a0cc2196c3ad06590cbe1d6832e86530e941944327874a0c9a192c3a506490dfe396837e8027004c1bf400980120dfa008c01106fd00563f880148f9f1fac00a47b98fe600523a6c74d00291e863dc80148f0f1f3c00a476b8fd2005238fc7ef00291c763b580148e371fb400a47158fea0052386c78700291c1e3d080148de71f9400a46db8fce00521bcc37900290c1e183801486df0dbc00a4305860a0052347c6db0d1d1b6636d86d88d9b1b6c36646c38db61b0a35cc6db0d711ac636d86b08d371b6c34d46998db61a621b5c70706d501b6383806c80031c1c00046e78e0e1b9a344c7150d111b2638d86c88d5b1c6c35646e38e361b8a36fc71f11e91a0e38f86828d4b1c7c38646a18e3e1b7a34ec71d0d390dae379836a80db1a94036469d8d3a01b2346c6a100d9000634680008d131a24000468f8d1e000246fc41713ed22ce01388b291770a2c46f48538c3a214a376c3a90dd922c645d88b0873f11a41cf419b8c36066a4cbc541132d250629989be925b053c4a049298cc224a2488c50912212436183890c91b314f446c48598a4221622d7c3a90b5d0f1e1d183c68b5b0ea42d645b1875216c2241c3a7090511fe1d3847e89030e9c24043c587460f121e4c3a307911bae1d886ea81470ebc051431d860a0c72025c02500950126012804887bb0eac1ee43db87560f6a1efc3ab07bd032601380c89107089c44141bb805206ea0dbc029036d17161d885c4836b00a40da41bd805206f224cc3af09310c6e182831a8b870ec42e145c78762171a2e4c3b10b91126e1d7849a892f0ebc24b4331860e0cc2196c3070659172e1d885ca837300a40dc432f860e0cba483c3af120d225601388948deb1bd44968a4a94c70b4c334830094c3168c52fc4c509dd2976169866b0601293e33584890979292e3b789750ab628c422b87670efe1dd4169866b06020a243a14973865625ca351c6a300d9288605a890f8002243c35549418ce6239a496ca4f0ea6288437a89c1149e297417c828714960bfc33587610c3e0aa431b826b0aca05a450480ff01f21d344a0820100a601644964a5d936a296e02980fe9497293c4ba84570ead28de04885da9443293c3a48a3714421bd417f866b14951a0e341800094b305a452bc2a904d528861568a2094ab00dc0f04a538aca0802527c6f5149e0e8452987bf05120be41698a311045294e1d0855a94a3168c3264a4f8dea293c14482f9136a27044c74a4f8dea28d417f8a370cd6292c3de8a310f99292e5258a45858a2882496c92d148a0202526c2a91215292e410855a9493148c294883c925b039c072837f002a24b4523c1f5040129160f981f106fe03a400a4a4388da197a520c4570c6928d64e08a349133226407c4a3f861a0ce251ec62514770aa431b4a39861a138251bca1f101a156c3e14a35855a03e406f862505520a7a519c625145b115c31c46f58dea287c3ec8a2d0e9528c6154860b143a2672517c0c504fd19fe00081730cfe1c743624a2d945a25d43e98a1d88b2114c1f48a1c945b182c30787e30fae28ae0608a29884e289e2448406943b0aa431286050c6e09ac0ac854f10cd1bd63db87d30ab71894308897507d2156c302468584be) (ReplayFast.packedGroup 6 0x307e0bd81ea807f00fc18b835a983b0aa43d942bd8c260af42d5864c8d530fbc59c83110d5202ca60dc03f183305fc0f54c178c3e294237bc6f7078d30561628a9498270b5442d4aef8c2e2bbc34f84790c9d29863098a6098230ec41d78656981f131428384ee981b011c0f54c0b825a0b9c14e8157041621ba604c4fb069a140a603c4870cb530162d98502980706c4140401b80360c7a600c005001e06125ffc17f02ee0c1c27f4a658ee229925fec2ab17f708fc174489f8cde227a280c539065614025fcc229045a059a5fbc57f148d2fd6310856b0c6d2fce0d6828097e302e41404bef877a1292597c4c7165d2fb62d184ee97d70a34130824f136a0204141c0bd0505231e1468255118d2fa62b28be7889a190a48bc5b51181233e5df88cf04a60b5448b4be58b820b5432c48d1851623425a7c32b169d2f8e14580bd01b52f86145885697bf037408a80d897bb084410684ee97b706b45ecc28b126d0cf61a1833d08360ca25ebc661119d2f560b7886c97a705c41234bcb828a2f2a5e8c5b312dd2f3e2d984fa979b02dc0694bcb826a02025e4c0f901ea0e7402f49cf926a2d0c4b74399803e0e6418e4917939e2efc48b4bc7811602342ee4bc5828221925cdc2d305fa0bec5cd86ea978714bc4c14b9d973a18da5e0c4890cce195a5dfc5b70cae049432c4bbd811a02242554b35966a0fda5ddc19509e5234e05e88d297730c8c1fb463b87de180431d4bb784b217ba5dac16f04d51c2612185710e112ece3808480976306440c6886e975f09dc27880af064210225d6c56b02da219a5d5c2bb12ad2e9e5d382e8975318e431b838b08a21bba5d3c273038209aa5d2c2ad02520be25d1c23d025a0bba5d0c12901a52e7e23b846f11352d1e2368b46973b17fc26d4b9b822a09fa5c0c145026a26d45c04b9982e213825cbc51f02e207125cac51317112e4e11d87091136188431b4b918b4e168444d4b8f82f60164103855f83fe157c0fc4b8d84620b7a5c5c18b09e52e262d285da970f14441918340970b141c30985a312c929862838a60970706c41424b8192ce0bea5bfc3bd09552df652885ff09d92dee19184f296ef189c5bb4b7987c20fda55ac56715692dde314889a96eb02bc2024b738c0613b25b8c6290c9529ce1e18a72953b05c454e4b6f864613b2295c3bd0a56176a5b6c14516d709841814b69846217125a3cb470cad2d9e0bc818106f52d9631287ca96c70ae45b0c12b05d52d7e13b82730d1204345aec6af01692d6e09480dc96b31b841924b578c2e2d5a128c26504a12d5e15d827496ab173c19c4b53864a2d4637186ee8d4f13bc27681930d4e0c92490c289136a09f413f81b312412d3e2448402969b16fc32c4b4b832a07225a4c2bb0c2e193a5a3c59d09d92d1630a84750c952a7e30a83f7153e192a5a1c22f03692d0626d860307dd1ae614e829f0aa6038c35c897c967f114c31c4b3d8aaa181259dc2c5152d2c8e162885494630b0c160868c943b182c307894912a61d044118807105e0f4c2128935065606c427c835f12460d5c2d9801b060a0c4c0084873901a226a438c25b10e1156e5918a670c4a1c843a88753055209ac4ba863702d6115c2298459143a21b43ab8a310ab6183c30686ef0ec21d243aa875b0ad221cc3ae4b39820a043c25341038566040c17546cf8d9e1c442d6410382060a7a59bc4c709b52cd630184f0966716d432b4b3186721fda597c6ef099221b2439c5b710e52cb612e86f49657115c4ce4b29846e0af41744b27836213ea592c21d11352c8e5338751164625d422b8757146219ac3b04b238ea218943a582a7122625d431b816b08ae0e2c229868f0eae28c44be87610ad2199c3ae4b218c4a15a431b4b1f82d61a0a58ec2c50c991c3e16282a28aeb15d41b5870e96370f8c1f74b1982b2181258bc5a10c992c5622c85710c692c4e1d183a709492c46086810b05452c3e1d183a90bad2ba62648ae8961b204444d4a6794ce1d12585c2ad05d52c263038792960f167c2764a6794ce1d7a439c48910e626a432e4b0580b2008a581c1cb02aa0722580c1a103912bfe1618274956f2a9c55b856f0dbd2bf638885b095f70b4c13e4ae18b3a158a555c81f0026002400887a094cf2b8457d8aab0c8618ac30585650ea61d4430387591412137427087471386131c187830d0b32161436e8435002600245334afb8a462bce303875895571d84303875902e2190c3a9872112261d1c3a5874301fe2aac5794a7d8b0e29f253fca7f0b27163c2cc8af68b0f161c2c98af79036004c0048011002929f641e88130b1a004c0048a7c95b32bdc2c78ad895f3183c4824af78f62161c3d64af5846a0bfa579c05311c60bfa578c2ad0cb12bbe16682cb0d3d2ba60b684dc95c32ba4570874b0ce21d5c305866f0eba14a455e8ab90c561d443a180f901be2b0c303875914122aec553868310da1a7c37782410ade2a22576c60714112bae1e185da9513177454483c30d3d2ba6570862b056a1d0c07c80df054a0a7a573c2b515cb08fc571c2a505d12b863a887610cca198c330874b0eae1d74534c23f14d20a944898acb05de2b7e0b58683025a1a7a534c2b3025629a256ec44f094d2b6e33286711071228e45187e295b3165441e46dd92fa1a0434786dd15af1fa41884ad587460e9c2554ad39042))) (q (ReplayFast.packedGroup 6 0x1aa6154892e89af32144114075875e0ec415682c5190e208a00bc0170f7e184457187d5103e0dd41bb83ab075e0db403a8823058a18ac435864f101611d44078c8914c901d657187d5190a207a025c14f05f9005e1368ae30faa207c0df837506ee0eac1d7836d190a208c305862b0ea60a245328c890282203c5b78abd002e202c2f485290c162d142d085a308ea0e841f086ff15b61814059804b0d622a3a025c60b08ea2b6c1f089c7174a237c11a8c590d52135c0e54017875a0dd403e8075075e30b40608c9901de034c21480f5002e012a652c6071025328e144814105f132661d683af141d2b8e2f4823f15c62a361568a8d18cb0ebc1d8865e951b0ad4411455b837e156a51dcc5b0ddd206e264815e8cf305940da43fd815e0ff22f4cc99103e17a433c83b1075628ec40d85ed0ce61f542f88667104608d41538a8c8cf319e43d347f1875a0ebc3f84679903617a451d83ab076217c42f68c99103e097433c8ca318c91fc620784030fe1319612e87d5046a3192651c3af0762325264dc44d01f132662f48a3b10360eac1d885f10bda19bc33088230faa08d41528a8c992717fc2774919832607222f4c5e91232207c64c83ab14760ec440d866d0be608d46498c9b1045327e233864299370dd41bb83ab075e0db415a82ed025212fc2338a64993317a448c881b103e327c4078c9310460e8455e8913054a0ad431582e918160baa637c0330d2e1a325b7cc9b0ea524662f4881b1232329464c82ab1946208c637838b089a206c1d0837506ee0eac1d7836d08a629943a981430976109c4058b6f0dde15d45dacbb510d932962f48977101d32663058c990cce208a5b7c5050a9e15342b588130a7614bc3fc8b6f102d328e51d881b07560ebc1d886670be61974639c23518e532760968690991f0c344d24c65854e0ba2138c19504e130460bd8c648bd31f5451d881b07560ec42f48c9d101d17a62f487d51822206a1f9c3f309e121ae1d683af10d530463df8c8f104619a46084c8f875a0ebc16288ff152e323a2f4c7d50ea628ec40d83ab076217a464ec673193917a651d881b07560ec464e880f051217a4334866f1046207c650880b0c3e23a41568c8d05f132861d683af018210325d2c47511d22e942534c9b875a0ebc2078c9a993b32742f94c998c16326264fc60b1926208a647c0af191d327612e87a69937283c3f84c9782e2071a51dc81b0f4e0dd42c385910aca325c51d861f193330444114c978aca206c1ba87a70b0e164464b8a4d1045325e33488630fa93256156865e992719846084c91829212fa647c40d101532361ba837706da05045324c8b88d211840094c898ce2052423384be990f199432e4c858cca3042641c2310b913206524879698ff05c441d4c7d846a0ba263dc2ab165531e6553897c98ef17ec139499b9336193a487c90f016531d615587b698e70ab41744c71840a07fc2b2816909b92816502879698df0aac4854c6d8b06165c009451f8a1a147c4214c6b8bf218da4bcc02f12f131a628c81950646187420d885509e213cc301864907ed255e162895698c703ec02989c898bf1b1c0d04a5398c6294a1c8c5f5072217ba529cc5f01f2037c3ce8c490f960aa45b2825d054209ac31b81ed02d2294a633c57d0c85319602c82068e2f193c10e864a80db01b438b4c5f9382317c631c1410e91317e3e5866f08ce11a462f84610f0e181c3e28c6302d205c43c1879d04c6080443885610be617bc2a083da98c71f2c33784670f86107c30387c508c211a43c3854b089a1ca43df87bd0e921e7412e8881178a0ab43c1852313860fbc187830d0f76221447187cd12a618ac32784710db93186131830298bf0e6c62f41db83b617ba62fc461136f15f43c3409f804a0c0c17e8223013e26da62ec2ab04d5316e0b5886c98b311d41fb8bbd064e00cc62bc6990dd13156144827e98a7122421384bc93df27bc0984c518c36065413b4c4f8b7617ba48dc18b123516462c8857f1555313628d85da9897163c3da4c29851a01040694b9384862e4a1dac3a70769185630a8c2897230ea45c84a73874629ca5cfc3a7173d30be20e86fe93fb0e9c4fe4c1b8c2a192a540c3a71501087e179821e96e718645b94b53874e2d4a609c287185d2e3e0038b8e919f19844674bff8ede226a45bcc25116d24562148914972b14cc5ff4b3f84722e524e7c531139d29563118b3e948f160c523494f84ae2952285c50b129d00fe29f803e97a314fc60d4af98cd2304a561c62915852b6e20a8af88b2714d45e845878b0a164a2c0c5810b0d228e56d88a2989319bc5414a6b8f4e29aa399c02b0e650cc60158330865f00ac1974a4782f2291a623c0df01e20a8c0f68204988b0ba417782b1188704b43464c3d9046002461e4b0787c61a3c583421f85ee087c13d8c4182ca06da583c6e912fa0c945834c3f898a142c5494511877a144419c4c3d9046004c0088714987716143214c398a220c8c5b9cb7307f530de0d68c3294ab05ec52a434d881a0d342034c35835a22be29c88ae96a711d42388b52985f30bc5b689b4986714cc27f432d80560cb2618c4690c8530be17d82fd049e2f2a616c0c5081930ae1df812d095925a628584c512d130a623a88e90c020fda613c281024209f2612c02700520a02611c1a905b209f2610c257006e) (q (ReplayFast.packedGroup 6 0x22d250ec60b0ec20ebc50e81430efd287650e860b198a20e21d7c60b0ec2183c417895301820ebc1448cf517e61e6a67ac60b0ec2183c4178cf50852201c67e860b0ec2183c4178cf5084e33ea67fc5f9055228b267dc60b19ef20e43038a1f109933d64a9860b0ec2183c41783af01820a2406b43af8c16183c417876112a62f6c3cd8cff075e287630587610c1e20bc4a980c11a06182c3f1860b0cf7258c42043af8c1619ec42587610c1e20bc4a980c10a5e330c3cd8cc510722874296860709ae213430587610c1e20bc4a980c10bf2108406a8639127600b41f683ae998b181c67d467b8c16183c41787610bf6173467a8429084e201c33d88390a4e33ec3038841061a33145f484da99eb182c3f187610c1e20bc4a980c119ea340c3058841047e33da67accf5055a182c3b0860f105e254c0608d011a07330c3cd4d018c161f8c30384d717f533d630587610c1e20bc4a980c119f21e6c67a8cff8852109c403883919f6181c67ecce7108133ee30584d719ae213267cc28b035a09ea67ac60b0fc608fc67a884119ef182c3b0860f105e254c06080d5005a25ea67ac60b0fc620842fc860709ae213462e8c5b19c522de0d688b699e7014c2f44cf198b60c2c3774cef892a0202676c2670bed33ae0d688b703d133a60a581390101339e0b88cbe976f14dc5db4ce5891e195a671c63908a63332670c0110e99337e15b823b05d1337609f808099b717ec13484de99b3002400880130e3526d63b189b50f01335e2fc8a2c984b0a2c6124cd58bf22b2c081869f19a708f4622488584be04fc4424cd18bda333e05385ee999b17e45908b150ddd3096612880f0fa9235e0d288d6963f2c7c1354c0b8256302a665c0430101332611f852a998f1f1435987cb12fe1f22662c5fd061a10741f74cc385162fca660c03b01b132fe2fd8cbe93bb062c19089dc997f0c3429284de997b23743a54cbb891e196a65cc2d30cb532de33186568e67140c39984fa996b24bc41585370b6e13f2659c2a50ed132c615287e2995f0aa44224cad8cca2a8a655c2a9105932a615287dc994f0a9415487e0994b118423487869943183c64cc2a50fad29c60578a70992b183430788288f4f0b4c3d34c918352020202ac05501fd323649a83d503660202645c0090022004c3914c898c0e2132643c0110012004c3dc4c858c0e211263ac52d0a461ffa529ca530f9131b62de850298d719a42db88c098cb004400980090e3d318e2de88c098b321dc4134bc18b6e2f02609c32d10522f0c4154c0f855a2b925f5c425169d2f2e29a8982974b004c3794b9b8a5a14a44014b818b1a0f342f64b6f901e196c32c84950b760202551cb9b11812a36013802904f5272641c84670efd26d62308585156126b60c589a9855a09ea4bfc5f9125d259e4eb8780924312b421b848291cb08fc17748e38aca31aa00bc0171915027e00b809e91bf005c4d648cf802e31b245dc01718c522de00b8bea9167005c609488b802e2e0243ec0171795217e00b88ce9047005c4904251802e094240fc0171545002600b80088023005c0084817802e259a009c0170025204e00b89b4901f005c4d4480b802e27223fcc01711c51fc600b88b28fab005c45d4685802e1a123dfc017116d094e00b82528f1b005c4454771802e21f23a9c01711c9020600b80808e13211415587dc8d6731d43e545e981ea03fc22380ee8a23241c20343198b2e060418c84e489af25fc42643b18142029c0f443af86420cfa1d6cad90f66162c4244383894e0e0c25543ab856a0e8200bc0170f1a1d4a1d0c2a505d50dde15782e883bb0c8c288407f811a176a03ac12d04860bba00bc0170faa0a944898a8d0ee20ddc40f83ab075e0ba4175812900ea203c23384bf01f2198c06f882300fb18ac14f40758bd208ec12183a102561a7c60586b30d0618bc07181570535005e1bb881f09ae01d415680170bd20eb403f807d076219141708a95102e06b428140d18d1e1ba203ac75306ee207c38487bf00ea204c13a80af002e0a341bb881f00ea17a41d683b111be034417e82f90cca077441184fd152a205a068c5e9002e011c3fc8527005a02bc1d683af0252053c068880f0fe210141de8b7f10be202a571c1410fe5237e00b828d191a034a409c7090f7e062c1bb881f00ea09ca384c5e906ee207c6328823002e0a1c38488170b46204c0c58c0f1949204e00b87a7850e09f2384c95b002d0dde3b889750e12208c1bb87d507560ebc2268457101e19ac648478d8c1e18444058ca10f7d1c262f483770faa18c42e68017075a0eac1d783b10c8a1e9c33a88130ea6053c4e084bb084e10ac40587f90f1a1c2440b48138bd2237c4094a4d84aa1bd23d3c7710ea60ddc3ea80170f4e09545e248df8ada29323c6c5e90b46143c305861f06ee1f5400b841b064630e42798a51015e062c13782ad0f7e0a1c13d4377854e0dda00bc0170f1921ae31b8571053e0ba40818639087a2e4a1bbc5e90c4a0ddc497881286ef0ddc40b80170f1a0eb41d887098a6613e21bbc3770c4a0ebc1d886370c72325431285e902060e8414f82e9087a1c221bbc5e9155e208a1bac15510dd0db62b8863c802f005c57187d4802f21ac00b837506ee0db44ba844d14ca03e4646875290d7037c00b86250bd20aa4150829f164209ac0ab821514d9) (ReplayFast.packedGroup 6 0x6c40d6804b00aa0ebc457874f0bfa17e433188ef055a108418682a5053e0bac1f7874301be04a464d40c7836206b402a88af0e9e149c3a880390bf2031c61983210c0e1d7c210863907da114c19f8653199a1a5c01840558362012c1d7860f0eaa1754415805505a619ac44cc931184917560d685b70e65015630787d7054a1d540d881ad14220cb4619882700aa25fc41640558c1e1f5c3aa8055055a012c15285f90ee6050c23388988363012c01c83af0c1e1d14515878e809718440d8804b0ba91e9e01680d283630ebc50e81ad0f4e28740d688eb17b2012c65e804b03621d7a50ec8eb009600e41d787450f321e440608a1d0f0a2a8e1698c54944f0cfc3298030943b0aac66b48eb80720ebc30787550f1e0a2c0d68afb0c1e00e43c781ad009620b43aa83af0bf21f5c1558a11065a30cc65a882680ab183c47587548097184402a83af13a61d2401c87830e52012c3db866517ca0a346748a1d05ae237c1814a1d92620e46677865a8097015430883af13a600e43c183910f921d2448687bb0f86012c4dbc6070f890e4639485b70a6e19845df8251072233944db85ee80971484211860f0c1a0ef41868cdb00ea012a486c4290656011c29c8973121a0d7c1c68787091e100a02ac3af00aa0f2402a8a1d0182330c51382ad00721e143c586f90f21289e02a8a1d018200e41d7860f0c1a33e45eb87850f2e1e4430387930a3624543c48423077a0a9403a830d0095287602a860f0bf21f5c404882511d60ab415284949423011c29c88d113c705a448948eb8c1e00e43c781ad05160ebc67c86f101721c8c612894f0f5101561d780390e8a01543a588838cca0b4c14389810e8d01563ab875100aa0ab437cc2a50bf2125617482eb067b302c135405580721d143ab860f0eaa0ebc3068bd70eba0a9430387590a3601d4135816f0d1e26343748693006230d43a7830d077a0cf2025c33906860ca462b80308073012c02a8039075e125430889d30e921f2c213814f1382293a025c039075e0b4c30784950cd61be4144804a8df319ac16988ef0ea9125602a8611092a17563e18cff0f95125624a8039075e0b4c2ea860f00aa20b44128cd7075e00e4169849500aa183c65585d58182315224ac0550ebe0aa40d8ccd70ead01560d883af007219945f281bf0c2217ec02a83c90c0e1f1429181710ece32fc26e87bb0aca0cac3218ca5110619e463643c985a60a245468cac80ab06c41d780390cca2f94308874905a6318c32d8cbb092a0d1450880810e8621f42348054868b00240098ce083630ebc01c86650c1e274c3aa82d305122a345514039875e183c30685f90072103c0d88345093a109c21287510e961d3c29685d5197a0f243af45d58cc62f044778c0f0eb90d161a287d90baa33fc3f045d5868a06c401c874b08521f443038ce70fb50d161a282a5036200e4207860f0c1a17e42ea842911d6203441b87fd0a5a0f261358b1f0c6e18e462d86e10df20e2c22983ed199a0ca419c8653079123ae152834519f5238e4728bfb00ea3324590812b164917560d88039075e1d5c2198a1d06562f2c3ae43458c0e317a0d8c039081e0ebc307860d0fae1d540d8849d08561fec29682a519ce209c6468c128363183c3eb81b1105a0aac64c8c588363183c6508cc480730ebc308860f007217540d887d713c61eda0d8c611075e00e451385d50362329c0df860f0c1a17e41a2828f0f9609ac0b58b4f0f7614b42108767028603743478639005a1ba41f68329067d0d161d789e30363183c41682ab18b2183c2fc8773055620241d7860d18ba05a40b587a90362304c4368ce28363274c30788eb0362117c2328c8a8363274c47585310286183c47184e506260c5c645848709760d1427f81b1089603a439148eb8a6216f44868583164e139418b8347060e02e44754a278baa00e41d786110cc6335424486570b7a1704513802701821e34629845d08c61e1a66ac2a50c1e33163038c5893c712244de49af994e09aa2eac9af198a1f6c0b8826b135e33143ed81710baa32fc3e845d5998a1f6420f89af0fb605c429180390c1e1f5c30887b701820ebc2fd832b081611b45e587df19b613741f684a7094a04a42ea89e2998b26bc62fc2a518be09ac0b8816b1022335262fc877106126be2fc89af0fb233d43038a2d0fc126be30889af0f860a943038cd70f95261e2268986935f326401c83af0bf2030467a8607122a33f44fa87fd106e317c29688350b6e14bc5e189af064218e431b84070f560fb42b284950d0a331267ec60719f709ac66b816b103a3356436868319a9317e308860d047e14a4472812901aa00b45fd8b1f1606072410c8c5e99eb181c6534c998c1e209464c860719ae20b2662c5f117e70ecc19c4039837e00e450489130e9500e630787550e960ebc5f980c700722f043ae403997e6127430887490c1e1d543068529198a00e43a78421191b23945fd8b1f020e1b8435e8329026202440178340818f181c65e4039818e0314013832b0a6224d464681b303620d7c04080390e9933163078755075e289c5f9c60f0eaa1d441d7875713b628743ae85b70a5e2f0c4b783210e9e14b44bc85f9054a040c4a9cacb12a528763a885f9054a040c565807512a72c7c34f43af92a6182c3b087410c1e20bc06083af143a22d61448ce90366)))) (q (q (ReplayFast.packedGroup 6 0x2e0c3b580590a2203f21d5c78b075d015602a83a1892a1f6204ec0c101b2035c04e87be869f024c255405580aa0d3c05780c114561f5a1a7c0550c562d3c20f878509ce031459387d7133218c420f87d31552192c50885a908aa113c340870b0aee2a7456340559532139c02a8adf0f1d0d1e2388adc80ab03141d58c53018a0e8462f89e30182317427380c118f601ec0628055050a062c0db893b068e31b41a78913115e131428484f0915f2044457434f89ca233c248834e98db1ecc30389671225317e06284e700aa0e8401e89e3018e03042048aa3060e06bc5fc828498bb04942034c53864224ea1d5c0c509ce01541d0835112750e8606280c11886035215fc7110b5d0ace0aa84f0818b0eac3f182bf0566031421683a10efd2a360ba81e10492095c04043a18fc6011c1d080bd01720a2c54687150de21ed40d2828b02ea078412482de951b02f4023874105162a343da8c2102f602040d481e6951b0d4c3da817b16090e861458bdb01a604a40998a8d055a0e82062c429065e1dfc14580c111861d040628bdb0e2a0a9401d8c0f01a601ec0948b0b1519304e001803b181e09240bd8953835207821d5cc130fb20afc41982b318a602bc060882515b611f43ec880d0c560ad415283ab057a254a62bc9e303c1314e62b828b085a011c6294c0b97b6302a62cc2ad0c922e2c13d419d8d061b1c0ce4c5788520cbc14588c3018a1ee401d8c5381a6310e09483aa98270afc5f98c1308da11d43eb80c108523106197840c98272fcc60980af01822b6c3eb49ad87ee1804301864f135a13c2609c2b3051625645fd4c0f80762f6c0698c0b826602025fdc62b0c9d2fce55983a7075f0a941d748af854a0ad431588af07552f6e020813f01a52f660998cdc951b2a34648827a96c32e841754ab38c562aca549c4c515252d462c58685040d135e1138c4085670acc26b87e30fb22d3e3f08ca71655284638b84a7094a2b044bfc09113e1135e15984d7106e0aac4bf48eb85d20bac11e89ee89af0acc26b879b11c723bc595879889af0acc50888eb1042135c426882f145a115c3108623138e238c31e48eb98f623aa508c4290566103c508882109ae21344038a2d08ae188431189a519e209aa508c2b318f6207465383ae85670acc3c2840f057e1f7428b8a110fae2c9e3ec87e30fba0f84498862b168a13a43024a118fb21e143e9840f085228443e849fb94561ea2159c2b313f512563c8880d09292c7e04489ee892b18ac15283ab1596040c4f782b5011e0ba2159c49510421e6c58f82a512260acc1588c5b19a61a32592c46918792c7e41082a512262b2c1758c5b0256310a57dc3230ed92b7e40488290c56244c55e83ab057a2b7a551c02519952a46303833c950b17a408e80f4949f08c43994a2b88ea2b6a4a5c0af15b50afe15f828b12961f8c3ec8bdb120f1f5c315890692970afc15288cd17b610b2483c1ad129623a2466c28b035a011c29c81e9046a252c17442bf857e1f643f1840f0fa6139c13688cd0fa210a43eb847512622b6c19386e10dd21ac40598105021a241c4a448cd857e1f6446687e30f0a2cac3f0840f0fa628762968a118df22b1a466c2bf0fb21f8c3c2840f0fa6139c13688cd14220ccc21487d708ea24c456d83270dc21ba44a486b10c4e23a408680b294230afc20787d914221e12466c7d90fc6103c273826d143a0ccc21487d708ea24c456d8327020a233250ec40f0fb228463e8852d0fa61be467a87da857f0afc4fdc2a512fd267e62d826a92ff20e43c88b29101a18ac15a83ab0206254e174808f13dd1b9e37386ca9293129c1c1844f0dbd238e1c48a3b04d50afe47182a5057e20843cd894905de0bac11e823712260acc5454949904204ac0968952857f103c15f84290666139c13689490f1e11d44988adb064e233646680b2857f0afc5b04949881e10a419984e716520eac095812d121a24c4404868d18b6244a498c47516f124361d28a84920f189c474461588ea23a430a89c7094a189c314832707022d42475ca991059238e20788eb10421e6c403852d0df2210430384d7109a28b422b89a50c7a1884311830b11c615d2475c495194e2cac3cc881d16520eac4898abd15bd0cf615288eb05d20bac3c5862b0679125630382a511d61252477c2ab0f3123ae13581710c560ad41d58811115f302c17446f982e217e618684df0baa131c2648a908bab0c344fd44958f160ebe31582b5092906c638b86ed0c95031606280ad120e30b2063c0c50a2202b2025c01900420d6a01cc0390c1a012c41989490eb632543088a2b0f8d012e01c8c950c1a18443e3875b01822524551860d007232543ad86110f8e012c3ee80c1051620544ac86f880ab0cbc49d404b8c1a00e43ee8795009631fc489404b807218342fc8607108a1c2451640398c220ebc01c804b00aa274c3a487830912109c4868bc10f92031c146866b029e293c260838f16d60f72063c61100aa0ebc4e987490096122439485cd018e331c3318cb70b821e343b3846718a5031e30880550f6e0ebc4e9874900721e0c48687bb0a4e012c21384890e5217e429982a5133e1e3430387cb084218e4201844d07da0c845f984ba80ab06c40d6805517b20ebc0258055091217545e080c70eb917563358cb8818f1d2c06387590baa1d7c65e897e8bab) (q (ReplayFast.packedGroup 6 0x30c07280ac9693010406e4b458c3e193259ac30f07dd2c9e1978a0f0ff52bbe0db827a9523109c5074a4f87c2104e2098bb89427023c10888609237255c48d864c940f191417185d2936706045a849998b1617da4bfc5730c692596509839d140e08ac43a433b86760d0c28a8328926326cc1f746fd8b1a190a376c21909dd1b662cc8a7a8d931a6437e45d38ba601543a5461588aa0ee425645f988d211841a245d380aa1d5c02a83af8ea20eba2d4c62908e2193a138c3871331015613887e3107201543e6882119622d8c13582af06eb0ba41758273011e08341ba451985d6023c1088ac113dd0ff62d18b7c874305d40d381e484e3015413887c30fb20aec406827517560a9417482eb041a023c08289ee84e309c4176cb4f18f620741d7427185da0e8452782c504e10eee28489648757107c29085d484e3107c3e98271037e09cc13a83bb08ea24c447480b10ca214641d584eb0c4e086c3e885050fba25fc2998a8f0fb61b343648155033d0eee13a80af04e61f5c1dd841f0fa62bba1dfc62b0c090eee20f8155033217e43ee88cb0fa10bb61d08bab05da0ff415d841f11e611d41dd83bf10a624c4328812d0646086c54885a885db0e8420f8b57015e2eac15d8a4f04e206fc1f888e3080e189c314846d0ca2086c30a865111e62a3c2e986d90dfe168c176834f048d174e22a865111e62a3c37686ff0ba5185615d841f11e62eac5ab8b39016a2bbc35781970d4604b4176809309590efe15d8475077e1852527c40f074209c45278b27085a1f5c49882c50a312c9e20787d307e210a43e885f90c0e1f6c0b788ff15df1a3c34486830d5e02d4033806116722bbc3138a8e8bf31f4c30387db0a4217e2527c3a105760ebc479c3a9074e194228cc47504e619441d584eb11e50eae23a82730ca20eac27587dc8743015452787b684e309c41d04417882e14641918b34960b181c3d643bb883211d415d8b490c02189c314827310a60fdc32884ab043613ac53985ad0dda1c641dd869095bf05c44d74acd862e139206cc5a301b10eae20883aa95332e445bb864c9523194432785a7185e2dda2e9c5d305d9277605f84048df3107437c43ab84e624c44ee8650867b065428b84f3110e0c845ba4271867a01543c287b707560b141384a77832a297a50ec3ed10d32cbc26f427180aa107c3db8a1d0fb6148c5fd846d08ea1f5c13887dd10d22a643e84a1d94ee2d3c02a87b708ea1f5c236841f10aa1f744348a1c94ef264430387e084e31314286819504e202bc202832109e1266e31588e3933623fa434c86908150cf619e88e3067a2a4415d8a76867b2a4430382bb06790af601e82bc9523015452746ff825632721d5c3a10dfe0eac3c246ff80aa2a443db82c50dfd25fe253897f09492a4615a86ff881e015454887d30f6e2154566833308521f5c49883270dc21b8c38986fe959b103c1398191031621543ee82750fa61f442968a1d0fc2187c22b8a411322193459c854d0b3a0ed428184ad064225e44f84a1d8fa628743e840d181a20c9a548c055149e2a4453b4a9982e20c342ea84df08aa113c2ff8abf165d2a2e30f8b15172129de6538ba6949f1ef41d74a11861e271c4ccc38b09c124ee27f84f902c22d0a483c09113dd0d3e047834e8dff11d447486510c4e18a413986df03221bfc2d648af876a0ce2364c30d09c2175426f838b089e17fc26384c918ee1bbc326821b0d92067a30ac93111d20e9419386270c52185437084550dbd16a65a486510c4e0ea453b45558c0a191c27743bf84e624c42758650818b30fc42040558b52031445780551072107c3bf85a905161d0441080c504da211c2aa882f07c2241c0168047100e145419183f713420d0423b80af077e02cc06b86af18160824351490780aa03142d487e30efe0a2c3a080dd17be04fc04087b50352241a497cacb151516a602a87e30f3633dc33d457782562b3215ec31703022c1206cc4ef0bfe2aa202ac055018a15dc06c85a9057a24ec3ec42bd835a1cdc145803b00820a0405c80bd0f72020452786f081b315dc02a80c5133220dc15e80d8923b24bc41a42bd8aaa275206cc61f10661f6415e82ab101a015414580c50aaa209406c891d14221ff248ec47d04da1454191891d134200b405780b30682316435782eb01221a8a48ec1b10646145448e80af16e619245ad82ea923b316448e80da93330154062855513aa031402a85550aee2094419899914231f64023893b851624ea4ccc0c500aa15dc1f087fd0a2a0c8c1fd80af133200b419f830d135b181c41840d9851606c448287fd015e011c06c493b98860372483c24918ad15de02a828b018a15dc49d85a9120d24ee02a80c50fba24ec3eb828b08ea10640d887d1008e252c4ccc28b01b124ee0628554919f06b42998b9511a122be14585a9035a1ccc6138b8d04f916a60d6828b018224ec4aa88c319820c1a2bbc055018a155454c83fc8aab0a2c04e4511902a0eba24ac02501b106c628a832303610ff640483ae83630ff44d640fd87ae0d7a02ac0550741031e08683f880ab2fcc3c280550ed2107c3cf8abd0c561f743e980c70fae11d41f083f7168a284438b86050642167422a844f0aaa140c27c81b11136062c2828241177a0722063c41f018a0304203846d018a031c060862b0fa62844327844d055a) (ReplayFast.packedGroup 6 0x205435c826a913b18ac44e45eb85fe21f42dd85ef0be6197423683b30bd627342554ceb889a15945054ce784aa1eba672c30305fa0b4446f4ce392261e54670c60718fd33763ee88150e760a94135877902d21ae43e3828b19ae2e3c12b8249101e020437880bd19b729dc38f4b8f8516233438f8b8f0076254a466c28b034a23346124cd7851602e45ed8c248d730a9401c82af16c60dd221ec625054e0abc14f81030c6e18e421e86b898ef040c1ba826a8abf205c04080530abe21c2367c18d0d9e07ba607c2c5053d2f0e31c838b007230e41f48c0e963f10a419845898af616240044a1b85d207140e5810704322c7a435c62510d526162ca87ae90df14d42d985ee882f14b430781950646105c2d784f308ee133463b821d10dd179605f80d48ad315a466687d88ad31f8456f87d3194e26bc0b586250bca18dc2b88569187117964e0874b093a24042f287dd0c4a00e43e9863917be239e1f486048bcb1e7c3ed87df0c4a1f4c2f28bc30fc6267422984590c6e15d41f4854f077d1796297872b11ce286c23686f50bca25bc4c287d70642335620a8c2899a7011c29c81e6887310e43024ccd8fc2329c51949238072100c491848f00a92b3629f8acc877f00e41df4ccb847209043514cc981761022437c97910dd240e13b8273021a02d2163c2c7120619342ac815714d9331e16382c512ae240c326815514dd077e0ef8356998b0aa43be4cc18316257a0c1c18302c21cca36cc6d90f3d32fe2d2819309e5266e162899a963b18ac58e4cbb8c4a181265cc56518211b662c286d895c3062c26b8ae109dd191e3238604974f2e9c3f14cb787ae17d21d7c3af0ead301e0838b1e977318dc31c838b177215d24cbc99716d32da46034bab8b3e2eaa65ac0050ff2013c5424997890e32da486c27d132e203a163c2c7053a085c32645d18ba206222cdc37106fa166a23dc0d108f6219a068c41507c203441fb43f987f20fdc058890c9333069454648618a7a266220ec521143a107224ac0270929082e312829d02060ba4105886099630b944f84cab8586043c4c840fd8a7603f22d7c60f06461454278406d875201b42d74ca582ee078a5e1cbc317820cb2650c1550cfd327643a80530101287622a844f1439094612882590016000c006870694ff161c53f857d0f6100de01b817b0045326e10682e899330ecc2eb49b7936e1f2a53ec081101e170432c45818b0229f42be883c992301141ad4c8d88da284a5efca550bfe1314265863917be18da63dc50f09dd31b63308a8298bf0abc3e142938526252c13f4c5d8ac208ac2e24c598646201262bc2af0f95314e3be8465106d310e1d38b78987329544334c2f9012226a5bcc3a516f22022614c60f16f10db622c836c98372afc30f881c8c6b0fb430284d30c692eb61e38b2f09be2eb426d48db91de236c29e858b02fa096410383991405303e2a786049817182c55f4b518c0e091a4f7c62b0c99262e47982e905d6023c5ab898b13dd2c6e3368b508a33136c1c583ee878f114c58d424796060f1c28c8247107a19b43bb846715061eb236ac26914711aee2b289c317ce0fba123c2b5078e2c0c24e8963054a0ba4175826b011e05bc4c686bb0daa04c4033824697f7146458183c70eba19b43a18b510e8d146630582b5078e12741718ca711e60ba431585190c992fce00580030e990f1e3058a06870712ac1c183c697bf11642ba46f787061bdc2554895912a112a5dcc54d1757132c276491b8c2e246a5d3c0390ba50f9621b83e507ed0086010830496a3163c64f46b987161ae238cc5150a121ffa366c089039516b64ab89030c9a086c2ac8b510b5a1b3438c4ba5905a03043af42118c160842581c60b16052d6e48385dc96af041413a4b518c562d444ab4b07821609d2581c2a5056a281c24e82e9047623cc5fd8a9985d60ba40478b0286eb09a41ba45fd87c217f219ec61b0679107620e85d49473148451c450d8c3614324b9c53912e517f62fe8b0691c723cc54c46f98072238a292c5250df1252656a8948882f186420b4b29850e33aa53cc2cb14f1241e1d1890681b3184c06c43fd8c260ff2573c619187126ce00189b294ef000c607450d8a1a29da546c00d151926d61cd89b492e710a44b94a4f807209da509c619149d25a630c896893b7052c6144991807209d233cc49d13b50eb626883ac8b23163c2c84227844e19e2475c5290e89233602081e088ff14a40e4447d8bb2176c1c283c48423084442488eb05c6329c15a881d08fa1f2c5ab82eb165209aa23ec81d056a11f4422875f140e127414582e905d62334121823b02522014210847f105a27bc0848105120911fe21380c101ad11f6503849d0b46194417482eb0212090c11d89ee84232b9c40c88eb037e0ad4153861f0c9a281c24e847d05d2084423f447d8c3e264432682e905d611f45094ae785560ad45734b15815e2682573c61f0c9a2d6c31b48eb91d61e64573884891d70ad458a88190f2e0aac30f8a07093a23aa58ac2b517fa1e2c155861f133a2c5422982e905d62b045c948eb91d6193a5c6c70b0af125fe22c897e92b303044ac4b838aca17b25bec01100122e925bac5990f0d2dce40483a9074e306a581c10913dd2c065818b0096b717441744b51853a2d3e0ad819e965304141ba48eb96520bac08488ea8187))) (q (q (ReplayFast.packedGroup 6 0x122444e8740856b0ad43948029004e0a042a2800d0006002c3b587290e420a2c39289630b7f181c39c45458a8a0ad439545458a8a157e0068bf28a8b1cfc0148729004e0a9c3128025001a000c00585450f72244c0b4855f0e4a0a2c0f08c7304f5157e0818731125d151639f82a70e520094398800d0006009c005871d0286087c069828b0e490b1e2448a90856b1ca401480270e420a2414041cb802607e205bc0b70aba19642c28583001e159451e81ca844b1894662863683970b5c16a873f0ee2205c181883f153a1d7c1468798816f02dc0e58659044a217453241cb80220dfc3fc82d701de054445d8a64816f2da448f400f856a003c41985c9001e20cc0e587dd056a19c4163875b0f5e231c3ca8643016e09aa288caad13210ad642287af058e003c419875b03961f740a788150e760ad2163ccaf058e003c419875b03961f740a780390e7619c428887950a8a130c25e8643076611b43038565016e20ec29185bf100224b41ea884309ba17742ff823505fe0ab43fc864f108d151600785c910650b1e3ad800f106610ac40082c70abe1e542a282a9108a16fc2e4c4670ef116fe15488450c86181c2b280b7147220ea2a2c2c7001e20cc0e585450fb9157e0e587dd001e20cc28885458ce232ba288c75b03961f74146800f1066053c6738302858f1ebc16388450eb6003c41981cb0fba231c3ca860710ee20ea163c75b001e20cc0e587dd029e205439d87af056b29343ca821f8c4a295c31b816b1785072e0e588450c4a0b8c3848039102a18dc31c826b07d22c645e141fb8c4a18dc135816f178507d650d82ee839706e4423800f1066198c3d781cb03ea16142cc899718c907d60dc8847001e20cc3318c9f0ef1072e00788330f5e2c6c3bc41bb849a313a0dcc2a501770ad43158039058e244a05bc98518fd01f616986650cb5003e03e844d001e25d442240ab8c56331a007c00f19dd012e14482f9046a205c05e80d312d609ea007c04b0f2a003c43b404b801e1d6c24e8039146621143bc87af0096337402a404b8f5e00e412a8ae3178a0ab4332884704d6006631582c6801f32bc03e8b8f19521d6c03e80390ef205042308c650f5e161400c82ad001e012c146825518220c0c38f8665108e18ac54b864f105211b42e980bb1881012e3bc807d083e1444421800f055a1614226854b0eb6050440a873b0f2a14a4025856303da02ac42386070ff20b5c0298871180217a2055c0390c562af455c864f054611c40718a730d6a1adc2568c5b0d46332c366404b8eb60504288873b190608c430382d70abe32d40c2400f8b0a1d6c0a085110e76003c0fa8563150a320c02987f8803301f43bc846118ca1ebc2c2875b19520504288873b15c600643e382890792207c6518817049602f42e4821f0ac5006603e851110861d6c654877908c2319420f80390f5e06e457187950a5216140a082e3089a127440a873b127e06ec038810107be02dc07a80ab03962d9c41d85450a4a200400c871f02a607d43418563040a1a7c2ce823515d5006600c804b163e03520e5c511108614a42c2841f00fa113440a8207046a33840e281cb17620f0c04484ac816f039405b41bb8b0a00e440a873b102e081417f81f30cca02044238083157a2ec44ab41b98eb61de4571879502820b8c03e844d0a22210c01c88150e7603c402c805303761c7c0fd87c7037224fc05b881701020bfc0f982330cca167458e8846816f040405b812708da129c25283c313e107ee5718289194602e41258aee83772b8c2c2814103ea158c0dd87c70792328c12585c8837716740fa803904da2c7442386650b7e0bfc0dd81fb02cd2e3e234877895870f0c12085dc9467270403e484f8082309203ec41f00f9174e0a0828d008e10a406e407d8a22210c519883b109e24e44228779171e00e424e86450ba620543ad814101f2037c561807d138628741f7830f165e0efa03ec0df04d231fc3d7879515c60ab403e493988ae15b449c4b8f8eb6211c3bc873b171e050433280ff0c861ebc4c781fd0ff20bfa5c7c7dd19c61d6c4238cdd0f5d276e34689db1135033667480cd1171298e023828d03d528ce3038a1f1089276e5ea8aa6934f18ac32548e997aa1bba442c429134d16b633288c08a2314443ee8a330b5a1e540b888850cde23a2442c779146616b43ca8171110a23a652b8844910b16b43ca8a330a4605c428887dd0072205439d841d083e20043d78a83143a270c23084690eb60fbc6328141110a0c3c2a5888110261fe43e388470c561b74238889c8b5b14443ee85ad04c61de45e2875a87231fe41c845ad91d21f1c0df85110fba173401c866f0cd22114423861f13b60b142d649db8a221f743378cae91d323a43ad48998cd22262474c7790a221f7414382630282298c423862b13b615041978ca3050e00e415682cf11d2193c414846d018230b44618cda93b714443ee828704c61cec5c781e9194a204c13c89da994b14443ee826319452e3e28887dd04c61cec0208813194528ce41d8b8f1465306601d8c18990b06946524b8f85523212519c83b0c0e28cc42245eb8cd209742f54511854a1442497cba3125d144628888470eb620545c782ef02563114489897717aa2114677c60710752e3e48981690ef233bc3e3823512ee21143038c7f0f2a1ebc66b8b8e99df) (ReplayFast.packedGroup 6 0x1dd4445881e867f20dc01387d911462b3c19f85290c561eac49a87c30eae1dd4480804b055a0bcc409898f00a618fc62380f4928320dc49dc171135924d601c892d957218ac4ab8b1d058a22740c685a11956209653689f705450cfe3c88757106e009c3ec8acf114600e419f85a3104a2c743e1491f84aa1eaa48dc0af1321209601387d9106e228c567833f051a00e448d882513aa0f8442f87fd008e247c49281e90a7e20c426283be924b0a3417982831149247e41b818b14c226b242fc5a30a1e0c8c5c5885e92370a344ac8a94922b00e458e433f8fb20cfc0c581ad03561f0c459895f055a1fcc3d5433f922a00e430388310fb20a3448d87c3123e211c3fe89f5061a00e455c889d11fe1eac655825503c200b419f834307ea0f044df491f80721f64146816904d61dd448088ff015e034c06b802d008e103c3fe830d0daa0d0c2e78b1c92370a342df87c70106010414081e1015e03040b4882513aa2ae45538a1113fa241248ac51b13592436145882891ef0a2c0d68846804f20dc30388310f5600e450388390eae258c4898791004e233c3ba4027854a00e440687c318be009a46fca7711a302f404048cf8516335c6118c25118e01c4679427d937609f228fc7970a3e13445028a930f2e147c2688a051032022e0ca803904ee21540868189192e083c0458c6e8007000c59648cb80063392025c0030095033600180cc8723000c1c845eb800617aa463c00317b122f6001890c8043000c01048bb8006293245bc003193921160018844916b000c65647c780061f1a459c00319d11d6e001875a9163000c5b7473780061cda452c00311bd225e00188b29117000c445487d800621f22e1c0030b8516fe00185be903f000c40f48178006205a182c00306090de600183789123000c45e437b80060dea1b7c00306dd1bd600186f49027000c409480f8006203a405c00310151fe600187f88fab000c3ea468580061a12375c0030dd5094e00182528147000c051478d80061e323a9c0030ea502060018080844308840da48898f6e294c3b3486f88f22b0425348698a820f5c648485f864614542d18ae7015e26a41fe45b38a6616ca42ec5bb05aa1972273c4e718b9003e437800e8307060c007485789ce2b82423ccd3001d211653e800e9087246c007483b97c2003a419c925001d20a64ad800e904730dc007481589ce2c9a1d0c3a1001d2006467800e8feb24ec00747dd9806003a3e3c8b7001d1ee62738c948f5f225c007479597d6003a3bccbb7001d1dc667c800e8eb722d4007474193d2003a39fcc63001d1cf65e0800e8e7731ac007473992e6003a39bcb29001d1cd6661800e8e671ccc00744d789ce135a205c40b001d147e273851e8e6330d4007472f91ee003a396c915001d1406280800e8e57302400747299866003a393cc05001d1c965ca800e8e432f94007470992de003a373c9cf001d164e2c9800e8d9b2f3c00746b997ae003a2e5c8d1001d17165df800e8b87217c00745c1953e003a2dfc823001d16f64fc800e8b73139c44445b79282003a2d9c891001d157e4c1800e8a8f24d400745459196003a0d9c1b3001d06ae0d5800e89ef13dc00741a7834e003a195c32b001d150e2dc800e8a73170400745378b7a003a29ac5b3001d06b60d6800e8a6714dc00745318a66003a297c539001d140e273854689ff14c400744fd8a6a003a27dc4e70e5906de27381b689f3139c2e241bd89ce06f224ac503001d0dfe27e800e86eb13ec007433189fe003a197c4f9001d0ad627385c2830b16dc00740b789ce0cc203cc4e70b9501de273854280df139c197402b90ae003a012c52f001d003617f82fd04aa0a42005c3c10bb5000e0068003001600ac39580250e3900ae15a86110e620a9415780299226009e1ba8991020a0baa012c1850292009415480290ce21cfa012c0250e62009c39080d3051a1c9443b821f0e72181c39f402982920034001800b056a09b403c807700de00ac01482a90bd21cfc383805b08ce190c58d8c3b06fe03e40fe844905fe12fc25e82e1072602dc1aa84fe86770c2c19d439387260f720c2c00d0016000c3dc8185143e1cfa0c2c185001a000c00587b9056a003400580030ed61cc435c8912830b000c005800d0e3a061439a855f092a10a4397800d0016000c39887b90a8a0a3439285250b7d15162af8141004a009c06941858abe000c005800d0e3a050401280270a8a034c14686070309151639382b50c2212541f8842d0666000c005800d0abe1ee439886070e721b9c392854502e2284438486cd0e2a1ca44af871f14611ca619982b50c2200ac3988195031a1cec068868f179611bc63c873c8e3f071404581c68e130ad434b886d031a07140e3808b00651b9e014802511491b3623a889c8b930c9c373819e892b003424a8bf28a8b148c2df4495804a009c06a8545056a003400580030f7209b40158025004e04a424a85c9094e12b423683b30e3a10140a08735051e271c18483590e5e0c343e787390e7a14f44f687268b9304a415a800d0016000c3dc8611089a115422b844f0e3a1cfc0a0876b00aa0fb430380030056009439887390b9221a420e850511621cba2e4c2b5001a000c005826902de0bac5b18707056e1fd463680750e79151620782b50c2200ac0138415083e1cd439b840508da)) (q (ReplayFast.packedGroup 6 0x11ae24e846a8983127433e43db893a0f6a1efc49d07bd126624e8498892f127424b40278982009a25dc4bb004d12fe25f8026897b12f401344b98972009a261c4c3004d05360a6802682a305440134137826e009a09dc13b004d04f609e8026890b1214013445f88be009a22ec45d004d053e0a78026884f109c0134425884a009a215c42b004d12c62588026896712cc01343d987b2009a25bc4b7004d0f561ea802687a70f4c01344af895e009a245c48b004d12362468026890f121c01344898912009a1e7c3cf004d1196232802688c7118c01343cb8796009a333c667004d050e0a18026828f051c013446788ce009a339c673004d12d625a80268cdb19b401346638cc6009a335c66b004d05260a480268ce319c401346db8a6a249a02ac6610cda01522e5c23f189913d620f8b1286ef181c1bb43a18026004400486da86ef00e40e187f706ee1d44207842918850dde0dd81c30fee14bc2e587bd07421f4c3a88047054a0abc1bb823512be276448943a18b961ef427a8027102206ec0e187f70a5e00e43d282550e6210643a88809008e298c39c889907420082398c2e30e6220642e1886b10411cc61d383a90746146c58e84a50bae2b4c5f445cb89ea009c0dd81c30fee14bc1d383a50b961cdc39888510f29172e3e981bb03861fdc297891302d21d4402385ca89eb00e427a873c9087146c2eb476f86560cc239ec73d082a1dbc4044795985220223b7c1c30fee20840dd87948e7b070c3fb882103760e9c01c879516f1070e39e852703861e2c0dd8b0f0aca1e941d283a308420ce4184830d0b6e204239ec76f004e070c3c5833303762064299887310421cf44214873807213d2435cc1b11e62b5433782ad1399210e196855e8edf108c1d283a30ede204441bc521147d1dbe4218423058d070e1d283a3007214b43a8842106820ce41868c431022070c45342c788ae2c4a0e1c03903860b1c27ac62b157d0b1e41088f1055a28a405780c113221ef20e1c039103a306c4108a570912109c01c81c3080e02bc06082770f7906ee0dd8027083e13d4262886b102106ee27a84c5102220dc41082c710321dbc3d281bb0ea11dbe27a82c710321dbc266806507520e941d180390fee1454210826b09e60d0434181c30d2a00c23b7c7a50ede2c6c154881c858f13d42628811099a21cc3e982c711a60aac42148d38cfe09aa439c7510a1e0ea41d2803911a61ef4439828d11d121ce46987bd029e20dc410866b10e60b5c17e48e997761e2a439c873055a21543c588a5060521ce439830091a7053c41b8821051229744698873902e1e9241bc4f50bfe302a3c6c0390c9513d601c84f51022142441b44f5807213d440c850f106d13d63c6878b07520e9401c883709ea14540c587f710e61d42453c86b004d21ce43982590f4921ce02388a70f4920e6131891e8f1b00e428b8836858f145c01c88370ea220e440c87a50a2e0e9401c83a909e606543de85ff074e192c410860310e6009c0dd806f0fee104c16388088377199c2c583d3085614ec2fb81bb0d0a1e3424684c090e7107c435cb1308ae210e303881c9073145c1d483a3047e176a41bc3a5075213b241ac913106228f21d7c2c51085015601c8055174e0ebc3b0483191d215d2406c631135d1f6614488388f870a9c1bb4791855609ac52a836d164228ea10fc2a9043d03de155821e804f009c15480f70f22203410f45e9817217a23d5c257049202023bac8b30352250c45c4757906e00aa07bc7750eae1eac07b87d912022b8c51a8026805300e401440f7804e18943ab82a5101a00e407b828b0f86317c63b40f792e600e441a80f70f56095c3ab82e31306015207bc0270eae0a943128973123a20c441a8959130a14c407b81e10082263a07bc60d106a009c171875700aa0a943128b210c72113431b838b0f5620340c589890352263c041807110d6040c15888730eea10d4463805319ae03da4c7c2e30c1a01544c1883493131f0c62f82729307009c152880d1305261601382a505c620340f58041007201544c1c86b184a317a4b9c0270c4a1d5c15286370aca25643d5880d04b21dd44b581fb1062236429e803b1406078c18e837300b6256a4b7c22f037925ae2a08c0c92b724f4101495994b2009a48ec91d004d25062ce84949277052c5a4493582961fe239bc0470e6d247e146898891eb061432c4139907204e4129489986563322445c1850cad21c6299837e8ffb14d42b1463f8a6619bc131857d0a6a17ba19fc8b301b5088e0c285330229009e19f80270fb1048627e8185022b196432b85ef19a20494111880f05b903260648121022a0bfa19fc33f0eae18fc3c8891f0ff920e613382fb059e22ca41bc8290082204a3fecbc50ee91aee16988988c7f1d5c19f8837101a06fc31f883512761ff4303883111ea1aec19985c301160f243e1426785120bf4181826710251ff60df860711ea20c441c893b0d7620343ba87fd0aca15f42c68ae909c21374643830f098e10d443347fd927630c43218461190e270c1df87ab098a097400746bb8ffa27d418686bb147118fe4a08757067e20dc31f883905c61eac3038775079220c4480839f0f8621c4643846101f2263c073880a90e306fc2c281890ff2014c4388c011509062617f8741046a062231fc757067e24d43d587c30512) (ReplayFast.packedGroup 6 0x1f6627a86928cf70f3c18e46538b161de20b6c86d0dbe05b44f94561861e1d4210ac0550b9a158462582150fc6190c2338607108210740b8879b1156250a10acc4b0ac2190c22684670c0e1084420830d083a05bc1f78c2b0c020f8c10a45618ac21e6c3ec87e30c0e19ea2b0c7d90fc6201c32985410ac11f663da825d0fb21e6c4a1cbc50ec11f6640386530afa181c420800f0a1205c404587610fb21f32484c3d3028610ac26146539286173e2308b248ac315f448987b502d2096410085610bdd01b619184c5061a284c4d0896909da142c3298339021e086c48485cf00d9030e05c8bdb018602024a6ca550c72269431e8621071220c4135494395061ed249dc523158920065b18ba3063608dc15b82e88e6b0a9401446878e6a02e4400429f854a0abc0144215854a040c343868305420a7c10a8366828f051c040488b890e222a0d8c41b08ea06c2497c81302a21cc2479c2db091a196a04cc2070402026408bc11711e5249e34285f2923b04f40a8808092030f4c1af47c387b2009a105c7c305d6023c10548f3845202023c5c5410f1523c6244865a808b01140f248d384a217d21c5c38b0a9a15d245dc0c10512053c06d80431026253244ec44909311c163398151027a234a372c6e50e09226e2c28b74906b1674197401b803620d2418c01b10611e4600d8790843f006c10f40f7803603da014c01b005107ee00d81fa8117006c0454867803629a221ec01b0879184e00d86129087006c4ed41f5803607d241bc01b125d105e00d841688f7006c23d4821803630e240ec01b1995206600d8ab49023006c5dc4809803622723fbc01b180d082e00d820a88b7006c22d47d380362f7a3dec01b14391e5600d8bac8ea3006c43346ff80362a62377c01b16ed1b7e00d8b2e8dbb006c37f46a7803627c22fec01b0bf9091600d82448d47006c622469f80362a3a34ec01b17251a4600d8ba88d1b006c5d8468b80361a9a340c01b151117ee00d8a308b97006c36e4575803615d22c3c01b156d157e00d889a86d7006c1b544f580361a021d4c01b0d150e9e00d86de874b006c4be43a380361a421bbc01b0d450d9e00d869e86cb006c34e436180361bba18dc01b0d190b1e00d8970836f255c47f8b3b031a28820b0c161036d099e0d687ae8387149c3c441bb877a0ce41a1802f137d04e63388642824304e413340a387aa0d62035c427080501a62138a0e80cb0f540a88026803706ec27a8811075213d40e1836706ca0d84035806900ca028c2078415083e108461787f7065613f41e9858706be006c1ca83970972130c2f685f709161baa051c4f510220e941d180a3106e1fda051c0a302420b1c40e40a381460c6c1bb85cb0fed0dde27a837710210c6e18d84f51022070c2fd860b0abe20843fb81850a420c345c184da863713d440883a50746141427e8a3f0fed028e1d283a306122064051850509fa2cc2051c4f501460c6c00d83a708561d421d3c3a7074a0d7c195879487430cac2128402814713d440881c3024220741ca83970bda17dc0c285431042187c5b983a10fee109426180a309710b1e16383d28abf13f41b3836506c201ac03480650c16183c4108c2f0656157a2c3c4fd06ce0d941b0806b00d2019420a841f0b0e30ba2e5c81907a613f41d38b79065610941ab4587865610941e9835689eb161c3a883a7074a13d466a880889eb13fc19585470e1208bc2e584f50852122c0408aa307aa0d7a27ac121103a115c27a45cb88520cac090881d074e0e8c20580bf01022a8c1af83d508ae107c25241c386ce0d941b0806b00d201940e1840f082a107c2108c2f0fee23cc2e587d30242207441082a70175172e0e1841f08421fdc2e581211085070e09087bd1032070c421c66b11e1070e1b3806500d60d841b280690f7a206442181c30fee048433b8751085622ec61788f3891206ec19584028f7b070c3fb8121103a0b1c2e5c60d06ce0194035806906c20d943078c2f065618443de84250b96283c3a848438242199c478481982420b1c40e43a99032048440e83a90746210a2e5c36706ca0d84035806900ca182c30785cb1041210e2b6884291e3306c41047a5897a029425c4121837604823c5c3d30bed172e2448c2e824304842c3c1c30fed0e862108377874a0e8c41b412187421f4c5a8836700ca01ac034836106ca04843038b0c82430e843e983770f161d441b3806500d601a41b08365117630bc41084290656248c1d483a30f4a172c2c3881900aa0482474c489141d0e361af835d071a002245dc3a7074a33521d0c2e3074e0ea401c83a1134e2b4a1d0c8bb10320e8462487a491a7020412985430be9232e215814f09850e8627e844d09ea118c1e9845d0db60e8245dc3770f160d9c1b2836100d601a403283a9074614a42eb85650c86113427a846717fd229e30b80aa8c270aa45e1420b854e082a068c61d01a106c630981b090bf184c42f43f98c3a0fe2001c2e3000522760838cb0883b070c20e489985c622ea354c6250d5121ce0838b568a4b070c29244138c32104a435c617160d1dd614687748eaf0a343ab4139851204e242ec513197d20e62a0883890a30a3449d473d8852226239bc61711391cc614388ca8cfb19a442e46758a7a27b202ac66f00a9127624e8674885b12742164433893a10ca217c49d085d))))) (q (q (q (ReplayFast.packedGroup 6 0xccc05b84c50a0e0d741ad87b9081e10ac1d980a7076207ac0c5816909de13c42d283250dc21ba42c383a30dba11cc25541d384660a2c61288bd10d202dc0d6404f809e001c3eb82330516011c29f89e303d60924612404f84660a2c02781a5109e309c54687a8809f0cb441182330c8a001c3eb804f02ff060c391404f809e05fc01d828b0ee6074c128c28b11bd013e01d828b00e61dcc4638bdb01ba1dcc0278073118e05fc01d8233051610b412487ed096e12c44d5865a8493095c3d4403f97a2029c01f4233800e1f5c15280070fae02ec41741f7884e23a20e9c1cd0f51060e06280cb0c1a06fc0c18c2512261dfc0e7882f0836061c0aa806d0cfd073e14589370352030a0c3c5af12d2133433f41838082058e05c828b030609fa062c163018a1e8a0c1c2a5055a2d82062c0070fa20a2c0c18807048e2c0c40180c511b1060e66b876c82c7061c403818302c61bcc4668c2504ae1e8a0b1c7a30306061c403884f0516058c0e6c24912a5058e0b18183030e201c14581cd039e02bc05e87fb15b602043d5846d129e014413c81ff09ce197a0c3c0070fa2058c557880282c7001c3e881630a7a060c0c386f303a6075e46682651849061e0c180070fa217340df8163114214f40c381d3848e201a0c3c28b00761e8c12c81e1035218340658187039e1fec0c584c509de16740d481cd015e09e45218904839b0a2c0e641cf851603040e6ca770ed9061e20784150ff6205420f8488830726b445c86f282c70a2c43f87a3019a1bcc0d2817503c5033601d8c1e81970a2c28785150a12200c3ff80c511b21e8a062c041184a201c00387d1037e02ec30388da802b0a2c0d28c85184e0942003c1d3000e075c14581cf01960a02003c28b039a24dc0038015067e02e414581d301ba0504062817f0e39031600a828b000e033419f80b9015e07340c181d302d2058c41c86bb0f8e05ec06287a882c70054428828b01ba0504094892503a60cfc05c80070042033420f8183016e07344df88a503d201dc1ac83b307be0dc41b9836f02f6058c4de8665095a115c3be4163859e0ad40fb8232800f033400a8183016e073414589bf114a07a40e9800702c605dc0c38541124a21441678c2304660ad41b9831f07be0d620c3c1d302ee058c00a81cd051626fc45281e9030601dc0c385e301ba22cc17a8232830f073414589bf114a07a40e981770306048403b40c5830e06c406241879456201a066c015051600760a780dc802b0734145801d17e2005200ec1cd003a20e42168942803b074c0bb8175019a073414589bf114a07a40c1807708560be415682d313522a5c3da4015819a073414589bf114a07a40c181d3002a26bc0bf801d06aa10b41ec8076802b1c8c066840f039a0a2c4df88a503d214140c1860d03a60bcc05789a106461bcc2a0853f07e600540c3871b127228ac3d087150cca207a179c72303060a2c13d82ad05a61c5454b8a95128600520e6c1d3051606a40e688b305e61dd200ec01d0fd927361548b2a937f0b44141433f85160cfa4dec2d30516196c1808497029d26b60ba87a2917305ec3d1433f91720cfa3bac28b117222cc06941cf83a60a2c0e78041102609ea127c0470856036a0e9c1d30e62093c3ba42f384f20be2140c041135d074e1798281035222cc14589ad01b601040e989af90260be24d6c281035222cc14580bd04f2229417c492591660a2c42888d101ad0a06145892503c20104409828085e7033414582f305f2204c02081e104f2034a4d4c82b152a20ba179c26105e61f523e3c7230de606c438a4757888a125a140c77505f1060e14581ad0f8e060c14081e08307060c140c0410b7d060e34381ad0516243449b82ad05a60a040ba89af03050a060d6828b126e2434169828101720ab42df80730f8e1d5c4d4817b135a26be2ce803913de1ed24d6c1ad0e6526a61bd85c70e6526963038848931f18dc2b5826b17aa1a42267c4350ea104ee0a6813b0101084620f84571299006e4c7821110960a7c3e488490eba25dc00d882b084e12244de401b931e212431282ab007210541f0894d134a11642298605099e006a4d3c7d30c09269631289978c2628f24c7c75d16a2212c3bd829f0f921ec43038913119e28124c5c3d50101260e2448983101e23c24c1c14d07aa009a0d3c1a70edd1e563b7840b031602bc527464787a6130a31ac2a90ebd05760ae874287e710ac506415d82ba260a00cc01914ad05761f98763167605743bd80550c6a053c1468c608c6b2cec3088769057632cc4c543f7897a11b439b415d87e618441f08c1512ae0efc55c815d15a2067a1f9c9150c2218d428b819510aa19241f9860309d210541fb4635837e2cec308898f0eee1f942918877196610541f086350efa19c44cb86470f2a09c459a4647831a132432382728f2b18443ca847a932f189c59e4795861a28e45f489c68c6b148c30f897f0c6a1e524c7c6071313087c3be498587a617b24c1ca450ef925f613488a68ad3155435384a6883315a43b44335883230a44e383350949093e12788b292df1b7c302455592fa129a1f9c27707e61552043c5ef008e23844b74085810a021c255497d812212924b9c673029e0c024b8c23d169525661438828925f0a1c3388731125e04f445282fa92870a1c13189430ce60bea4a1c673125d) (q (ReplayFast.packedGroup 6 0xfc3ce87810a7e1eb42b68c17059a0b2c04944b189620e5c3cf86710f6619cc3d8866b0f6a00fc3ce82c5182d074630881d089630e5c3cf86710cd61ed43d9861f007e1e74308870911261e5219fc4b1067d12de1cb84b70f3d0cfe3da827b0f66170419f87808b8321dc582433f872e1e7c33287650e8e0504146833e80cb109424488f100ca1fe200ec42b0039155e16287b4827b04f437582fa8a33112408fc11f092d141e48e84bd098612344c544f18b9a22ac2a085ee896f142428d85c30f6112c6135803f114e1e7221cc61f121615ac2b9826b133a2f5426a843906c111ce2b6851b1739115e2ab8b3c88972e7c1fc43b1806611fa1cbc03f053e1e721c4c8550f010d6648d80d286ab050401f879d0f462cec3d4842906aa035219ec0d908da0cf21aac7a3007a010c0a08bc9007e1e7459d87a9085219141a988550816047c44e4353807e0b143ce4347828200fc3ce828d008e036c21487a916761ed4332833f96da1d4a18fc6250552263a17ac8350bad0bce32c8125092d0ad653f8642850711b420942818c22266a13fc625131d09ee01f879d0c6209fc3d8828105061ed44ba84570cce3074135815512be09ec15688f4850700fc3ce8631183a229c52b4281850211644ba428190da00fc3ce861104ca25d41f484530c0a0d842a78a3c84ff295c01f879d0c2209a452a836d16421d441b0815502b21ab44af8a4f021a27fc65d427b807e1e7430883e908b2114c1638cba84cb1884311836084a30fac30240938bb2024c2eb41c18d5609040e08367120602c413b42458c22145c44740a787a610ac013403f814e00fc144874684672a8c44241d38932100a053c1d3014d07ae215804301b9074e01f840f083e074a053c245014e00fc409814b0e8d029e01f824505a20b4c3da862b0c16204c04182ad014e08cc1818731046a094c3c087b10a52193c3268ab9157a11c43408a8b0aca1ecc0f58642846700fc12282d30f6a204c04182ad04a219bc11942518f6a18ac305803f05c61ec4327864d15722af42388b9104930ddc30a86c1025d029e01f824505a61ed415680a70ce208ca053c03f048a0b4c3da862b0c16204c1568303014e193c23681eb097d09163b282450f661d1c01f88b50f6a001c65181410f0208d417e80550ce21ec4124827b03162e5c5824249815e03044fd4245807e18943a3800714ae28f43c0816b0c2508ce01c87b3183a0062061c1ad0a5e030a0f3c389070a0d0a049c093048906a6334867d123a12fa09fc669122d00fe09f87ad007e1e7c30380f70f6504fe01f89630f3d04260c58a5f035900fe3c0879f00720a9405d87470f6a0a2c01083f1082a00fc0d487a30a4209ac5ea806d02d21d9435f81ad184a213c0f08083027e2f6c11a80dd015e0bbc2168adb021204c20d4c747004210541f08039008e0924135816902de23dc262868f0c0a18bc31683a5061e146201fc7810e8e00841f8879f054a02ec3da828b0f5a08cc023853f0d0e235c05b89130eca05a466b81e70e0e06a401f825084671eb43c0874700420fc43cf82a50f460cb4411823304d5092628d85090f623094132883a846732840c341a78a5e069a0f5c2e313821ecc22680390eca119c20f8747000e0f243c087b503ae07ac3d689670a46270c1f7830f0dbe0efa0f5c9c10c0e1eca0ebc4710c520d1c38b855510de1a9a0e9c41508421d1c3d488bb0f45074628989e6839f07042ec41a58c3a264c16384f083070f8420884750b8105fe2b58573106103b608d844a81870a1c1688813114a2652015c5410055027612c896a80ef121c22e84be80a30c8458a404f874e2eca01bc41b10bd00ae023842b12010086145802100ee10a4015806f035a24da015c021005601441458955035200da015c05100420304206812500ae0a2c461802b06f2126438e8bdb101d00ae01080c1051600ec5d0804f004200ac028407780a201dc0108129009e00ae0158b0a80ef014401080c10516036c0238041126e06a40d680770101015e028802101820a2c2138937035206b402b87bf0102093c03bc12500de283a02bc041029a036a028c9470041013e010828b0182230c003804f0ed62554517809d035206b4214806f006d013e060828b0076034c02780730f7d013e003828b018229dc3b440378516030406180ad185a047422480ec80570a9414580c11186001c659879f039e304c3b54021804206940e987a8804300dc0278233000e1f5c14587a900422fc4612825700a2278c0154051800a0c7a015c373072e015c4ad40218f5200dc119828b109e0084182802b03c2253c3d5880f050500ae3d48233109e00ac01b828b039a013c0d68773118e094406e8c2106a601da015c037003e0c24027882705160964015896b019613144ef84da806f08cc145817f00a220ac29985410f52075c01b81d102f62fc439140378466075c1198645000e1f5c1458183109e1c8c3b981cd00b200dc12841d782ea075a028c7a900a206b40e9c23305162fc44278c25184e253c4cc872280a317340bf804f00ee011c00387d704660a2c61280711332058c3918051006d05fe1198645000e1f5c14581d3184a01c402081eb0f522664610817e83d708cc6128041051609220e9c233184a074c4158047009e209c00387d7051607ac124c1ad049207a20f5c083008e) (ReplayFast.packedGroup 6 0x16641a241098ae61d7430387590a36177c3a58bfb0ec21bbc32d88f1021211b414987548ddf00f45fd8761101e0b643a18467028e296a084c0390cb61964478846d0b3a1d5456d81091541177e49787430c62163e0a4846714cd030e06188288b0b161401e45738ae61d845fd874b08c616b22b9c66d0ae61bbc2288929095e2cca2b9c66d08c6319c33684630ae6195c2ef86428ae719b423184870dfa0d12231c4670e85082e15782a70415114622e8462833b163c407825f05b20b6c3038759033a1d3c1eb89cb116e1d0a0cec731033a1d7c228803d0b1e19642ce83bb06461d542b988b08e6306743af8451007a163c407857384be1d0c029820702d230fa0cec31f08a215cc169819d0e9515ce32c88f10b3a17143aa419d833a1d7c277c2ab03f5067622884c50a2a191401c826d0ae61d2c210830d00da1d5424488f109be195c156816f02e2167427782a5193606722e2c323077515ce169813f0ae60d1450a85ad989200f22b9c58d18621d0a228c5ad0ebe189439d85c5108a1d2c153888d0e960a9c47a82ad0b8a18940c28223022a1d14012863705d61d642b9856b007a249c565863907b204b422883a68b5b06142d6874b08f21cc2231c46306891cc611181150e8a00944b187588e4713f4384471b861e268c4bf47078d0604b2382c59900791bbe33684ec8c0308d4300468b8b6a17e214dc2c112be084c14d41978582065c4af46018bee162e2c5803c8a2731b401e43bb8c1a0eea16ec3d305b913b6541803c88f3163c01e43b9924e00f20bec53f02fa298a166c5130b460ef41e183b907120b3406c86510c96064c2ff86010c4e1bbc27683a7018e2d62166c5130b460ef41e183b908ea11e434584cb15022d4c42e411388f20b3459c886b10e6044a379c5570bed1bb622f867a8dd70f4c46546bb885612f20bcc17900791a06009800900220c1a30dc61b175d19f60be803c837b23840de467b8cf6118c629467b9556119c532427d8c1a324a133c267035a09f2063c477018d0b7609d8026845316142b1822905b9188e1e1834f1899187638b855506cd178e266818f17d91786501803c8b83207c01e459b8c320c8c5a38a128b2b11b41d984be8aaf097401e440b88220fba112c77708161df42b682248817102c3bf874309371994146803d04aa260449a83028817126c1fe876702ba1dcc16286450b9a1cdc54a846d08161d0a283c671060612de12a803c89631fa4436440b8ce20a340a78427097a0bf4013846313d60f743f8840a89370ff43b382c502ba18ac30881bf182a23fc4af8737157a2ae448a84710b4222b4151815b11522d3a1fec0070e850f0617181bf007a024c12a8cb8873f0a1c45a80070ec10e5e05d806c871311c45b8412d825604b41b34355889e0fba1a9c3ef07c61d421a3c21d0dd90bce2da82f3166504562e281850bde094c08a42238b8a06142998223114a17ba0a3c137028d0cfe1e9867a8597165401e427b978e00c2127cccf07b5074e3158c0e83531d840c4cb3b0ea9027e31583ae807f0f042ee403d84f6181c1cb879f04f600fc01e87a30ce20cfc3d68269083900fe01e827b0eca1e8c19f86070f5a1b542b28643089a119c13483aa807b09ec01e87a9007e1e7404f8b3b035200fc3ce803d0f52062404f8b3b0c0e0e5c3cf86710c8a190c2b281d30f62166c3a3842b029e12f4261849b0766049457a85dc83a700f43d4803f0f3a027c59d83970f3e19c41e988cb0e8d062601e87a9007e1e7404f8b3b0c0e1eb41cb879f0ce2141428d85230a121ec43c083d304c61c14181828d0e8d027e04f81890353119c3b241898312027c1cb879f0f6a19943a3842b029e130c28383cb05aa2d345354189813e0e5c3cf87b50cca117424386070c86166c1e981a8813f0e5c3cf87b50cca00f419f86070f5a1d943a3809f0c8615940c4859b0b8609a44884189872e1e7c33281890aba0e7c53541898cae196416b8496813f0e5c3cf803f0f3a00f43d487b50c0e1eb425b87650c221d1c0a083e106660cfc234846114d609a404f84c5011618143c08047051a0cfc01f879d052e0d6204fc6650e8214dc16b87570cad017e23780d0807b00f42148746807b09ec3b282cb072e1e7c01f879d0c0e00f423086430b36017c156874702820b1417f87b50bc2196202fc05f015e0d4a02fc03d05960e5c3cf860708c2190c2cd8747121200fc3ce83470712151201ec74705960e5c3cf8141013e00f41468347049d00f61cb879f028200fc3ce86070f5a0ccc3c08967073e03545358043007a017c07f846706aa1ed43fc8188813f0e5c3cf803f0f3a0b2c05780bf013e0a343c0839f14d60d4c15683fd0c86119c628832b0e82074a1fec2ad007e1e742ae86590aad0d4e01f89910f39027e1cb879f0282027c06e42cb872e1e7c16587b50cca09ee13d87b285970cfc1cb879f05961ec43378c1c85970d4c31582cb007e0ebc3ce433d8a1e0ff2165c2cb07e20ccc1cb803f0f3a141419e81bf0a7e14bc3d685a3098a066c1fe8b85059a0c9404986e30ace15bc40c8b530c522aa21fec5a30c220ff413a8a710ca10d4e01f8c150f390cf601f879d0f020d4c42a833c85970e5c3cf803f0f3a19c433586730f661ed43d884b105960cf639b832b14310b2e282803f0f3a168c165819506790b2e2d18505072e))) (q (q (ReplayFast.packedGroup 6 0x854172884b0b3e107c30a8337034a036414b8605098a2b120d2c19510aa0b0c13b893f034a167c27483f50c0a12ac3178a7285cb1a9c044808f039107464b081bf043e07443a587430b1e1d7a0e8c21f032a2154156895712c201fc2ce81d1029e0b94426877f0ce2085417f8607109608d45cb884085cb01fc2ce8961032a255c42a821f03a2053c156834d05c9074615681d10cb20d36451866b0fc10d26440803c866f0f8c4ff86b107490b9632e848d048b00f440b82fe83a30abc47641c793a2215206ccb5f011b05ac135407f80fe0fc4122407f811a145c0ca81c7011a00bc0ca85170c220364279807f0bb60cdc1d886c908f9036628682e5011a08fc06c8ac70fc103661a4802f029e0b94286808d05ce08d442a82ad032a145c17f86710cd621340e88c5107ea0362173c82d0c0e209a172c08d005e065428b861110aa13cc443810d05ca0b9c40e86af069a0c8c481434d90aa065428b8611110e043403f84f3005e0b9c11c83650d2600ca173c07f0bb2176c2b88337078a1b241d8407f848201fa172c517032a02340e3c1c904722154443810d04820c6c62d81c684bb1a1401e408d811a0974122c1950c2209142668b5e85770f4c29d85f684bb18441f082450bfe0aa44d3423d8b06165c57b41c193821da448487d0811b02dc0178349032a145c308808d105a21245bd880508560f4c286883f0a760d7c11e802d0fc207240e08600847b19cc20a83e116f6201421583d30dd614ec2268930838300bc333885505762132046c08d0c0e143441e408d88f21434303802f0cda190c2338776811705c4045402f883e065428b8611110e09142798855021a13340e082b7005e105c1fa808d047e08f417383650ded02360e4886d177a0c6a017c51710aa070412284cd032a221c30884f3056e0aec08681950a2e1844046802f06ee1abc481408d85ca21b4400402f92e20234017825d0dca0c9212ec9210955070612e8385069a0914266851710aa0654443810d07820fdc0e081c487ef083c120886d0635070612284cb099a145c42a81950a1a1a0c15481c087830aa44d2425d869a181c01e825d05520e1212ec38510aa0ab41a487e104ba0fdc17f866907810fde0a08cc4870b0d3412284cb099a17fc0ca851710aa14341358c5b0d061a4430886ab12062cec135803d055a07041d68c89134a181c3f085eb0ef907063088385041e07021a6c50d07ee20fc1a6850d07ee0aa441f43f790aa14341fb84250a1a18c428b8855055a065412284cb069219942188385055a08d417f81410eed0e1629581c90bb2176c0468385076215e43528694886319940ca8517107a10c417f823504ba275c0e2443195f222ca212c50d164621021fbc2af0fb50f06591884c86930d2431a875f069b0d343e98244869b091459085ff099a18e422c88208693143457941a981861d24162862b00ca19140d486170cf2099c3ae851b14a21cdc55c8abd0c9a16a423685a114e60d2453a872e86931d3c219830d150e100a133c0c30e920b1431580650c8a06a437c873708da019421980c30e920b1431586450352185c47f864d015e16741a6872f081a2c8c1a4889f0e8909562cc866f04ba2594624419d858a2c8c19589570c9a062c4a040c380ca00e40ce874b084a1d74218828704aa0f0406183f70ec218ac55c8abd04ce1d644ac82ad102616a4041858706cd0fde0ce874b110610c21e0c19d0e9610c41cf84250eba0194287819d0e9610c41438039078109560ce874b08620a1c03284250eba19e401c82550a1e0e7c1e0cab9157a168c1fb8a950eaa0ab451786f10e9a0f043a14255850e019412a88b50ec10956061862b04a9030e143852701861d3a12ac1ad02d20a1c01c82670eb200f412a81e303c214bc016874f061a25b2218caed0c0e10c2228ca730bb612b412086a688631d64212875d0072019433c88eb154e1d140ce874b0c62149401e874313861ef41f7830f08621d8403e846d094e1994460812908a215742fc8a6688a306743a582d300fa10943ae88eb0072190c2fc873f169a131442b887d050a0bfc091881688630fbc31581d70b9510960ce86070eb2109450487450a4610c42b2857d0b1a138426e8ae9068a0c3c26384ce886301943a58451083a1d3c2e1876100721d1429186790cde190c22684311386132426381d70ac20fba228c66f08a21d8409f89110aca190c2fc874288a31314218c7450a46270c1df4425833a1d2c33788970e850fde23a862b15510ce64c0803c85270ddc54086c1025e2dfa0cecbfb0ec2019415286070eb21d0c489803d17aa074c3ae866118da0674345865883a701d42bb86a304760c6a084c81305f5019603286630ce21d8403bcbfb0e9501962b9875d0c0e1d640848749053e1d2c032876100ee118c14987550e860524321856501f2037c19c826903a50ce628d8039154e284448884dd099211ea149c0770e9e10940328761053e1d2c3a1814907ed01de303875900ca1d8403b84630c8501de2b9875d0aca147436a88a680cb0a7c3a585730eba181c3ac851b0072177c32b865b04620ab448e8275015e01dc3aa8065080e10343a7840f064201bc18683390a6e0ecc22884be80ef0a7c3a585df0cb600f432b8231123a1fe41f8829308ba01dc3d283d50861177e243803d05271d0c2338c3b0c86) (ReplayFast.packedGroup 6 0x176303877700c21d8c112805d0ef5018601c817104d61d0c03e886d00ea02643bf88ff0ece092c02a867100c21dea04cc665079202643b3407d8a462aec051862b0ece0f243bf4075807205c429189c3022201f403a8aa5121d01f63a185230efe01f41e4893f0ecd044631687ea80fb031c03e409980621c8413a82ad0bf6196c041846d0722026203eca6d162201f2063c5ff0c5e158426f40a39576063414c881a80fb1d0c018877f0cca1c84459886d0d121c4c18d86af0b62020c05a87f908c6105435c865b0ef611b4311848c80eb00e449f81710a46270c31583bf02ba23fc55d84c714da1a245888b5c80c3182c20f8529157a2ae4315817100ea161c0304075889e0d32030c0310d8e0d9c38f8abb034100c6018807d196500ce2378adc806301f43b4829f00fa1da405d877f0ece09543be8743014600c419980330ec6008408886890d061abc0638061010601d4059880f0ef62b6c3308a4a8223011c0a9826b02d205bc0b187770e3a0b2c56640c780fa1da43a187670146107c018833300661d8c01083f1016e0f84023828b0c1a1aac0638129025604b4059820915b6128425189c70612034c05e808110d21dec287823b1711031e17782eb041e031c1b34033883e145c5d1808d10da263434186fb0d2600cc0e681dd025a0d9c17581110705077611b8918839b08fc472847f032604b2018c07d0ed2028c3b382550efa1db40e680550ef601d41de8031011a239459f870680631db41de8515083e1d0c306876300422bec0ee8b8713262eac18587d90061073605187670e86073415380210ec50a9e03e876903ef09ac2bb8836839b1db428a80a3083e01f43b480bb0efe18341f08afb0826166c4d08477054d028e03e876901761dfc3b382550efa1d0c3068663039a1d8c28b80a30eda01bc21081f70ee60f8457d82cc814701f43b482550efa02ec3bf866311e61d0c21589830ee602dc20a83e107120f2c0408aa307aa028c4c384c287971df433182d9169a196c243867b14ca0f2c2614389825204ec47282d910b61dea0e6c07d0ed202ec3b3874305160e242158047039a04ec5f181eb83d602020e6c87b03990e263a1876700420f8420a82550efa1dfc331860d0eda2bec06582cd8826166c4d0810f054f1334487425580fa1da412a886284cf08fc62d81f484ab01f43b482a7119218cc09fc45308b2183416388e6822f19cc375409995b61dca03ec07d0efa33143128743145a053c52b8625147a0f04309816b0ec501f630382cd0ef601f402ec7430ec6098c3378007051a11e42d6833909360c0c4f58117013208140bd805c80fb0b343bd866f04ce1dfc03e876700fe1674578885480fb04fc03e85ad04aa1114532426796461d9c166877b0cde092c13342cd8eee142430685a10cca19c43bf841f0b460e241128763059a178c436881911f116862d082250ec516863bb85a10ece05c42d3c07f0ba224422d0c74304970a242e088b3059e092c17d459f846204ea0acc1590dbe19fa2ccc0250b79165e181809905f5164601087c089af06640c78782837b06f40f442f386fa0bca0b0c4d702c2080a2c7c01b0f2d160e3b080070f350ba601c8509098a0ba41758bdd011e2f4a2bfcb3915fd08f655384e109be15bc3de84c906a500f611e803c84ab095401e417d82fa00f2114c22900790336066803c839b073401e409d813a00f22b9c653007915c644d803c8133026401e4511919e00f2286c7ab0079000e001803c89f31de401e400d801a00f2025c04b007913a6430803c899f19d401e44cb936600f215ec2bd00790c6618c803c8963164401e44ab948e00f2254cc71007911f65fb803c88f71fcc01e4473902e00f2238c6f50079118e405803c8863272c01e442591aa00f20f9c1f3007907c60f8803c83fb07f401e425f84be00f2126c24d0079092e125803c882f160c01e405980b200f21fbc8750079080e101803c840b081401e405b80b600f21eec59700790806100803c840f081c01e43c58afe00f20bac175007906060c0803c84af095c01e425984b200f212dc25b00790ed64dc8494871f1084647401b80361dea1b5c42709790cee2db803c843708c427c405380a600f200dc75d00360a341c3401b80361f7c0a083c51092086c3388467178a0bf407c811d1149086e00d87df000e1f24308838f081e0f14424849b10962cec41585d31006050401e8ae3055a0d644c8895f0b5200b43158915157a1cdc10d88ad0546056c2ac83b503de1b4436986e306760daa1e2c01b0fbe05041e0404f8dfe044402743c1913200f21d8cae300790e3e1c780d7015e0ec43e48007070d0ec600d87df115614421c7c141070f006c3ef4385804e12f41c783dc86ef086c10e895e83ff07fc01e417b82f600f21b2c7b700421e121b1c3c30bb6023c25442e587c611c431483630c16192c2d3886f0c3a0d54172855506361a8456b886c869b0f8c23886290c16192c2d3886f0aaa12c418d42e588462fba161c5a300fd0afe27a8b8c84ef189c58b41d18ada2fd4239863d12660e1c0b78820834b287c3be40d983a2107c06c8855055a01fc2ce8a4312c2184449f819512ae215416181d10a2e0b942b4861100fe12ac22783e908ae252453982be81b306544ab877f032a255c10f884d10aa184428b81d1058609dc49f896100fe)) (q (ReplayFast.packedGroup 6 0x107c171844d094a0ecc0fb8225070e07ec04e422580aa10c4179825f116107de2308469156205c411240e383ee030c0108adb04da0274071890e83ef0a942bb4061855e17344bb875f002e00e4018841f054a07dc48983af0aee1e64030802c83ef0a940fb42af92ee0b8c1c382af10ce1e62157c977002e0b8c1c3875f00720a9448981d30aee1ab4436815512ba1f2c0598adb0041005e4bb8016817700e4421836906ce157c34183e3087e1fa204ecb510059005e2368039054a244c05d802d002e02740fd81d310da2f540aa895d136d07ee15280e310da074a071c0c3122600c40b7816b0a222c2204ec0170b9a0a9405d802d007215dc489803105c61d7c260883703a61e644368bd502a6055441f895d0f96335c14580210f42196c1f882bd00760b640fd4017854a02ec0168039083e15dc489803105c60e1c00b875f106e1e64030c25900c220fc33f853d02a605544ae87cb19ae0a2c60c87a080c31e640b482a502de2f5400086b50dae1b2c04e87cb055e0ba4030409d8ebe00e4136828b0042243c071809d07c231641fd4017922605a4152803100aa11e428986570b7616d432d801703f20ab463e8200875f182c559439189f6080a1c6c2590a660332011c17b0045042e08588ac8713199c0164383891200b21a0c28d0a0d0b961318673046d0a4e21a83bd058a23fc55c8abd0e6e09dc057846d081a0c84457834106160a4c15f8bc6849f113c172414d849e17b2021c42b008503fe07f80308087010c0a680dc81f303e4018436b87ae33b21a6c2270ac50d1e4168b3b0f950d0e230803080b7016c01842eb8dda00c216fc2ab100906ce0d983748567133415942cd83e6158a165c48506d50aae018866d08ce13b2153c5090a2e1e4a14dc57d0ffa089c3934267896610ac2f985f70a0614d212bc427091624aa12ac30d061e172a122c42116f908de0a788648057004c0048011068a2ac4183802a828f051c01842258c0e3362017c113005e08943248854844b15a438b85ab0bfe0d1c32842238a5e1c2210cc9c10fc1074650587e0839b10643c241438ab21c3a07bc88b0059026621480470a82164c195809912460e3202bc039195621cc5bf402d8ec203dc4268ac5039a03dc42681d1083e050c02b802d0f360154425803902e221dc2d38aa70f7a24fc05182158afe21b4107c713063616c44f041d180ae073407b884d053e228a0e6c0f7109a074442081cd0b0a083c321844d05c6152c016879b02e2050c02b80390062272410a8141083e1074135884b047a201c045857f014624fc1878569018e017c2368825105e1cbc15680bf0489074607b8c88839b00c407b884d042a181c2e7884b1082190c2b28705187a10d4016879b02e2050c5538ae90ac22e620a1c0f7109a00b449d879a81ef00b43cd82a900fa08440188143039a03dc3f1413f8a360742016c219109a00b402b83c1027d068e18b8738805b00b40f8417782ee068a107c20f0fc5086602b829f005a1f8c4518208841f0a7c02b420d88520262016ca1f109a2b1402b802d027f0a7c3f1402d806206fc09f858f0a36083c403830d02fa00b4106420f8062011c106c141051a015c1d882ad06b1082625b81af978a00c209fca1f027e213202bc057041221340d789770fc506be0d785830f9908263b08ac5035e1e6c3e680070fc6015c01882150b1e244c1528bd503a507ee463842d01b904fe10a803080af04fc3038841027e06bc3cd87cd00721d84003828b00ae1f8c48982a502d2105401889c9042a050c07f858f07e6016428d8807072e06b44868bf1184e0b7c5fc8714827f1d843e681af0f360a2c09f83f303e3050c018413f835e1e6c42687cd03e22104312805707e20aa41968823027e18e20f8c2a903f5077609d80dd01ae010446841af83ba2104303821f1099059e0d781f102cd07764b181dc81ef212c10a80f71099077601887cd0fc6077442687610fc605041448215109614a412588a30c0e210429288070096204c168804300a617a406941dd80621d840a081cd855201f4001884a8293052401841c586ee1764106820f12bd069e30582a9087106961568c1682fb0ef4211834282c7182c55c415d896e05f208ac25b05f102662978047034e1cf4448405d85ee035a018c74300ba1df4018876901321d8c08a814f0781045602e81a4813301744c4407d94aa0db4590899f06c100c602e877d00620aac52a836d16420d841d2807d17fa14a411f88e518b6099c0e282190db901f602e877d00620aac1b68a55007209ac312897502b2239a018c05d0efa00c43bd807d0ec602643b482a9017608443bf86670446159443140e38a6606b443c8c24813300c43bd807d0ec614cc02e877d04c602643bf81850cd216f42fa856511ea18943fc8a4107b1026604c876700ba1df4018861f0ef601f43b18533075d026603e83fd0ec501f603e87430ef6162c018802500ba1df415480990ed202ec108877f0cce045204cc05d0efa0aa42c5803105c6155c2cc877f1656053c238407d837e01743be87e514ad01d659c868c80bf017c3a8406780aa11e4111406180720abc139819f00ce0a6c10980e30c5e0a7202ec0310c0e1ddc01c805d0ed232cc12387430efe258c489876302d205bc00086cb00c21d9c15782731936067a030c1ad05163094427825703c1) (ReplayFast.packedGroup 6 0x1c92076c527100a14a43cc851b107e1d7c00b815d0fc103760d5876f105a2cec1d887ae803b050423d8039003a201400387cb051a0ab413a80af01ae1cdc48a841d081e109c172882d10920c3428e83f516a9007600387cb051a011c00e8b3b105a10a40a080dc814f00e40dc87e10ebe09ac00380ab0f950026004829b096100260048565089a0aac0b280a70ce60742053c0090aca113450580ed0012059422282ab0fc2097c0a780a6853733ac004425f801215942268a0b0aca1134155858b044103b60048565089a0aac505875e8013117c1e2829b01da0e6c66c800909fa1504558856515390026009801100120c1434083d304bd0a6e07683d3073615ec29d85890d02004c008830504bf0d5c215834481db162c1cd80ed04be157422f8cd884bf03b43ff838903da209c12f8a1308da03aa12fc389073603dc1e28cd881db0e2412f87190a4231d40c280ed0f11097e1e2825f07360a6c5be844501d50a6e12f839b0aba117c5be425f88420c342b2844d16810886402883f0a4210841868b4083db0e0c21641b588421d3a0b2c58b048d048e3cc807f0f95046616b82d5010103b6299842d082212bc09288d281d70e2421640c985a61062050c66f001e061421680a1088a16b2050c66f001e061420882d704a60b5404080c905a602843408013065e125429981b481430aac007866f030a104416b842d092e0b4c12982d5010218fc2be829b0be60ffc20080a1014a0c0c06a8290819316341e885f28137048c0764049802203ac511400f88f2003c337816c801f026c27e866f02ca0324002800f106600441e6858d17020dac32184ed0a860e541ad8049024206d4198400f813613f4337811909ee2e04340857d0aae003a08cc1650192026c27e866f0d9a04640084165813619bc27e822102ca1b340f6416589fa059427b825f1702004a110c09b09fa0cbc04d84fd0cde14d40f6c1190025032604d866f09fa032418382210d9a07b2110c4fd0cde08841e680090a6a15f418ac5570bdd088627e82ab0cde1b6c004858d062a13b42fb85ed044213dc090842f06ad0c1e04d866f09fa164c0f6c00902330f342c686f28193026c33784fd06f60c1c182836f03da1c8c3b7854306ba06d44348263041a0204064840d024a046417f435d8a8613f433781210b6611e41b58813009202041ad81350bce0bfa0f6c09b09fa0aac3378c8b16761e1c09085b3085e0d5c1ae83d70091053613181ae8137053404d416d8686190a0a6c3430b59026e337860705561734171842506e6152c31f85350afa097c0a681ed0a0a026c3ff87890072107c5f381710e9e270c0eb83ef02420c3c444816d06c106de0188207180203ba04dc607084a026c337857d055618fc3c9842317ce173417187590242222408981b6813719bc15584250afa0dcc29a8be7075605a42ab8207013617ca276c5331289109621284ed16f9109633786070b9a10942c0851189d23362212c2ab0cde13b42928ab10a66098c20e816908f210941edc2070137026c1ed44ed8cde1634274c4610c850e76155866f0c8611341ce83ab02d2155c10344cd89fa32da260c62b054627dc32744b38fbe0aac3f044a18dbe136a24ec18510e103ee02980fa826f17dc25f813704b9126e27e89848873103c20a84bd07061f5a204c409024610e2244c461091112662ce83fc88170f84205449381161eda247c3d5085a12541c1832c82eb05d40bd876a891b016c103404581021434022421b885a086c20c4489868629ea243c7d505b20202242c2db083111fe0fd80fe88d30e0c64687d688cf0ebc20840f58b3a17140c2403181ea00c207dc0fb006104de09b803088cb119c018446388ca00c222fc45f006104ce0998030826b04d4018405380a600c2079c0f30061016602c8030828b05140184141828200c2230c469006103c6078803081cf039c01840e581ca00c2074c0e90061115e322849c85c31914170443f8c8a19da21cc645093101e63228078886319142e3402d8cbe00b2216c6570059106632d802c8823196401643fd8cba00b21fdc48d00590f8e335802c87ab14dc01643cb892600b216bc2d700590b5616a802c85b30b6401642db85b600b21e4c48f00590ec629c802c85a70b4c01643af8b7600b21cbc5b5005906160c2802c8727195401643818cd200b21aac665005907ae09d81ea866b180c2fe41138c2e044a133c4b504cd0c4630c839680db186403642f388b21c6a174c60d18f500ce208803282fb149c0be41dd8516077216ec42b05b90af61f183548563006c28f416782f2059a065c0cb0b71005629e8014855f0964274403d8b1600f212fc57d0ff9084e1098b4e844b006c6404217803628120fdc09b0725074e21e8798825b008441183f1065904ae10b8a6e81c7121c016409d802e0192033c6630059006615480390031005e48980e300c2027400b8977083e0b8c0fd84a70aaa04ac09682a5106e1e0c4db84d117aa074c36b831b070e0ac41748066825b107c01c84a7025612942aa822512be0adc096831b0d421ab45ea8903066a271c1c08310844b09a40aa8683025a0adc64d41fb80c2038c489809d05c61134303851303a60e1a0fbc4570abd074e01c82a503a621b45ea815512ba1f12071c91300c2027417180e30a2607ec1c340e3802e01840718031013a)))) (q (q (ReplayFast.packedGroup 6 0x2ee155806703e2119407f864303f615c407184be80db0a7c3e0402782b600ac017806d0706009c1e5813f003609641c480cf081e02ec0da413f804e056c09f802e804f00bc015815b00da0fc401080f700da009c1c483530035009e1a98383084e0a940f88027097a11341c740bb87a60a6c3c5402780360fc401081bf004e082c3dd406d80da0e2400d80bb027f0d4c1e540bb827e00841a980bb03ba201205dc2a5082a183c28d83e104da0c34188895104d606b45ea81c1082a146c152830d04d605bc18884db0bfe1ccc081859d121e17642eb8adb048608ec1db80ba827f274c1a9882d0f9603d620a83e10a360a941358cdf10a62f5418d82430052136440c84d5027e2542036c06d07961d5420a8353019f0a944a6845308b22fd4135816f0ea101b60bf806d004207c415281dd100a033c29080f5003507760f8828b07e5033e1528021082a146c30783e1065a20141868311138e09ac226816917aa033c0e0c81909aa04fe21d8604819f06b414584950b3a0ec42ec85d703ba08d41d981e1097e033c1c9877080db06fc152813f0036009c196806d0a12216424e406d804204fc00d8415081a15940e0806d0189108e1fd848482ff13bc07bc29f0f95009e0f8842b004d03d620a80f5062213e407b84b082b71d2c0bf87e10556019c23281f10c86056c36c43f5927a080a1e3c60f0c220d920bfc02f005605fc1c486a9003507060c284f882ff00bc1eb863104321d2c3ef863103e207046538439061a0f1c135817f061a0f1c1ff84590c750f5e354802e875f161455842d9875e0b620f6c067070607b425e859f08310bce215864680570bcc015874485e70fd417943cb80ca1d7a1a9c56d10c50bce015874a85b30b641fe402b805607c4179879900ce0aac23286430b0a1c140ad8ab085cb0cac1724221900a1084017830d089a0bac110854b0ade0d4a179c02f0056258c17941f5847e07d2179c1f10fc2019c23286430aca1b640718171097a28e421587d080570f2c0f8802f07ae0bcc21580270fce108a013c38907a6009c26183fb01c6118c004802b072e0ee20e9c1d30f05108e31888ef081b09ac0b7863d0c6e100622c862110410bce1eb83cb005e18c43c4830d08420bcc1e383ff0ad60d844778bb487ff0c3429084a087eb258c01743d7805e258c1e5c02f0f0a05c4406425f8702133412f4019855a006214dc29b09710b761448972852702f4239424d849a09741fd82dc821f043c487419d8706283a017c19d005e287c41f419d805e20fc0ce8625053e1f1410f8759005e20fc15280390f260084124c3e10c0a18e4229845902b209aa0cec7db02921f6c017883f0782087c3c94029854a00a417782b705722d6a017c02f0fb6005c01787db03721d64155806703e2119432185850e0a33640adc0e3097a021e25f842b08fd00be04387c5005e19bc41e867106aa1d64003879314921d64003879302c600e455e8141083e093c02582e3055a204c041824911c505362ae8708816b1c142464087805e19bc41e80390ce20d5459d862b058a255c47f8abd02c616a413b810b0546056c0f786d10d5a02d2017c75904121e4c043814d005e16143828cd915b20b8c31880390eb2092c3e28165083e0d0c1b582930c5606743ff436b82820f2420c81190597014c07f416588ba053c165414d80721e4c043802f0b0a1c1466c8827082a0f8456c84790aca1d6412587c5029a2cec0e28343028203640b2833305ea03ec21684190b3a04642eb8083093e0fe207dc3cb089211cc07d835182320bfa17acb3b082a0b8c2bf856901fe11b40298119083105963ff8549065a0ef417a414d84961f143c98087005e16143828cd915b211e42b2845d029e0364089842b097a11b439b80e282271524196809f065e038c2ce8c99097d021e52482a7014100be1fa875904121d640a0802f17ce0f5c171824b0f26292441e841f0a961f14043859d00fe0f5453c824f02261142043c7c50f2620f401c8563044e021c24a837506421524395832b06a20594413408785860dac42a402f883e2f9c3ac82e30072028404381210f8a05343c9807f10aa1674156802f0821021e28282a70e32098c003828d010e20e20f9c55708fa080410381f301e603c4029805901020bfc4e2837a87eb119432143d782da14421e8c59d00fe06121e6c12b098104262e08135028a11cc08443c5828a02021d5c15116d509861308118873704ec3e18080872b014c040436b855a10421a4c14906910d760a78673004d0d6e1fd841886af0f5c2f9425f8232097a183c42707f62772172c3d5069a12520a5c32f03da0cb208ac2d3051216fc0a5811484bf06141c0841083a30dcc23540dd85a60f8c18040db8eb60a242e080d7096a025a069c05901fd025e3ad828901a603fc04b85be80a31e64402883f0a7e036c3b7882d0c1e1d7c023841501ba10ac0f8805082cb2c5406a40dd8a7e037206dc799100a1d7c0e881ad0f9606ac0c58047149e02bc06d813b02c9036e00b87e102820a3406d41d1835a1f2c0d5818b0ebe011c21580170fc20a344598a4f015e034a076c75f0a4e201428d883f0a521e6428781a3105a105402386870f961844076842b03e20594028c0d500a21ca20d1c1a30419059630881d481bb011c34387cb002e03743f0828d1166247c42388a5179a) (q (ReplayFast.packedGroup 6 0x2842c782e3068a0714019874f02561d541f0809308da03ec1fc8129010a0f0c5de834f0129024e0e2842d08321674156809301622642054c027013200040178745073e031c2e685090cf20d5425b80d1016e113432080e708da129425383b30252003408c80530152076410340e7898a0d54216841909ce046402984a8816f0d54284839f098a031c2e686430aca1c142c2850b09b6086c18484b701a20d143a780fb0792051405b842f07be077a063c4b706aa163c23c85ad018e039c1fb805301e6046400640e7896e0434068409980020d54013802f0132092c01c81330142163c09f817d0f1204d44da834308c2039c5584135813202842c7835504961e0c0be841f0282190c2b281ed038a03ec1b584190f1e046417a83e101061154088844a8267000404c835504961e0c013841f05c600bc26282a70266163c0cd817d026a113409e842d08da15fc2b4413d883e13143c1858f03360b8c2ce82e90776135c341857f10da1b840498569027a0c9209ac35501320504321858503da03ec10d4133800202640a0835508f2155c274816d05fe04cc55840e785ca02ec1ea80e6826704641cb8cd1016b02d4281412b8792225402c410d83e60e5c0ed4105826a0f12052c119026a0292073c2d70eae10b2070c119026a0bf2068c2fb0606051408c40c786aa0b5423340b585ae04641298356814b0d5417e409982820a341aa82fd04c206ba047c8fb0379017e04c87d080030544000405987921cba019c41f061a0af45a0845507fd008e09980e701f100060ad80e1004e00043a5801b159206fc01187b706ca0fc423c864309120d0c0bf4023803609b423c8ac90c8612241cb818e8003009c017815b01c206fc3a580010f6e0d941f0817d0fa2011c0118032809b2ce423b8904804700bc0df83c7083e146c26286050c5e0444011803584d605bc5ea87511032115401a4023805e06fc1e384c50c0a0444145829900be054c0b7815f118a062c1848bf10ed601640114033851606b45f8817511ed000600084c50e9606fc1e3817d0fa2011c019826b02de1a3c02683e10222181434f862f0ac2271a026c41f0a3609ac0b7868f0dd22f5438184c503360c941dd8bab02561a7c2bf85690906110431782a08067131428d804d00660f84088860500bf09a406340338a36107c262819b0fa21d2c3eb8429006604a406a80af04ea0a5c40486050786023c54d8334809b13140b7819902be0a5413940338c2a131419a81110c0a18bc3a84001837e1d2c1e38033083e146c0be826b02de2f5434780010dd21b2c193804d033e084c0e282c1053a18bc40c404d8d121abc3478a4f04e6240c08689ff132604443a888190d3e00d61878b4080671d2c0df841f0a360f1c0be87d10a5e011c0198129006a017c0f282350a1a040402687d707c204440528377032e176c25180d0814b146c35383c3189a17742ce85b10ade0dfc388832113260e9a02fc1bf083e146c3a583c702fa1f440b4817b154e270c10687bd0fae15fc508805f0fd2065c31786a714e6161c0478afd189900d609481bf0a361d2c1e3817d0fa2062c0ea8a4f04e610a408282c1052e1f5c35383e10786023c08887e90bba15bc02f4033837e107c28d874b078e05f43e88615006a02940b4817b154e08343de87d70afe12b4019805f032e29ca01ac74b037e107c1e3817d0fa2011c11a850d020204cc01a8275149e0b0414b804d0fae0f844d087e90b91013621485e4806b107c3a583c70c2a05f43e880af01aa10a43eb83e10066044402f83a5032e1a6c34c83a314e6013401a8094814b107c0df83c70c2a14bc02385cd016a07940c58a4f04e602bc14b80a50fae0f84019896e814b10a4195835f014a03520bec41f0a360c3420e82bd02fa05bc5ea898d10321a4c13d415b82b6082a112c31f005d082e013820b005d026604c87d684171f84653827e83f7071443986a681c303840a8878483db1c141d740a5814a0f7a070c15101c1070615887c8831f10442168125045105fe1cb8411085a0b6c24b40e1804e00bc0bf81710a46107c01c89c302221d2c07087bd07de134c30280c710ee0a6440d818f083a0c3c31783610dc60c9c1d286b104da1f4439687d713422ce405940e18a46107c0b8841d0fa200e44888ae909c2137418783ed07d617fc26386830ea21b8435e832713261f5c060842906561014236844301c2129c2aa812e82ff05fc291841f02e21edc3de89c307de21dc01c84d30c0a154405180c682ff148c20f81710f6e1ef44e183ef061e107424987d100722ba426e868310da131c355805f12061f5c0c581910afe1dbc10784fd0fbd056e030802682a3005c013413d88de206206ec0530fdd01b6105878280cb01840e6402780ca009c03683e301ba1042036c065004e0f8c08c815104b60c0a032c609004e01b4146806480db1824013806d05120192036c291027a009c0a7802707c601b209ec0270c120bc409e8118827f00bc28d8224827b119416540f58756046206ec13d05f900ae144814f0055033e0a482fe81770f54208406d85fe0d6c239406787f61262015c0dd08e60fec06440278056009c032806d00ce07c423284230596121a036c02700ca01b4213846503d901b6017802b02b6009c155801b13a6019403680f5017610ac03381f108ca190c25e80e30ae1) (ReplayFast.packedGroup 6 0x85c3de89c303ae0fbc0888254808700443af801d002221242ab8035005e0024007814105120be440980530fde14944024035803a000412388890012004400e800f00022cec305862b127e245416288ff164616a4085814300850076004841f005e146c000824f0c56182c00e8aa71386095411e401d84d20004305802f0012107c28d824f17aa00d440c84c70c4e094459b4011844a0026008802f003a18c40048ade808700044ab89150d9e1c3a008c01103e2002400e8001048e12cc3f08465005e05c400085230c16058c02f8ae9016e2a9c07c8a6d01be023c021405f800200bc0b1862b0a46182c2b3817101522aec4e180f9077e037c2628043805e05c4000862b0a4621b43418a6d0d8e0a8c0d082c90e3e0c6a008c001005e069c1e54009805e00745008009079600440a4802f055619c42328139042e159453f8a39016a10ac25e844901f100261e58011005e007429181bf1092155c33980cf049605c4021844d05d60024050826706ba0f4c40284210ba9010e017801d0796004442481710002091c339824b111218ac0a485230c16045c402830d10ee028c07c886d127e137c06f86d1098e017a008c01d005e05c42918aa70292010c338846502721594382858515d22e64187875101fe03e421a81fd002203bc08e80ce8087000400e802f02e20f2c2918aa70292182c3158ab91576270c5368605098a023c3e582890b7e014c021822101fd023e47f82c5154a130200ec001011e007400082470fc2119401784b30f0a182c04a87b7079607c401083e1077e18ac55c80f901fe131c2648a6d01be014c15182ad0fa902560008247003a12cc3c28c1511fe1cdc48a80a9014e108420a87d1012a1f5a053c0010c16091c00e84b3058a09dc5528737157218ac017851b01562d0418780a6815700043058247003a12cc16282770e6e00bc28d843708b602ac13840a9805e159c2b780010c1618ac47f82c515721cdc55280a7866e1fa4412401d803a052405380030b1d029e1eb801d803a163c15585570ce61e6411b83ca803b052401780010b9a146c00e87990ce2119409c856503da299c06880c70152305439b811308da1aea00ec001005e146c0a483cb051a141c05382690039039e62a829305f103862ce83b881a3053c00382890f3219c42e040c7829e1e0c1a087ca81531e643388165015102de01785230002168c48881cf14c100fe120803e816b0b7c40140a983da190a050c001024a12bc17082310771023e0d3802e80bf07bc38740338812100a007c58f0002091c01780330f321e1423c866f001e155c3a2805f0f12140c20e839d0bee05a41ed405f80021e14337824b0f062cec3c7842900021e0c59d878f0c1600bc20f8785001e142426285ad089a19bc23c84610686075c558861b0a9607cc26b81690ea20c3c47e40338b1e0004123805f011e00cc0508889050e042402a875e806700bc186858f006615940548007111102a63f0836500aa2f9c205408f80be000412388ab0b1e023c05440b18c560002047c00101620a3400387cb0f7619bc0078339008e150404740b1800200bc3f087d10f6e0d9423c8055008e1504145847509e220ec0f4859d0a12062c13e878c80bf163c058805e806700bc2908032816300bc000897d083902ae13480aa80bf017c054c0a1000200bc0d4875e814301dc000405f80022cec12380a900be0a34050838d105a083440240a98002182c4ab8915058a2af40cc83cc814b08ac03c40998e1205343b7822f086102562ce864919821402042c0af14562e92041c66f0241009e068825b01c211ca000c027044a000203dc3d506e90006042875f005e009c000808501060e0409f814101161e6403d82d3009501ee000802f004e02140418381027e212420f803901161e640b88aa70f9621dc2d387bd047a0c3c04a856500f610d40518750812b05c4553803915d2071410a407b804e0004042841f005e020c1c0813f01161e643e581710f7a01d442485a70a4a20140a08095155601ec02d823505ee11cc018897b02361e9a04ac37307aa0b94235802d023e03e203dc001010a022c0a08aab00b600c41038c0107ee01ec077408b8282001c146847b0f960ab408c804106b1020e3af841f028208243cc81710496148c20e87cb100a022c3de80831092024e0c2855704bd020e29180b100eb0ab408c895f1322020c03a4085800202140df8093012a030c148409586aa034412d80a508e5024e0428093013200041aa824b0282009c0178523037e00041aa81710f7a02a41a18461012a02ec0588786812b000405483430c820252058c41108320bfc2ce846d046a11cc1b18b9702021a32054c3550c8603fc02981fd06a1026600080930142050401780850a4606fc1aa8027042e107c3de89c307de0c3c04c86410686118457b80950175026615a8643086a159436f84dc812700041aa824b028200bc0428523037e0b8c01384c50126070420f8171153a22fc2b283ed02da0254208841905fe1674236847305d20d8c253810103261a9a04ac00105ae04642398053036d024e0008355049605040df82e30b9a11e42ab888905fe0f4405a85ee810b0004013802f013202a4050813f0e8a19e41cf808508c20d0c050858f06aa0d1405d83d502fa0b5c216874f04461d5a042c74906aa190c2c287050aca))) (q (q (ReplayFast.packedGroup 6 0xb6c022407580b6005c3a5405b80b61d7a02fc3b10365016e000805905a6287c1f180bb01420f8c000807b019100fe0a4803e80b301dc04c805182920f2c021c3c1001900fe4e0855a8053287c3af4027811e04fc0214001803a0002012c5650265008e01a816e80170094049805a8003008c000803f004e014404d814d070e002c3e587e1100a1e64152823f12261cd421082ef005205ac15b82b90fee241c4c685db03ce1c2c2a6805e8017026c1c380750f0a1e0c3c488ef19be0db452a800a80a30164049838700a201d63c881cc80a3024c1c3833300721e143c188ef00a1009e01f8001004605241f1808b004e0a4403a80a100f6021c04f40a193820baa03ac3d5014601d204fc14907c601ec25e409b804a016a049c185071200d424d407b82920f8c1fd82cb08e604640674075869a01ea01fc00100ae000403a803f0f9501d60008023007229143cc814900ea24b44244075804618ac03a405d884e122c05f805d070901d601286730aae00d417f89bb0bdd015e0dc81cc807f087c3c140338ce60f4c2ab80350bed00364e0855b0e89000601180010066003402b803e80b706141c4814a80af015c02cc7cb053e1f8202bc05b070e026c0a381bf0072329c02c807504d60db452a815900ae2d94473897480eb10f43dd4059837e11c402c82570a19016e0c283890241015e66f800b9642149c39a83a705721c4434e855f0b62002a028ccdf12260db452a8b21009e0d8441086e30d5a05541938cd5120500fe02b800d804600cc1f182090066000401183e30136051c25b813d001a014408c80550146014c0ff81cb08be03fa019c03f0226008c04f800982920f02000c1bf00720ccc01980570002002465381bf00b62d9412487c080b706fc21e80598fae189412440578e921d7c21e874a809b0e0c1d0403f83721edc52287e08067008c0a48333037e0f04004403181ca049a011c01d0046005c6664023803a008c50f87ca804700fc01c8033143e1e640118805011621241de841f0a5a0b8c02687cf094a32ac02b83e1138e11bc185893f0d4e00c412081290a9a14aa02bc52d01f602841b483290dca120a026c08b10920ef420f852d089e115402c83e1127e015c026405988aa113c0458849077a107c296893f00ae06ec1f3804d806204a42a785510c0900c656181f70bad008e01c8799083e024c4248059105a1d7c076810b05c6050402d89c7009a0c2403a8023127e15a4236802d07aa0ec40188153024a1a0c02183670aca2b0a018c15d0642268405781f90062111c078815f08d60814058836f01ca11ca018c031024e0e5202dc75f089a008e0a080f901fe146402d8053023200b41ea83b100462aaa02cc10b02121c2407e812507aa062c52780af00b2057c00980118022010a011c023010103ee05083290dd21b8c361820f00c604ba050c9790d4e064411c852b043a09ca045c185004a0e0401a8314807f00cc04d803f0115026e1d881108117022c3af403f820a0f02019c01d05da00fc0508165013200fc0198151022604f425b828d0266026c0f1839906e60fd2019c429065600ca050c5650142057a04cc9cd0ebd014609e84b702da04ca01fc0fb0aca014401a845702b610d401a80990aca0b8c30580a10f9602dc402841f01da08243cc8057122a00fc0fd8615172103ee07d8165939a0d1a04dc139013503ee028837d06e203ec04d81518c1605940a889cd0f961e64402841f12ae015c1628737127e18ac0c68277104905960128165013f027c3e541658aae29640b7409b822612dc146809a81f710a40858709065603f42a2822f017e10c455180fb0101026e09980cd0639014602889c10ebd0146028809b0aca056e05083468137014401a8565013210cc04d80a18c3e290204cc10b0131026e14087ca80a3056c1be81650522059c219816908ae026c23982fb0b2e0b8411680a100a1026e248809b080d05a6012855702de05a452b875e82df029c0b6c399040d059e085870901fa08bc0858709065603f421887f5044e155c100416586fa04f425b8133040e08041cc893d01f905460a8884882c71e0c14f8784822306ac088407b891e042c03d415f80aa028c555415d86622d0c197415b83121d22017c02f003505365cd814d0b1d054652287c8829b2e6c0e1405184620dd2000c1a3000100260048050825b04b4000414582ee00020a1c167000104fe0c08000827b19f4000413982ba000209ac00905cd04ce19d800082570aec000403d807a0002094c009057d04960bc8000802b005400041218ae6000208fc00907150476004867e82371a1c00041138a620002088c7af000104364118000821713fc00041098dce000207ec54700010096012800081f703f400040f380122042077c2af0001031e26780008187132c00040b7875a0002058c319000102ae2558000815300242ba40a78bc20002051c417000102862718000812b14ec000408f862e0002041c00902e5017e004857880ab0f74000404389ca000201ac58b000100be29e8000803b181c000401186260002007c53f0001002626880018022000412380350fc200741c384790c1600bc004841f001e148c0b880550c861ef44e1848903ae0fbc2a5830f0ea202c455d4035806a010c02f80830185017e000862b0c1600bc004841f002200740078523048e) (ReplayFast.packedGroup 6 0x1894079403b800e109c0ce401f802a00243d082a513c6000c1c3800b0e1a0c141bd836f06f2029c04a824500372534046845910da09944cb4015800e000c00083870012002c009826d0c1a086425980150ed6329c0a981430276007c1c4843905e601bc3e8846900361f5c01bca13064600be08789a0803f00040038003070e18344ce861f1216114c22c8471023e02a412e8b450c96154c05e82ad08da049c06f82a0802b001c0f880d28017001c0178259018e0a2c00a80cd0609002600e8003000218340058013003e00dc00c87cb0d661f4c004401980060e1c1c4803507a200ec00c4037802600dc0368024806f000c1c38389006a1e143db803707a200ee1e980950bd9007e00981b900060004003828f0f0a1edc00f8c5103e2279200cc00300020e1c1c48018806f000c000838707121e143db801993620062013c035012a009a015c001000600ac3c2401f800e000c000842708561e143db87d118d21f5a009c00300c9002e0018387006a00bc09e8259018e00dc00f8305067e03bc2f88389007600f40058012807b00041cc831d04060dcc052403b8002001c1b8837d063a01e40238144803f001c000813d0076007c1c881e4806f000c00b80338fc2329c108402b81b21eda014c0010f820c8c079400d8006329a003c001001a027403083cb11ba18340038a5506da0b1c004c00912e9008e000826b05662082004c3e91975001e001800d013a01841e588dd070e001c0da894d08b200243a2808d104218843098636801309640114007800e0e2401a83d3001202542f6845f08c60e5c1a24011872e03aa006c0030e9500261c48035012a0f4c095813707f60972003c0770007001c004800d00060f8c01540038002001c0068009000601bc0088033007a00a401b403d802200743e5403787c6000c00e800f800220140918799105a16740ca800e8067001c004800d07c60a3407a828d029e0f8c25b830080530e0c03540258b1e0aac3cc4011800e00340048011029e0b8c01282d708e611c2012c0010a1e053c1f180cf046a11cc1fd83fd0b3a176c1d989c1097d006e213830707350066000819500fe16741fe80e307060fec01e80191006003c415401987720f641e780810032003c1668c8a80330b345be4011829e0b8c444801102322704165401180020f8c1a480cf0b1e11cc033807e801f000430682730b5e0ab4301828307f9003600380508013001c004800f0022000400685a3037e1834001806f003a201409182890c5600dc325813508da01a2006c01d109200042ab8673003a053c30680190f960b74315800c8033071c0004011843e0022007c00707960024003803e801b00d433982ad05a2204c32683d901c100260038011001200040a7801d0032003c000850f0b461834001861f001a1e2420d832314a22b9c279826f0f060a2442f4019803a006c3cc80010006006c3c48323083616e4306861f055225d41f280f2802300040038011001200643c78c150b21003e068800e8033000400e8427029e006406887990f9611ec156833c803317340a7800305c611c412d805d08e5003600081a508f50026003801d02920024006879880130074004875e8023163c2ab80070ce60aac00d80cf00321e62003c01d0022001c01482d302820a240734011803a001c0148011000212dc09e828d028211ec08c804100a6078427d81fe800f007400080070b46173422b8029143e08241258122800f00040148003004a0a244e68805109202dc0d8882d0002155c144800702820be440982cf05a2014c1fb8161018602ac4aa837a804b0094008ca1f0f320044000401b800600cc00d40138156004a019c263004704f400d802f00450096017828d0036098c0008035027a080427d81e2801f30543e54003803a00cc001800f02721e64012800107c6092c00840258002003c09c87990a2e000c012884902920b0c3e58a95055a012a019c00f0006087c00080330b1e10ac0a482e3027211c44e08473013e30543c18289017a035a019c9c1022d003e3af8003001d009604a8032801f05240214003800200a409c800f0005004606c87ca801f00a40a082890496003c22b82d301cd003e14481410aae0be406e88128007287c001400b827a003c02a801080071f2c06c8798800300740268001004a0114001826d00ca002c1c381cd054a015c0768799047e07d4177816b15ca041c62d86830d7e1b1c098806301122c0202bc2a5164229541b682a500fa0a9427a83a904d61b1435b808302ae18940818a24809b000401280450006015a022c12d008e046a001c025000604540004003808a00940a080010512182c00185bf01b6096c06082f90c560cb415682790769000e01280010512000c2df807300e202143ee824b00a6096c22b80c3006a1e8405680e9012e07441fb4045804a000408a810b004a05040008289008a16fc0398071046620b40f5862b03050116012814100020b8c238825b0b7d000e01281410002000c22b824a804b016c3af80590002011403a800b070e00943a28cbd00f900960da875f0e9e002c1c38527037e04341908cbd06da2c8452a83610d2e289c1f68309004a18f2022c05b0ebe0164000810b00be01d40058147070e01143a287910e8a08642ad40458216017c01c81ad021a01341908755142e2684057813d050a)) (q (ReplayFast.packedGroup 5 0x1c00482a5000a003401c8415002e08fc57281f511ca02340838c5b0d061afc35581310122022400085db039202cc00989a0800f002415280050072000c1f0800b0f320db452a80151975000e0028009001a002c1528b03002e000c2268007047e2b940fa88e5055a041c03e882d18b60e0c35f802d0262167451b400792ea1e62001c009002e001c00282a51606000c572807d105a00641c184bb18ae2e9401d80110696003a001c009002e0014006803900160a9458187990f1e0db45908023064200ec0018162800f07c4003400192e2000200cc427000d00561638000802713ac000401181aa001a007c06f0001003628780008017001c0008009001606fc00b800d053e244c3e5811d03ba05540c380c4801b00040038009054a0014287860d07e2005c0f88b0306da29545908821058e008c135815506460ba401e85a50856011c027894b01a9002e00080070012001430682a500161644416891306da295459083610d5a21b40aa89028017001c010800901ee001c0008009054a0014287860d1606005c1c1842706da2c8401183210805002600e8003039a007400180050fc20024006800b0002000c003850f0c1a2c841b68a5503e2008c1d3847106421c042868101060e12043eb8a1315b61f44057842b008e0352005c003001200143f082190b9a10fc00380010c3e168c28781f108e208d455485950bb500260018ccc800b00740018001001e09b40058017001200141c3860d03720e24013801100de00ec1528013005e1e62009c00300020a941c3802700de00ec002838900221f4c00d8024801f000c000800b002e0024002838703720e24013806f0022004c00a800f0f95005600180010012002c00b81b9070e009c0378013000a0e2400882a50b72183452a81d300321eec2108029011a10044a64013800e109c6644011818e0cfc077400b8006002410c87e10016004c00680150002000c00380b9070e00ac1c480270fa211a40f8801105b2007c25f402b8002000c00383870c1a187c485899d14aa07c408f8471168a192c12e82ad08da00c200ac02b0017000c3f0800b000600541c3401f87b20f3c0248080802b001c12c81f108e1002e0018032801300740018001070e0024005826d0c1a004c00a801f02a606e4013806f004a00ec01f80b5105a108401b4027800e0e2401a824d0255007e0018001002a0e1c004800b002609b4306801f004e01bc0dc803b054a009401f802f816a20b421083e1064602340178412807f000415287d3003700f4210801a807b000430687fb07c232ea012c00700020a94037803b0196183401287890f1e1084191894d08a6) (ReplayFast.packedGroup 0 0x1d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  intro h3 h10 h22 h26 h28 h29 h33 h42 h58 h60 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u42 (R u26 (R u10 Z450 10) 26) 42)
  have u12 := (R u42 (R u26 (R u10 Z456 10) 26) 42)
  have u14 := (R u42 (R u26 (R u10 Z459 10) 26) 42)
  have u2 := (R u42 (R u26 (R u10 Z460 10) 26) 42)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z4109,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,(R Z1124 u94 94),Z2214,(R u57 Z2924 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1391 u89 89) u123 123),Z2406,Z3318⟩,⟨Z705,Z1657,(R Z2645 u123 123),Z3752⟩,⟨Z909,(R u37 Z1906 37),Z2784,(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4130,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1161 71),(R u60 (R u42 Z2237 42) 60),(R u57 Z3110 57)⟩,⟨(R u71 Z367 71),(R (R u29 (R Z1472 u25 25) 29) u157 157),Z2439,Z3385⟩,⟨(R u71 Z748 71),Z1765,(R u60 Z2661 60),(R Z3896 u12 12)⟩,⟨(R Z943 u3 3),Z1958,Z2808,(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z184,Z4157,Z184,Z184⟩,Z1201,(R u37 Z2291 37),(R u122 Z3201 122)⟩,⟨Z529,(R u29 Z1564 29),Z2486,Z3472⟩,⟨Z796,(R Z1843 u164 164),Z2692,Z3938⟩,⟨Z971,Z2030,Z2850,Z4042⟩⟩,⟨⟨(R u7 Z304 7),Z1225,Z2365,Z3292⟩,⟨(R u29 Z615 29),(R Z1605 u93 93),(R (R Z2567 u58 58) u178 178),Z3644⟩,⟨(R u65 Z840 65),(R u37 Z1873 37),(R u101 Z2742 101),(R Z3959 u12 12)⟩,⟨Z1017,(R u57 (R u42 Z2067 42) 57),Z2889,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,(R (R Z2220 u105 105) u123 123),(R (R u122 (R (R Z2998 u90 90) u106 106) 122) u124 124)⟩,⟨(R u7 Z339 7),Z1426,Z2414,Z3323⟩,⟨(R u7 Z714 7),Z1712,(R u60 Z2649 60),Z3757⟩,⟨(R Z916 u90 90),(R u37 Z1911 37),Z2791,Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4142,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1169 71),Z2258,(R u57 Z3117 57)⟩,⟨Z386,(R u29 (R u26 Z1507 26) 29),(R (R Z2459 u64 64) u176 176),Z3422⟩,⟨Z758,(R (R Z1791 u3 3) u33 33),(R u60 Z2665 60),Z3906⟩,⟨Z948,(R u37 (R u7 Z1974 7) 37),Z2817,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z188,Z4163,Z188,Z188⟩,Z1209,(R u101 Z2317 101),Z3231⟩,⟨Z540,(R u29 Z1569 29),(R u57 Z2497 57),Z3501⟩,⟨Z800,Z1849,(R Z2699 u124 124),(R Z3943 u12 12)⟩,⟨(R (R Z995 u28 28) u148 148),Z2035,Z2857,Z4046⟩⟩,⟨⟨(R u7 Z315 7),(R u26 (R u10 Z1305 10) 26),Z2375,Z3299⟩,⟨Z632,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2606,Z3651⟩,⟨Z864,(R u37 Z1885 37),Z2755,(R Z3965 u14 14)⟩,⟨Z1021,(R u42 (R u10 Z2124 10) 42),Z2903,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4120,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1139 7),(R u42 Z2224 42),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z343 7),(R (R Z1444 u90 90) u124 124),Z2421,Z3328⟩,⟨(R u7 Z725 7),(R (R Z1735 u2 2) u33 33),Z2653,Z3820⟩,⟨Z922,(R u101 Z1934 101),Z2795,Z3992⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),Z4147,(R (R (R Z162 u2 2) u3 3) u12 12),(R (R (R Z162 u2 2) u3 3) u12 12)⟩,(R u71 Z1175 71),(R (R Z2273 u106 106) u124 124),Z3158⟩,⟨Z512,(R u29 Z1555 29),Z2466,Z3430⟩,⟨(R (R Z780 u12 12) u14 14),Z1817,Z2676,Z3919⟩,⟨Z958,(R u101 (R u71 Z2000 71) 101),Z2832,(R Z4013 u22 22)⟩⟩,⟨⟨Z285,Z1215,Z2332,(R (R Z3235 u64 64) u191 191)⟩,⟨Z590,Z1585,Z2541,Z3521⟩,⟨Z804,Z1854,(R u37 Z2708 37),(R Z3949 u12 12)⟩,⟨Z1000,Z2053,Z2863,Z4067⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1362 u25 25) u28 28) u155 155),Z2385,Z3306⟩,⟨Z687,Z1638,(R Z2618 u179 179),Z3666⟩,⟨(R u26 Z879 26),(R u101 Z1891 101),Z2767,(R Z3970 u14 14)⟩,⟨Z1050,Z2170,Z2908,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4124,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1146 7),(R u60 Z2229 60),(R u57 Z3013 57)⟩,⟨(R u71 Z362 71),(R u29 Z1456 29),Z2432,Z3359⟩,⟨(R u71 Z740 71),Z1757,Z2657,Z3825⟩,⟨Z932,(R u101 Z1938 101),Z2799,Z3997⟩⟩,⟨⟨⟨Z180,Z4152,Z180,Z180⟩,Z1189,(R u37 Z2281 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z522,Z1559,Z2482,Z3449⟩,⟨Z790,(R Z1839 u164 164),Z2683,Z3928⟩,⟨Z967,Z2025,Z2839,Z4037⟩⟩,⟨⟨Z290,Z1221,(R u42 Z2346 42),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z596 u74 74),Z1597,Z2560,Z3551⟩,⟨(R u1 Z821 1),Z1866,(R u37 Z2716 37),(R Z3954 u12 12)⟩,⟨Z1010,Z2057,(R (R Z2881 u64 64) u184 184),Z4072⟩⟩,⟨⟨(R u71 Z328 71),Z1384,Z2392,(R Z3313 u124 124)⟩,⟨(R (R Z701 u74 74) u94 94),(R Z1653 u94 94),(R (R Z2641 u113 113) u123 123),Z3690⟩,⟨Z897,(R u101 Z1898 101),(R Z2778 u22 22),(R Z3975 u14 14)⟩,⟨(R (R Z1075 u69 69) u93 93),(R Z2193 u171 171),(R u57 Z2919 57),Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4110,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1125,(R (R Z2217 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨Z334,(R Z1392 u123 123),Z2408,Z3319⟩,⟨(R u7 Z707 7),(R Z1658 u94 94),(R (R Z2646 u113 113) u123 123),Z3753⟩,⟨(R Z912 u90 90),(R u37 Z1907 37),Z2786,Z3982⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4131,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u71 Z1163 71),(R u60 Z2240 60),(R u57 Z3111 57)⟩,⟨(R u71 Z368 71),(R (R u29 (R Z1473 u25 25) 29) u157 157),Z2444,Z3386⟩,⟨(R u71 Z749 71),Z1773,(R u60 Z2662 60),(R Z3898 u14 14)⟩,⟨Z944,(R u37 (R u7 Z1962 7) 37),Z2811,(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z185,Z4158,Z185,Z185⟩,Z1202,(R Z2299 u173 173),(R (R Z3208 u94 94) u125 125)⟩,⟨Z531,(R u29 Z1565 29),Z2487,Z3475⟩,⟨Z797,(R Z1844 u164 164),(R Z2694 u124 124),(R (R Z3939 u12 12) u14 14)⟩,⟨Z973,Z2031,Z2853,Z4043⟩⟩,⟨⟨(R u7 Z305 7),Z1226,Z2369,Z3293⟩,⟨(R (R (R Z621 u5 5) u9 9) u14 14),Z1606,(R u122 Z2582 122),Z3645⟩,⟨(R u65 Z843 65),(R u37 Z1875 37),(R (R Z2748 u113 113) u125 125),(R Z3960 u14 14)⟩,⟨Z1018,(R u57 (R u42 Z2070 42) 57),Z2890,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1132 7),(R Z2221 u123 123),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z340 7),Z1428,Z2415,Z3324⟩,⟨(R u7 Z716 7),(R u42 Z1723 42),Z2650,Z3810⟩,⟨Z917,(R u37 Z1913 37),Z2792,Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4143,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1171 71),Z2267,(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u65 Z424 65),(R u26 Z1513 26),(R (R Z2460 u64 64) u176 176),Z3424⟩,⟨Z768,Z1799,Z2666,Z3910⟩,⟨Z950,(R u101 (R u71 Z1988 71) 101),Z2824,(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z190,Z4164,Z190,Z190⟩,Z1210,(R (R Z2325 u105 105) u125 125),(R (R Z3232 u64 64) u191 191)⟩,⟨Z577,Z1571,(R u57 Z2499 57),Z3505⟩,⟨Z801,Z1851,Z2700,(R Z3945 u12 12)⟩,⟨(R (R Z996 u28 28) u148 148),Z2048,Z2858,Z4048⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154),(R Z2376 u106 106),Z3300⟩,⟨Z638,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2613,Z3661⟩,⟨(R u26 Z866 26),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2758,(R Z3967 u14 14)⟩,⟨Z1022,(R u42 (R u10 Z2126 10) 42),Z2904,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4121,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1141 7),(R u42 Z2225 42),(R u57 Z3010 57)⟩,⟨(R u7 Z344 7),(R (R Z1446 u90 90) u124 124),Z2424,Z3351⟩,⟨(R Z728 u143 143),Z1750,Z2654,Z3821⟩,⟨Z924,(R u101 Z1935 101),Z2796,Z3993⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),Z4148,(R (R (R Z163 u2 2) u3 3) u12 12),(R (R (R Z163 u2 2) u3 3) u12 12)⟩,Z1177,(R (R Z2275 u106 106) u124 124),Z3166⟩,⟨(R (R (R Z514 u3 3) u9 9) u12 12),(R u29 Z1556 29),Z2472,Z3443⟩,⟨Z785,Z1818,Z2677,Z3920⟩,⟨Z961,Z2011,Z2833,(R Z4015 u22 22)⟩⟩,⟨⟨Z287,Z1217,(R u42 Z2335 42),(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z593 u74 74),Z1586,Z2547,Z3524⟩,⟨Z811,Z1858,(R u37 Z2710 37),(R Z3950 u12 12)⟩,⟨Z1002,Z2054,Z2869,Z4068⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1363 u25 25) u28 28) u155 155),Z2386,Z3310⟩,⟨Z693,Z1641,(R Z2619 u179 179),Z3668⟩,⟨(R (R Z887 u2 2) u22 22),(R u101 Z1892 101),Z2770,(R Z3972 u14 14)⟩,⟨Z1053,Z2185,Z2909,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4125,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1148 7),(R u60 Z2231 60),(R u57 Z3014 57)⟩,⟨(R u71 Z364 71),(R (R u29 (R Z1468 u25 25) 29) u157 157),Z2434,Z3380⟩,⟨(R u71 Z742 71),(R Z1759 u106 106),(R u60 Z2658 60),Z3854⟩,⟨Z935,(R u101 Z1939 101),Z2802,Z3998⟩⟩,⟨⟨⟨Z181,Z4153,Z181,Z181⟩,Z1191,(R u37 Z2284 37),(R (R Z3183 u58 58) u190 190)⟩,⟨Z523,Z1560,Z2483,Z3469⟩,⟨Z791,(R Z1840 u164 164),Z2685,Z3930⟩,⟨Z968,Z2026,Z2841,Z4038⟩⟩,⟨⟨Z293,Z1222,(R Z2353 u14 14),(R (R Z3260 u123 123) u125 125)⟩,⟨Z597,Z1598,(R (R Z2562 u58 58) u178 178),Z3613⟩,⟨(R u1 Z823 1),Z1867,(R u37 Z2719 37),(R Z3955 u12 12)⟩,⟨Z1011,Z2059,(R (R Z2884 u64 64) u184 184),Z4073⟩⟩,⟨⟨(R u71 Z330 71),(R Z1388 u89 89),Z2394,(R Z3315 u124 124)⟩,⟨(R Z702 u94 94),(R Z1654 u94 94),(R (R Z2642 u113 113) u123 123),Z3691⟩,⟨Z902,(R u101 Z1899 101),Z2780,(R Z3976 u14 14)⟩,⟨Z1114,(R Z2194 u171 171),(R u57 Z2920 57),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1126 u94 94),(R Z2218 u105 105),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185)⟩,⟨(R u7 Z336 7),(R (R Z1393 u89 89) u123 123),Z2409,Z3321⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1692 65) 101),Z2647,Z3754⟩,⟨(R Z914 u90 90),(R u37 Z1908 37),Z2788,Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4140,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1165 71),Z2254,(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u71 Z369 71),(R u29 (R u26 Z1501 26) 29),(R (R Z2456 u64 64) u176 176),Z3388⟩,⟨(R u71 Z751 71),(R (R Z1787 u3 3) u33 33),Z2663,Z3900⟩,⟨Z945,(R u37 (R u7 Z1971 7) 37),Z2813,(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z186,Z4160,Z186,Z186⟩,(R Z1203 u22 22),(R u101 Z2304 101),Z3211⟩,⟨Z535,(R u29 Z1566 29),(R u57 Z2490 57),Z3488⟩,⟨Z798,Z1845,(R Z2695 u124 124),(R Z3940 u12 12)⟩,⟨(R (R Z992 u28 28) u148 148),Z2033,Z2855,Z4044⟩⟩,⟨⟨(R u7 Z306 7),Z1227,Z2370,Z3294⟩,⟨Z626,Z1609,(R Z2590 u113 113),Z3647⟩,⟨(R u65 Z849 65),(R u37 Z1879 37),Z2753,(R (R Z3961 u14 14) u22 22)⟩,⟨Z1019,(R u57 Z2076 57),Z2894,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1135 7),(R (R Z2222 u105 105) u123 123),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z341 7),Z1437,Z2418,Z3325⟩,⟨(R u7 Z722 7),(R u42 Z1726 42),Z2651,Z3811⟩,⟨Z919,(R u101 Z1932 101),Z2793,Z3989⟩⟩,⟨⟨⟨Z141,Z4145,Z141,Z141⟩,(R u71 Z1172 71),(R (R Z2270 u106 106) u124 124),(R u57 (R u29 Z3123 29) 57)⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1553,(R (R Z2461 u64 64) u176 176),Z3425⟩,⟨Z778,Z1813,(R u60 Z2667 60),Z3914⟩,⟨Z952,(R u101 (R u71 Z1997 71) 101),Z2829,(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u14 14) u22 22),Z4167,(R (R (R (R Z272 u2 2) u5 5) u14 14) u22 22),(R (R (R (R Z272 u2 2) u5 5) u14 14) u22 22)⟩,Z1212,Z2329,(R (R Z3233 u64 64) u191 191)⟩,⟨Z579,Z1572,(R u57 Z2503 57),Z3506⟩,⟨Z802,Z1852,(R u37 Z2703 37),(R Z3947 u12 12)⟩,⟨Z997,Z2049,Z2859,Z4049⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1341,Z2382,Z3304⟩,⟨(R (R Z649 u69 69) u93 93),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2615 u179 179),Z3663⟩,⟨Z868,(R u101 Z1889 101),Z2764,(R Z3968 u14 14)⟩,⟨Z1023,(R u42 (R u10 Z2135 10) 42),Z2906,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4122,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1143 7),(R u60 (R u42 Z2226 42) 60),(R u57 Z3011 57)⟩,⟨(R Z360 u136 136),(R u29 Z1449 29),Z2427,Z3352⟩,⟨(R u71 Z736 71),Z1751,(R u60 Z2655 60),Z3823⟩,⟨Z926,(R u101 Z1936 101),Z2797,Z3994⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u12 12),Z4149,(R (R (R Z165 u2 2) u3 3) u12 12),(R (R (R Z165 u2 2) u3 3) u12 12)⟩,Z1182,Z2276,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z515 u3 3) u9 9) u12 12),(R u29 Z1557 29),Z2473,Z3445⟩,⟨Z787,Z1819,Z2679,Z3924⟩,⟨Z964,Z2022,Z2834,(R Z4016 u22 22)⟩⟩,⟨⟨Z288,Z1219,(R u42 Z2340 42),Z3257⟩,⟨(R Z594 u74 74),Z1588,Z2548,Z3545⟩,⟨(R u1 Z814 1),Z1861,(R u37 Z2712 37),(R Z3952 u12 12)⟩,⟨Z1004,Z2055,Z2875,Z4069⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z1364 u25 25) u28 28) u155 155),Z2388,(R Z3311 u124 124)⟩,⟨(R (R Z699 u74 74) u94 94),Z1642,(R Z2620 u179 179),Z3670⟩,⟨Z891,(R u101 Z1895 101),(R Z2776 u22 22),(R Z3973 u14 14)⟩,⟨Z1056,Z2188,Z2910,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4128,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1149 7),(R u42 Z2234 42),(R u57 Z3015 57)⟩,⟨(R u71 Z365 71),(R (R u29 (R Z1469 u25 25) 29) u157 157),Z2435,Z3382⟩,⟨(R u71 Z745 71),(R Z1760 u106 106),Z2659,Z3866⟩,⟨(R Z938 u3 3),(R u101 Z1940 101),Z2806,(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z182,Z4154,Z182,Z182⟩,Z1199,(R u37 Z2285 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z525,Z1562,Z2484,Z3470⟩,⟨Z794,(R Z1841 u164 164),Z2686,Z3932⟩,⟨Z969,Z2028,Z2843,Z4039⟩⟩,⟨⟨(R Z295 u69 69),Z1223,Z2358,(R Z3262 u123 123)⟩,⟨(R Z598 u74 74),(R Z1600 u93 93),(R (R Z2563 u58 58) u178 178),Z3632⟩,⟨(R u1 Z827 1),Z1868,(R u101 Z2729 101),(R Z3956 u12 12)⟩,⟨Z1015,Z2060,(R (R Z2885 u64 64) u184 184),Z4074⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1389 u89 89) u123 123),Z2401,(R Z3316 u124 124)⟩,⟨(R (R Z703 u74 74) u94 94),(R Z1655 u94 94),(R Z2643 u113 113),Z3696⟩,⟨Z903,(R u101 Z1901 101),Z2781,(R Z3978 u14 14)⟩,⟨Z1118,(R Z2195 u171 171),(R u57 Z2921 57),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4113,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1128 u94 94),(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u7 Z338 7),Z1425,Z2411,Z3322⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1698 65) 101),Z2648,Z3756⟩,⟨(R Z915 u90 90),(R u37 Z1910 37),Z2790,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4141,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),Z2256,(R u57 Z3116 57)⟩,⟨(R u71 Z370 71),(R u29 Z1504 29),(R (R Z2458 u64 64) u176 176),Z3390⟩,⟨Z754,(R (R Z1788 u3 3) u33 33),(R u60 Z2664 60),(R Z3902 u22 22)⟩,⟨Z947,(R u37 (R u7 Z1973 7) 37),Z2815,(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z187,Z4161,Z187,Z187⟩,(R Z1205 u22 22),(R u101 Z2311 101),Z3226⟩,⟨Z538,(R u29 Z1568 29),(R u57 Z2493 57),Z3500⟩,⟨Z799,Z1848,(R Z2697 u124 124),(R (R Z3941 u12 12) u22 22)⟩,⟨(R (R Z994 u28 28) u148 148),Z2034,Z2856,Z4045⟩⟩,⟨⟨(R u7 Z314 7),Z1228,Z2371,Z3298⟩,⟨Z629,Z1614,Z2594,Z3649⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1880 37),Z2754,(R Z3963 u14 14)⟩,⟨Z1020,(R u42 Z2122 42),Z2895,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4119,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1137 7),Z2223,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z342 7),(R (R Z1442 u90 90) u124 124),Z2420,Z3327⟩,⟨(R u7 Z723 7),(R u42 Z1729 42),(R u60 Z2652 60),Z3816⟩,⟨Z921,(R u101 Z1933 101),Z2794,Z3991⟩⟩,⟨⟨⟨Z160,Z4146,Z160,Z160⟩,(R u71 Z1174 71),(R (R Z2272 u106 106) u124 124),(R u57 (R u29 Z3124 29) 57)⟩,⟨Z493,(R u29 Z1554 29),Z2463,Z3427⟩,⟨(R (R Z779 u12 12) u14 14),Z1814,Z2674,Z3916⟩,⟨Z954,(R u101 (R u71 Z1999 71) 101),Z2830,(R Z4012 u22 22)⟩⟩,⟨⟨Z284,Z1213,(R u42 Z2330 42),(R (R Z3234 u64 64) u191 191)⟩,⟨Z581,Z1584,(R u57 Z2506 57),Z3519⟩,⟨Z803,Z1853,(R u37 Z2706 37),(R Z3948 u12 12)⟩,⟨Z999,Z2051,Z2862,Z4066⟩⟩,⟨⟨(R u71 Z319 71),Z1358,Z2383,Z3305⟩,⟨(R (R Z651 u69 69) u93 93),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2616 u179 179),Z3665⟩,⟨(R u26 Z873 26),(R u101 Z1890 101),Z2765,(R Z3969 u14 14)⟩,⟨(R (R Z1046 u5 5) u22 22),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2907,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4123,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1145 7),Z2228,(R u57 Z3012 57)⟩,⟨(R u71 Z361 71),(R u29 Z1451 29),Z2430,Z3353⟩,⟨(R u71 Z739 71),Z1754,(R u60 Z2656 60),Z3824⟩,⟨Z928,(R u101 Z1937 101),Z2798,Z3995⟩⟩,⟨⟨⟨Z179,Z4151,Z179,Z179⟩,Z1187,(R u37 Z2278 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z520,Z1558,Z2478,Z3446⟩,⟨Z788,Z1825,Z2680,Z3926⟩,⟨Z966,Z2023,Z2837,Z4035⟩⟩,⟨⟨Z289,Z1220,(R u42 Z2341 42),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z595 u74 74),Z1589,Z2551,Z3547⟩,⟨(R u1 Z817 1),Z1865,(R u37 Z2714 37),(R Z3953 u12 12)⟩,⟨Z1008,Z2056,(R (R Z2880 u64 64) u184 184),Z4071⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z1365 u25 25) u28 28) u155 155),Z2389,(R Z3312 u124 124)⟩,⟨(R Z700 u74 74),Z1650,Z2639,Z3689⟩,⟨Z894,(R u101 Z1896 101),(R Z2777 u22 22),(R Z3974 u14 14)⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z2191 u171 171),Z2911,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4129,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1158 71),(R u60 (R u42 Z2235 42) 60),(R u57 Z3106 57)⟩,⟨(R u71 Z366 71),(R (R u29 (R Z1470 u25 25) 29) u157 157),Z2437,Z3384⟩,⟨(R u71 Z746 71),(R Z1763 u106 106),Z2660,Z3868⟩,⟨(R Z940 u3 3),(R u101 Z1941 101),Z2807,(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z183,Z4156,Z183,Z183⟩,Z1200,(R u37 Z2290 37),Z3198⟩,⟨Z526,Z1563,Z2485,Z3471⟩,⟨Z795,(R Z1842 u164 164),Z2689,Z3936⟩,⟨Z970,Z2029,Z2847,Z4040⟩⟩,⟨⟨(R Z296 u69 69),Z1224,Z2359,(R (R Z3263 u123 123) u125 125)⟩,⟨Z599,(R Z1603 u93 93),(R (R Z2565 u58 58) u178 178),Z3633⟩,⟨(R (R Z833 u25 25) u145 145),Z1869,(R u101 Z2736 101),(R Z3958 u12 12)⟩,⟨Z1016,Z2061,Z2886,Z4075⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1390 u89 89) u123 123),Z2404,Z3317⟩,⟨(R (R Z704 u74 74) u94 94),(R Z1656 u94 94),(R (R Z2644 u113 113) u123 123),Z3746⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),Z2783,(R Z3979 u14 14)⟩,⟨(R Z1123 u94 94),Z2201,(R u57 Z2923 57),Z4108⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
