import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 102265050841116) (lf 548869) (lf 548869)) (lf 95119098552453) (lf 7315496973) (lf 7986798647)) (node (node (lf 9961593105864873607174) (lf 12483166266) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739125901) (lf 5973385241) (lf 3244303)) (node (node (lf 10256632915856606773254) (lf 16913465468) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1499191) (lf 53332690051105) (lf 3473729)) (node (lf 86441664369572614550798358) (lf 864796144299262110) (lf 7315742819) (lf 3473789))) (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 127004935774371) (lf 1712335) (lf 16846250171)) (node (node (lf 5436088337) (lf 1695939) (lf 5436088337) (lf 5436088337)) (lf 11879702695) (lf 14967087323) (lf 3244315)) (node (lf 84628054252196339615170568) (lf 3825655833) (lf 15504023779) (lf 3260747)) (node (lf 53330676293663) (lf 1597507) (lf 139104127590605) (lf 1409031))) (node (node (node (lf 188423) (lf 1597612) (lf 188423) (lf 188423)) (lf 57727112224777) (lf 1745107) (lf 7986864191)) (node (node (lf 14161207443) (lf 14228774996) (lf 14161207443) (lf 14161207443)) (lf 62125695639569) (lf 53332555767837) (lf 3424553)) (node (lf 102815008792731) (lf 138001260044443) (lf 1062977070777794724) (lf 3473761)) (node (lf 123708011454623) (lf 1026937276964839618) (lf 131407411994799) (lf 15033171975))) (node (node (node (lf 92918464454789) (lf 116560447045686) (lf 92918464454789) (lf 92918464454789)) (lf 1342130966965370923) (lf 121510330671253) (lf 3162371)) (node (node (lf 117108257235091) (lf 16644735060) (lf 117108257235091) (lf 117108257235091)) (lf 450611) (lf 123709890863261) (lf 3424567)) (node (lf 121506572230805) (lf 4362592311) (lf 1071984270166769830) (lf 3408241)) (node (lf 87650737709102135901454371) (lf 876621) (lf 1007715) (lf 102264782405656)))) (node (node (node (node (lf 1106053) (lf 10469629980) (lf 1106053) (lf 1106053)) (lf 774711505958748292) (lf 14832738501) (lf 17181909208)) (node (node (lf 1695889) (lf 13087801408) (lf 1695889) (lf 1695889)) (lf 1062946280693907620) (lf 14564368537) (lf 3457297)) (node (lf 10671562903) (lf 93696104730989123407757334) (lf 12986944728738600517664) (lf 3211591)) (node (lf 14966595743) (lf 4362592305) (lf 15906726059) (lf 3383707))) (node (node (node (lf 9463472261) (lf 13892911144) (lf 9463472261) (lf 9463472261)) (lf 127005875298467) (lf 1712209) (lf 8389501021)) (node (node (lf 10805715085) (lf 15033983072) (lf 10805715085) (lf 10805715085)) (lf 12819226795) (lf 14967070931) (lf 3473693)) (node (lf 119307817394327) (lf 4362543145) (lf 15504007331) (lf 3424597)) (node (lf 53328528777233) (lf 811075) (lf 1135037413930598604) (lf 12482723847))) (node (node (node (lf 1237127) (lf 15033794656) (lf 1237127) (lf 1237127)) (lf 89464347826477860678565896) (lf 1728659) (lf 1720442135784570942)) (node (node (lf 1220629) (lf 1867983) (lf 1220629) (lf 1220629)) (lf 11216124835161333678096) (lf 68725718556749) (lf 3195179)) (node (lf 120409073885339) (lf 1126004372998013082) (lf 108203214782563847118798918) (lf 3359079)) (node (lf 106113677893777) (lf 1630279) (lf 62129856946257) (lf 15435874311))) (node (node (node (lf 756683911430455428) (lf 12214730806) (lf 756683911430455428) (lf 756683911430455428)) (lf 129204227498147) (lf 990909030104334484) (lf 3252619)) (node (node (lf 117108257235077) (lf 15033303136) (lf 117108257235077) (lf 117108257235077)) (lf 3959873587) (lf 139103053717661) (lf 3359035)) (node (lf 990879889489084556) (lf 4228341807) (lf 62129454243881) (lf 3506545)) (node (lf 15235063971) (lf 1794253) (lf 811059) (lf 10201194520)))) (node (node (node (node (lf 1204359) (lf 15302098972) (lf 1204359) (lf 1204359)) (lf 56627600613411) (lf 14832738445) (lf 1024123)) (node (node (lf 1695919) (lf 123158187999296) (lf 1695919) (lf 1695919)) (lf 1062946280693858444) (lf 136904298930389) (lf 3277079)) (node (lf 12282224791) (lf 855784546461073558) (lf 141302345490593) (lf 3408201)) (node (lf 12819095703) (lf 141300197744801) (lf 9224444023324234498218) (lf 3506559))) (node (node (node (lf 10000375941) (lf 126455112319016) (lf 10000375941) (lf 10000375941)) (lf 8486322024707295297670) (lf 6510223377) (lf 141304224653533)) (node (node (lf 7674638256168252833928) (lf 15436636262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 16846119067) (lf 3211553)) (node (lf 972861642219094152) (lf 1531963) (lf 130307766132933) (lf 3359067)) (node (lf 53330676293649) (lf 1859779) (lf 62129856929839) (lf 1597447))) (node (node (node (lf 1140924421) (lf 2031788) (lf 1140924421) (lf 1140924421)) (lf 792726454291169416) (lf 51132995510293) (lf 141304224751841)) (node (node (lf 1946361877) (lf 2031695) (lf 1946361877) (lf 1946361877)) (lf 106114751766697) (lf 123709890977949) (lf 3375413)) (node (lf 981886983952621714) (lf 483357) (lf 128108608643239) (lf 3506535)) (node (lf 123705863905425) (lf 5436383241) (lf 13577312605488510992432) (lf 2031623))) (node (node (node (lf 95118293082253) (lf 12482797626) (lf 95118293082253) (lf 95118293082253)) (lf 1053937981860438178) (lf 122060287918278) (lf 3350935)) (node (node (lf 954846693886673028) (lf 1867888) (lf 954846693886673028) (lf 954846693886673028)) (lf 12282388627) (lf 1826911) (lf 3244349)) (node (lf 2214846487) (lf 96111964126363120197550110) (lf 128108608659625) (lf 3252619)) (node (lf 8338730055520019054755) (lf 1794243) (lf 2056403) (lf 15302066200)))) (node (node (node (node (lf 1597603) (lf 138548935098396) (lf 1597603) (lf 1597603)) (lf 56628540203047) (lf 663631) (lf 1007675)) (node (node (lf 5435957261) (lf 16644571200) (lf 5435957261) (lf 5435957261)) (lf 7449485359) (lf 1117015867454554264) (lf 3473689)) (node (lf 31338296188949) (lf 104465886920854) (lf 9445746396616225063072) (lf 3539273)) (node (lf 1318945) (lf 140750441922720) (lf 1639378441399517260) (lf 10469212167))) (node (node (node (lf 13221798021) (lf 12215222326) (lf 13221798021) (lf 13221798021)) (lf 31339370061863) (lf 123159329751244) (lf 139105000063196)) (node (node (lf 10403094675) (lf 2031811) (lf 10403094675) (lf 10403094675)) (lf 62125695688745) (lf 53332555816989) (lf 3227943)) (node (lf 10404224882845128286226) (lf 105015911276699) (lf 1062977070778040484) (lf 3318163)) (node (lf 106113677910173) (lf 125908377247941) (lf 7449960551) (lf 1105999))) (node (node (node (lf 1677860873) (lf 12214362166) (lf 1677860873) (lf 1677860873)) (lf 1044931881915957384) (lf 12544200348022960848916) (lf 141304157634784)) (node (node (lf 5704458261) (lf 123159530176596) (lf 5704458261) (lf 5704458261)) (lf 797232803100295312) (lf 123709890928845) (lf 3506485)) (node (lf 88521223397525) (lf 1024029) (lf 127008828350631) (lf 3211631)) (node (lf 8265006124671624773776) (lf 12101532535098593296392) (lf 1007735) (lf 85772107743256))) (node (node (node (lf 112711552966797) (lf 116560715481146) (lf 112711552966797) (lf 112711552966797)) (lf 97318390292621) (lf 122059885166742) (lf 3514795)) (node (node (lf 17044108140563) (lf 16644882534) (lf 17044108140563) (lf 17044108140563)) (lf 417829) (lf 15101321375) (lf 3350935)) (node (lf 6375596059) (lf 106115691372719) (lf 128108541542568) (lf 3375485)) (node (lf 1315073083908046852) (lf 6241787981) (lf 1728691) (lf 138548666662936))))) (node (node (node (node (node (lf 548883) (lf 105563585773596) (lf 548883) (lf 548883)) (lf 125905692598437) (lf 14027432133) (lf 141303956185305)) (node (node (lf 1187975) (lf 16644522042) (lf 1187975) (lf 1187975)) (lf 130304007577741) (lf 6510288921) (lf 3260687)) (node (lf 87421443301523) (lf 93696104730989123407855654) (lf 53332690018337) (lf 3506497)) (node (lf 10805829787) (lf 864796144030826654) (lf 109412288176133265261609002) (lf 3506557))) (node (node (node (lf 2483134469) (lf 11274838056) (lf 2483134469) (lf 2483134469)) (lf 100617059377319) (lf 1695943) (lf 16846119099)) (node (node (lf 5436219409) (lf 14227767363) (lf 5436219409) (lf 5436219409)) (lf 12819243183) (lf 14832853203) (lf 3277083)) (node (lf 84628054252200188107210760) (lf 35737953558569) (lf 15772459235) (lf 3342667)) (node (lf 18143888220177) (lf 565315) (lf 139104127590573) (lf 1409159))) (node (node (node (lf 319495) (lf 1409103) (lf 319495) (lf 319495)) (lf 89464347826477860678582308) (lf 14698586323) (lf 7986733119)) (node (node (lf 12013756563) (lf 15033172047) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 68725987057741) (lf 3457321)) (node (lf 120407194837147) (lf 855786745484361882) (lf 1892455) (lf 3490145)) (node (lf 88521223381137) (lf 954875284410613892) (lf 131407344877774) (lf 15033491552))) (node (node (node (lf 92919001325701) (lf 123157516910646) (lf 92919001325701) (lf 92919001325701)) (lf 102816082665643) (lf 990910679573217476) (lf 3187075)) (node (node (lf 117108525670547) (lf 138552693194836) (lf 117108525670547) (lf 117108525670547)) (lf 483379) (lf 139103322218653) (lf 3473719)) (node (lf 121506572230797) (lf 4362592303) (lf 1071983720075411622) (lf 3441009)) (node (lf 11208532131) (lf 12175328519692063703106) (lf 1007699) (lf 105563317338136)))) (node (node (node (node (lf 1204357) (lf 13892812828) (lf 1204357) (lf 1204357)) (lf 1026913085091496068) (lf 15906480325) (lf 16712007896)) (node (node (lf 1302663) (lf 12885549120) (lf 1302663) (lf 1302663)) (lf 8707655931444491223180) (lf 16711950553) (lf 3424531)) (node (lf 12282175639) (lf 105015642841255) (lf 12986944728738332016672) (lf 3227975)) (node (lf 10671579287) (lf 35738356162593) (lf 16846282987) (lf 3408255))) (node (node (node (lf 10000343173) (lf 116559507521576) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 6510223437) (lf 1711436586065690716)) (node (node (lf 10805715081) (lf 1867843) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 16846151899) (lf 3522845)) (node (lf 720660063086346376) (lf 4362543129) (lf 15772442787) (lf 3473749)) (node (lf 35736342700049) (lf 1614019) (lf 1067481769849749676) (lf 12483354682))) (node (node (node (lf 1368199) (lf 1867948) (lf 1368199) (lf 1368199)) (lf 92919941079177) (lf 14698569875) (lf 1720442135784439870)) (node (node (lf 1677893651) (lf 15436734566) (lf 1677893651) (lf 1677893651)) (lf 97318524526761) (lf 105181121531399715726917660) (lf 3309867)) (node (lf 102815008776339) (lf 1126002723126591642) (lf 108203214782563847118798886) (lf 3408231)) (node (lf 123705863938193) (lf 12027736546106338197510) (lf 62129856946225) (lf 15436144742))) (node (node (node (lf 756688309476966532) (lf 16644489270) (lf 756688309476966532) (lf 756688309476966532)) (lf 129205167038635) (lf 990910679573102740) (lf 3285391)) (node (node (lf 117108525670533) (lf 16644833376) (lf 117108525670533) (lf 117108525670533)) (lf 3959840787) (lf 139103053652125) (lf 3391803)) (node (lf 990878240020267148) (lf 4228341791) (lf 7047274537) (lf 3539313)) (node (lf 11476983971) (lf 1925325) (lf 679987) (lf 13892780056)))) (node (node (node (node (lf 1335431) (lf 126454307012636) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 15906480269) (lf 8389615707)) (node (node (lf 927837191354318982) (lf 15302393920) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 123709622493337) (lf 3375385)) (node (lf 6715326495144419672198) (lf 104465887019174) (lf 141302345474265) (lf 3424585)) (node (lf 14966579351) (lf 141300197630113) (lf 1941613) (lf 3539327))) (node (node (node (lf 13221601413) (lf 11275206696) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 7583965201) (lf 1153060609606910172)) (node (node (lf 1204243) (lf 917571) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 9224371956933029675162) (lf 3522851)) (node (lf 972865490711134344) (lf 4228341787) (lf 130307766132901) (lf 3391835)) (node (lf 87045020344130017658339344) (lf 1613893) (lf 7584211047) (lf 1105987))) (node (node (node (lf 22541666164741) (lf 16912842876) (lf 22541666164741) (lf 22541666164741)) (lf 1044931881915957412) (lf 12544200349672429731908) (lf 141304224751809)) (node (node (lf 46731190542357) (lf 2031823) (lf 46731190542357) (lf 46731190542357)) (lf 97318390276241) (lf 139103053766869) (lf 3391797)) (node (lf 1286173) (lf 1024059) (lf 131407277777095) (lf 3539303)) (node (lf 123708011454617) (lf 12101532535098593296452) (lf 13577312605488510795824) (lf 2031751))) (node (node (node (lf 112710479126669) (lf 13087752250) (lf 112710479126669) (lf 112710479126669)) (lf 1053944578930204834) (lf 122060287918230) (lf 3449251)) (node (node (lf 954848892909928580) (lf 2031844) (lf 954848892909928580) (lf 954848892909928580)) (lf 12550824099) (lf 6510338139) (lf 3309885)) (node (lf 4228128799) (lf 106115691405495) (lf 136904835915945) (lf 3449251)) (node (lf 1351717) (lf 1925315) (lf 2056371) (lf 126454038577176)))) (node (node (node (node (lf 873787397950718084) (lf 11544100904) (lf 873787397950718084) (lf 873787397950718084)) (lf 88858040197222780681601030) (lf 647239) (lf 16980599019)) (node (node (lf 2214731785) (lf 138551351017536) (lf 2214731785) (lf 2214731785)) (lf 4228243495) (lf 1794139) (lf 3490073)) (node (lf 31338296188937) (lf 855784546461073558) (lf 1859683) (lf 3162443)) (node (lf 53328528793629) (lf 1153027620231053472) (lf 139104127639781) (lf 10470088732))) (node (node (node (lf 7231862348606289805445) (lf 12483657786) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663433) (lf 1728595) (lf 140754468831452)) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (lf 62126769446959) (lf 68725718605909) (lf 3326247)) (node (lf 10404368998033204142098) (lf 105015911211163) (lf 8707908163813707907236) (lf 3375457)) (node (lf 123705863954589) (lf 117111747289221) (lf 7449960495) (lf 1695879))) (node (node (node (lf 2751602697) (lf 13087719478) (lf 2751602697) (lf 2751602697)) (lf 1044931881915941000) (lf 12544200349672429617172) (lf 1157563659344150720)) (node (node (lf 5704491029) (lf 15302557780) (lf 5704491029) (lf 5704491029)) (lf 864788446912544912) (lf 139103322218709) (lf 3522869)) (node (lf 88521223397517) (lf 1423205656265441308) (lf 1071984270166999238) (lf 3244399)) (node (lf 8265006124671624741008) (lf 12101532535098593280008) (lf 974947) (lf 92369177608216))) (node (node (node (lf 918820095555379332) (lf 123157785346106) (lf 918820095555379332) (lf 918820095555379332)) (lf 130304007577771) (lf 1777753) (lf 3547567)) (node (node (lf 30238247673875) (lf 138553901154406) (lf 30238247673875) (lf 30238247673875)) (lf 466965) (lf 1008928926708908190) (lf 3375425)) (node (lf 4228112407) (lf 106115691372703) (lf 136355080093864) (lf 3391869)) (node (lf 95119098552483) (lf 7315529805) (lf 137454121795762) (lf 92369446043676))))) (node (node (node (node (node (lf 548899) (lf 10469531676) (lf 548899) (lf 548899)) (lf 125905424130181) (lf 14832771277) (lf 140754200363224)) (node (node (lf 1302673) (lf 138550948364346) (lf 1302673) (lf 1302673)) (lf 130303739076749) (lf 15101272277) (lf 3293455)) (node (lf 10268893331) (lf 93696104730989123407855638) (lf 53332689952801) (lf 3522881)) (node (lf 10805829783) (lf 860289795624386718) (lf 16040960235) (lf 3539325))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 127005875314855) (lf 1827023) (lf 2072701)) (node (node (lf 82209907429036952849055752) (lf 14228676692) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040468655) (lf 16846135515) (lf 3375389)) (node (lf 84628054252200188107194376) (lf 35737953558553) (lf 15369789603) (lf 3375445)) (node (lf 35736342732825) (lf 581699) (lf 130307497500845) (lf 12214255623))) (node (node (node (lf 581639) (lf 1695916) (lf 581639) (lf 581639)) (lf 89464347826474012186542088) (lf 14295916691) (lf 7449862207)) (node (node (lf 14161240211) (lf 15034081376) (lf 14161240211) (lf 14161240211)) (lf 11215908654132681310224) (lf 53332555702301) (lf 3506473)) (node (lf 102814874558611) (lf 1126004372998078634) (lf 61029808365639) (lf 3514795)) (node (lf 106113677893785) (lf 1026932878448541828) (lf 131407344681134) (lf 1867783))) (node (node (node (lf 92919001391241) (lf 15302311990) (lf 92919001391241) (lf 92919001391241)) (lf 129204361732267) (lf 990910679573217428) (lf 3195139)) (node (node (lf 86321931657349) (lf 15302656096) (lf 86321931657349) (lf 86321931657349)) (lf 417827) (lf 139103053717709) (lf 3506487)) (node (lf 720662262378037388) (lf 4362592287) (lf 1908841) (lf 3457393)) (node (lf 11476967587) (lf 1695949) (lf 1007667) (lf 10201096216)))) (node (node (node (node (lf 1335429) (lf 116558702215196) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 13758931085) (lf 140754200363224)) (node (node (lf 1433735) (lf 13893107776) (lf 1433735) (lf 1433735)) (lf 1062946280693907596) (lf 15101272217) (lf 3211543)) (node (lf 100615985488019) (lf 100617327796375) (lf 12986944727638820388896) (lf 3342663)) (node (lf 12819095707) (lf 11806208975238511067168) (lf 16040943787) (lf 3441023))) (node (node (node (lf 11074084997) (lf 123156577386536) (lf 11074084997) (lf 11074084997)) (lf 6715398561535624495238) (lf 62128917192781) (lf 141304224768237)) (node (node (lf 11879456905) (lf 1867971) (lf 11879456905) (lf 11879456905)) (lf 12819226791) (lf 14967070875) (lf 3522847)) (node (lf 7969714099905612644488) (lf 3825541145) (lf 8634112179769926238370) (lf 3490133)) (node (lf 53328528744465) (lf 1630403) (lf 1957999) (lf 12885426183))) (node (node (node (lf 1630343) (lf 15436447846) (lf 1630343) (lf 1630343)) (lf 97318121824393) (lf 1744981) (lf 1720442135247568958)) (node (node (lf 46730922074131) (lf 917583) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 123709890978005) (lf 3178801)) (node (lf 120409073868947) (lf 9224227823600260169882) (lf 108203214782563847118569510) (lf 3424615)) (node (lf 123708011454621) (lf 1035941177349128326) (lf 62129856716849) (lf 917511))) (node (node (node (lf 756688309946753158) (lf 138550679928886) (lf 756688309946753158) (lf 756688309946753158)) (lf 102816082649251) (lf 14564352199) (lf 3293443)) (node (node (lf 702645114753925252) (lf 138553498501216) (lf 702645114753925252) (lf 702645114753925252)) (lf 12550856883) (lf 9298167940976811344076) (lf 3473723)) (node (lf 990879889489035404) (lf 4228309039) (lf 7584161833) (lf 3391859)) (node (lf 15235080355) (lf 1794255) (lf 13651140118577370775602) (lf 116558433779736)))) (node (node (node (node (lf 1335443) (lf 10469900316) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 8707854109071898083468) (lf 1007723)) (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 136903762026649) (lf 3408153)) (node (lf 1253401) (lf 104465887019158) (lf 9445746397716005191888) (lf 3457353)) (node (lf 14966841503) (lf 106115624206496) (lf 68727060930667) (lf 10200743943))) (node (node (node (lf 11074183301) (lf 16644374568) (lf 11074183301) (lf 11074183301)) (lf 26940786663461) (lf 62128917192721) (lf 140754468946156)) (node (node (lf 82814444134824463330082835) (lf 1597552) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 1810525) (lf 3178789)) (node (lf 972865490711117960) (lf 94905178124557991190806554) (lf 130307497435301) (lf 3490139)) (node (lf 87046201075363972919820304) (lf 5704884293) (lf 62129856897071) (lf 1597575))) (node (node (node (lf 2751537157) (lf 102266795671606) (lf 2751537157) (lf 2751537157)) (lf 8560081976655523119240) (lf 12544200349672429731860) (lf 141304224555201)) (node (node (lf 1677893637) (lf 16912449615) (lf 1677893637) (lf 1677893637)) (lf 106114751766673) (lf 121510733455517) (lf 3424565)) (node (lf 6241394717) (lf 532509) (lf 131407277777063) (lf 3391851)) (node (lf 123708011454609) (lf 12101460473105837752328) (lf 13577312605488242360368) (lf 16912449543))) (node (node (node (lf 112711552868493) (lf 12482895930) (lf 112711552868493) (lf 112711552868493)) (lf 1053944579064422562) (lf 118761350283414) (lf 3482023)) (node (node (lf 954848893111279748) (lf 16913301628) (lf 954848893111279748) (lf 954848893111279748)) (lf 12550824083) (lf 6510338079) (lf 3211583)) (node (lf 6375612447) (lf 106115691405487) (lf 136904835899561) (lf 3187075)) (node (lf 2751766563) (lf 1925339) (lf 1859795) (lf 10201464856)))) (node (node (node (node (lf 1089541) (lf 100066832859176) (lf 1089541) (lf 1089541)) (lf 88859811084653856798556166) (lf 778319) (lf 16980599003)) (node (node (lf 3288473609) (lf 1695811) (lf 3288473609) (lf 3288473609)) (lf 7449468967) (lf 6376104027) (lf 3522841)) (node (lf 84628054144109948558278664) (lf 4362543159) (lf 7181492323) (lf 3195211)) (node (lf 35736342749209) (lf 1153027620231053472) (lf 130307900350637) (lf 11274616839))) (node (node (node (lf 1105927) (lf 12886310976) (lf 1105927) (lf 1105927)) (lf 57727649128487) (lf 6107603027) (lf 8255299679)) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (lf 35737416572945) (lf 53332555767885) (lf 3375401)) (node (lf 10404369013426501148690) (lf 138001528610987) (lf 1044961022799544484) (lf 3408225)) (node (lf 106113677910169) (lf 125907840311429) (lf 7449927727) (lf 14227767303))) (node (node (node (lf 2751668233) (lf 12214460470) (lf 2751668233) (lf 2751668233)) (lf 1400875) (lf 121510599237829) (lf 141304157438144)) (node (node (lf 5704425477) (lf 126458065109076) (lf 5704425477) (lf 5704425477)) (lf 864788446912512144) (lf 123709890928797) (lf 3359031)) (node (lf 121506840682651) (lf 1564735) (lf 1071984270166999206) (lf 3285391)) (node (lf 2617548835) (lf 647245) (lf 974931) (lf 11543969816))) (node (node (node (lf 385041) (lf 15302344762) (lf 385041) (lf 385041)) (lf 95119232770189) (lf 6510288981) (lf 3162383)) (node (node (lf 30238650343447) (lf 2031728) (lf 30238650343447) (lf 30238650343447)) (lf 303125) (lf 1843297) (lf 3408193)) (node (lf 6375596055) (lf 105015911309487) (lf 1925227) (lf 3416479)) (node (lf 125905424130211) (lf 6241755205) (lf 974951) (lf 11544002588))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087506460) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565637) (lf 15906513101) (lf 17181909224)) (node (node (lf 1433745) (lf 12885450816) (lf 1433745) (lf 1433745)) (lf 792728653582860428) (lf 16711885013) (lf 3326223)) (node (lf 100615985504407) (lf 93696104703966975552176150) (lf 12986944728738600517712) (lf 3547567)) (node (lf 12819112095) (lf 1581121) (lf 15906726115) (lf 3359103))) (node (node (node (lf 78582687194285503361908741) (lf 11274936360) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005338427555) (lf 1958095) (lf 8389615709)) (node (node (lf 9731940489) (lf 15033172035) (lf 9731940489) (lf 9731940489)) (lf 11745452199) (lf 14832853147) (lf 3391773)) (node (lf 88520954929289) (lf 31339772715033) (lf 15772475619) (lf 3391829)) (node (lf 53328528777241) (lf 680003) (lf 139104127393965) (lf 12214919222))) (node (node (node (lf 1122439) (lf 14228488276) (lf 1122439) (lf 1122439)) (lf 89464347826477860678582280) (lf 1794259) (lf 1720442135784570974)) (node (node (lf 7748434236364146507923) (lf 1867855) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11216124826914795094032) (lf 68725987057693) (lf 3522857)) (node (lf 120407060603027) (lf 1126004372998078618) (lf 61029808136231) (lf 3539297)) (node (lf 123705863938201) (lf 1026937276495052932) (lf 131407076245678) (lf 1867911))) (node (node (node (lf 684626317392527492) (lf 126456051843126) (lf 684626317392527492) (lf 684626317392527492)) (lf 102815948431523) (lf 972894631594852500) (lf 3227907)) (node (node (lf 117108525703317) (lf 126458870415456) (lf 117108525703317) (lf 117108525703317)) (lf 417811) (lf 121510330736797) (lf 3522871)) (node (lf 990879889489084564) (lf 4228341815) (lf 7584161895) (lf 3482023)) (node (lf 12013838499) (lf 1679555) (lf 811091) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 123155772080156) (lf 1597573) (lf 1597573)) (lf 30239321546787) (lf 15906611405) (lf 2056315)) (node (node (lf 1695903) (lf 116561118134336) (lf 1695903) (lf 1695903)) (lf 1062944631225090188) (lf 16711884953) (lf 3227927)) (node (lf 12282159251) (lf 105015642742935) (lf 141302345490653) (lf 3375433)) (node (lf 14966579355) (lf 141300197744817) (lf 15772442795) (lf 3473791))) (node (node (node (lf 13221568645) (lf 15302197288) (lf 13221568645) (lf 13221568645)) (lf 8486285992611741450374) (lf 7584096337) (lf 141304224768221)) (node (node (lf 11879587985) (lf 15435874371) (lf 11879587985) (lf 11879587985)) (lf 16040452263) (lf 14698569883) (lf 3178785)) (node (lf 972865490711134356) (lf 35737953443865) (lf 128108474425541) (lf 3539285)) (node (lf 53330676293657) (lf 1728707) (lf 7584211051) (lf 12886007872))) (node (node (node (lf 1122313) (lf 1409136) (lf 1122313) (lf 1122313)) (lf 128104447402121) (lf 51132995624981) (lf 1720439936224313406)) (node (node (lf 5704425491) (lf 1695856) (lf 5704425491) (lf 5704425491)) (lf 106114751783081) (lf 139103322218715) (lf 3309873)) (node (lf 981871590655615122) (lf 532539) (lf 128108608643271) (lf 3457383)) (node (lf 106113677861009) (lf 4765294601) (lf 13577312605488510992464) (lf 1106032))) (node (node (node (lf 95117487743109) (lf 105565599039546) (lf 95117487743109) (lf 95117487743109)) (lf 129205167022243) (lf 14564253847) (lf 3326211)) (node (node (lf 954848893111279762) (lf 15436906598) (lf 954848893111279762) (lf 954848893111279762)) (lf 12282388643) (lf 8265136760400524181660) (lf 3522875)) (node (lf 1302559) (lf 4228309023) (lf 136904835916005) (lf 3473779)) (node (lf 15235113123) (lf 1925327) (lf 2056419) (lf 123155503644696)))) (node (node (node (node (lf 1597587) (lf 16644276252) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 1695823) (lf 1007707)) (node (node (lf 2214731789) (lf 12885819456) (lf 2214731789) (lf 2214731789)) (lf 4228259887) (lf 136904298930329) (lf 3424537)) (node (lf 18143619768341) (lf 100617260679318) (lf 9445746397716005191840) (lf 3490121)) (node (lf 8191210140627843104918) (lf 140750441922736) (lf 68727060930637) (lf 10201653272))) (node (node (node (lf 13221666949) (lf 138549740404776) (lf 13221666949) (lf 13221666949)) (lf 57727112241189) (lf 123709085556881) (lf 140754468946140)) (node (node (lf 10134659219) (lf 2031683) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 53332555817045) (lf 3211559)) (node (lf 1269787) (lf 105015911276715) (lf 1062977070778040516) (lf 3277149)) (node (lf 88521357631641) (lf 5704818693) (lf 7584210991) (lf 1695751))) (node (node (node (lf 22541666230281) (lf 105565330604086) (lf 22541666230281) (lf 22541666230281)) (lf 1044928033423917192) (lf 12544182333624451366932) (lf 141303956119745)) (node (node (lf 46730922074117) (lf 16913129596) (lf 46730922074117) (lf 46730922074117)) (lf 106114751733905) (lf 139103053766813) (lf 3473717)) (node (lf 85837127537679366701088780) (lf 1024065) (lf 128108608413863) (lf 3178861)) (node (lf 7084274890716363292816) (lf 12101532535097922191368) (lf 13577312604388730732592) (lf 16912539772))) (node (node (node (lf 95118293049477) (lf 13893058618) (lf 95118293049477) (lf 95118293049477)) (lf 97318390292645) (lf 122060287819926) (lf 3490053)) (node (node (lf 1237015) (lf 15435956326) (lf 1237015) (lf 1237015)) (lf 837769598262853778) (lf 15101321435) (lf 3277119)) (node (lf 2080595991) (lf 106115691405471) (lf 136355080093924) (lf 3219847)) (node (lf 2751766533) (lf 1053962173398220994) (lf 1859763) (lf 16644243480)))) (node (node (node (node (lf 2483101701) (lf 102265856147496) (lf 2483101701) (lf 2483101701)) (lf 100616656707747) (lf 909391) (lf 16980598971)) (node (node (lf 5435957257) (lf 1597519) (lf 5435957257) (lf 5435957257)) (lf 11879702699) (lf 104576584825608357357961242) (lf 3195163)) (node (lf 84628054252200188107210772) (lf 3825655849) (lf 6913024035) (lf 3244363)) (node (lf 53328528793625) (lf 140750441808032) (lf 139104127639725) (lf 11275395112))) (node (node (node (lf 73735) (lf 1409091) (lf 73735) (lf 73735)) (lf 26940786647049) (lf 5704933395) (lf 7986864223)) (node (node (lf 10403111059) (lf 14227767375) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 68725987057749) (lf 3408169)) (node (lf 87421711769747) (lf 138001528610971) (lf 1062975421309026468) (lf 3440993)) (node (lf 123705863954585) (lf 125908377182341) (lf 110620845065368920025317422) (lf 14228185172))) (node (node (node (lf 84122371432581) (lf 13893025846) (lf 84122371432581) (lf 84122371432581)) (lf 1342130966160039970) (lf 119311307415701) (lf 141303889002688)) (node (node (lf 86321931657363) (lf 14227996756) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 139103322218701) (lf 3408183)) (node (lf 86322065875085) (lf 4362592315) (lf 1044962122311188646) (lf 3375473)) (node (lf 3422871587) (lf 630851) (lf 974899) (lf 100065759117336))) (node (node (node (lf 647185) (lf 126456320278586) (lf 647185) (lf 647185)) (lf 130303739125925) (lf 53332287332377) (lf 3211535)) (node (node (lf 10256524826167014998022) (lf 16912449648) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1387139474911428628) (lf 53332690051153) (lf 3440961)) (node (lf 6375858207) (lf 105015911309471) (lf 7449976939) (lf 3441021)) (node (lf 125905692565667) (lf 7315497029) (lf 974903) (lf 100066027552796))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a414446ef8e0e1bba374c7890dd11dd605789808d6b05a405c816c8cc3043c18a41f9800e07e433087750d692a9613383448e3b18841a243e387c616fc38e87770eb12a8e19d82869543191c2788470953f044418a40f3801a03ca54ec40f08220a3254dc10b08ed0c46534809305da0124025831094d321dc5344a9985da2a5e310826b06892a561ac8353100119f633e80808d5f02040d9867d8cfa1dd43574a93840615023aec087010a0e1237bc6f701011a0e3ae8682869318ac0f9859305210d0e1a485f306852a4620784ec951f0b844ee4a8d894a129c1a34a8b80e2059249fc789127d2a2617f86c304852a1e0828472950b164c2a0453b8406148429d4a83884e108c2b04999862a0c4c08389989503088c1894a7f8b5a192253ec4a3094211c253dc37b06f2024a53cc2d712f129de03280b094eb177422a4a73805a04aa538c3f509d929be21785d694db14842ad4a6b81ee11ca534c7ab0125299e07b84f108e52996102853894c707ec133828694c3099c0f84a5f8c22192a52ec071038605b252dc2950605296607d812093ab17c41d786370c6a128c4ea4a5788ea11dc22384fa94ab0b441cb4a5389d224b622084688e471c8c1f146d388fe036425f8125125a1b4a528c2e1060d293e2748464949b134c2594a4b88620f624bfc317062a0ab44bf4a498c42275a523c5f50ac5291639f850c948700bc0334a418a3a147c36a4a3f897e115251ec5e308a928ee07e80fb0cd128e617082fe8e4f1c9c1eb877d0e2128de02e842f07b51b4e3698727146b0bfc2f5845492f713c423c46c392f61b0a519c6571463122c3044a2f841a091a516c5750a7928ae1ca86cd85aa0b3404942c5858a1b340404a29834e143234bc6970ee61cfc513c483143528062418a008d3b1dcc34b467b8cf61a7233fc67f0101289603c828e8ceb19d43614a238ca6181a510c19906ba0e62360c7730d81287e206853e943b034c500491192221c4a50dc42f0a19286608783168e3f1c7c1f14a17810e0e0250ac1af14270afc197805d04920494508c6c30ece1a62507c92d0e4d28360858474941711fc0d7811e93cf02fc4f34a09891e182a503c48f0c1128060d38a00940b0ecc22d4a038902280602e812493ff125c30449fd8ca618ea4fdc1c502d927e6085831493ef15c429c49f581b2115a4f9c35d13e30ad41ca4127824e09424f7c5a10a7127b610f83128e430ee429f466b87c619ac39049eb80f20a424f4c2a703d609d24f3c18b02a11a6e3a2869a93cb09ac14749e39396081412b85390a7a102c01783c2925306fc49449e18ada10bc1ec49df82160c5a4eec601042e0c0a4edc3450686188c0c5814e93b3085c2b5824493af0bb41b9834693ab103c2c483f693a7129c0a746f78d061d7437b49d18aea081412b49cf815e024a4e6c3b908c5272e10283bf0a79272627b844708e1271e08380928f0f1e1c3c486d08b17162c2fd49c581d2119a38dc2250ab9198e331871b07c5270e3bb8664855716142e282b105560d12483c5ff06c216cc2b489069383027404d838c8c9f063c25684fa8c9b193c2ec864c937f177c2f2864a937b07140e3889093770abc152825893731dfc394c7730e5126de2ff8367060926d64d5809306ff05041bf83469357098c4d549b3859e0e541568258936316cc2e749af8bde18e24d6c71d07c526ae1be83449353099c1a549a781ce2696274844108c926161ba89849347060c4c9c3470696061c4c949a18596024a4cfc34f1075267612c81e304b5258e25f850c8e93258c3a4499b86e60c524ccc2230125265e1ab87f8932b0d5c42949938552024a4c8c5b30a95263e2908536931b168c29c46a78efa1a9a28cc4b50c65075e28a85190312075a4c5c40b081218ca4c4c21f05de0c5a4c3c1d3092e04ca4c2c3770125260e111837906312606151897f830e024a4bec2cf044609624bdc6750dad1aae33d86aa92f30b3c04949778886119234fc7770d3d25d642782d1112d25ce30f89718b4618d2364c7770d912296452801a92df1efc460809290e721cc3d5801a92db15bc302496b8c8e25a64a3873a92cf244c35e4965890e18224b1c7890ebd25861b3864a92bf047c36ec6dd0f121a4a4aec08107c619fc3bb871c92b7187c4acc4e90c6d255e26d846492ab15bc30349538e061d0e3a287428ef71dec3be873c92a3110423a494f923a1d824a6c5d10c8e252e4a3875e8e9b1dcc3a646e78cf61b9a4a4c5750a71251e3c48786928b0cbc1c649438e9a1dcc3c649418c3e17ea49fc7490a9524f629085710ab924ee278864692731e34370c7730dc124de243860a926b110c2fd4933842e152a36dc67b0db524c62208470925f1b4c496c77d0d2924ae33c86d892530744049492783e614e2492c6010a9617a4183492380e20a42343c70d0ce302043388686924301c4049491f83d608c2396c3b308ad19e633c872c83cb0a4414681e504e924763be877a923712543044919889617ea48bc7890e91245637d89138f121b72488c7730dfd19a600380810cca1ddc33f4667800e19a433347058cf61c12487c77d0e4d1b5600383e30cce1dc438f46738ce61b52486c1490695242e3be86d28d9b19f43ba86cc9213072c0dd809287e70fcc00d4907842e0c8c2a585e90605241610c85b50a95240e21684c50a19) (q (ReplayFast.packedGroup 6 0x922523c4c1034e0c9c581847f0bfe1a4c392873b14ea240c284850d0dc213cc3c686490b5e13d421a895c8f63291c23c4787864e049408f805714750b6656282d906ce1e1c58a87b095b7211c4608af915b52c5658a8b1694eb11fc27e8327034e29d258bc8450c7618dc425861b0c3a168457bc00f15ed2c564fe859f0b4e168c589c6370c3a232457c80191623005c39a47b18f0e1ec441e47878ca62b4c586888f0f0e225a578c43f08a91e1e17483270c322c0c06c85ff08fe017456480fd15e227744448895041a224c2d1856f0a4214e42ae81f30b5a0bfc3c3864895e3017423f87ad0dc61b8457886890f1a06b44f086490b661a1a587c019002e003c3a74b0d8ca620f2578c6e30dca1a2434d8af096171b1c38c47b18c6e187431d85a70b3e223457c80190f612c2657f8124960f2bfc4f04b05897a1432581c5ff042616dc1818ae79272192216cc3010fc6194c57382d896031f74573c7eb15cd2b16562834f11052b16562834f11092bd62458604958b2b141a788790fc22bd44cf8ae590ee2b9257fc6890d312b9657c8ae495eb194443d8881035e0d8457a4ae795f22b9a57ec42d12b92bee0d78af5857e2bd257cc6370c76186c30e85a7001d2bde00b80190e612bd61c686ff0e061a74579c71315e31d0c577c47f00ba15b42178a0315db0f6c228c4510a192b2e0d384c108fe2b2c50e4aeb8c6e18ec30d861d0b4e2b52574c3670bfe0ba419389b715a20c0a3cdc1f30f352b9e31b863b0c3618742d38019002e1d9a572c6370c76186c30e85a715c7006400b887295c301744f04adf8032005c39c4a7581a6049408f805300ae2b7c260850d08b610641d18ad114ea0c0a56fc8a711862b4455e4add80ba120c4f04adb8c6e18ec30d861d0b4e201e00c880695a3084c5684ad990de0b644424ad7891623b256ac019002e1d92569c6530ca22242568c20f14752b3e1db845a959b034c32986511122225c26081a714022b2e2178a458d3a2912564c1210d26244c4db4ac78d821d8a343c41b0d0e0f2a562c323064a1f6a561c56f0a422b0629e8539157f102c1e142d98ca60e641cf82a3070a021416c4abd8bfe0c0a55dc827104619a255cc071050d2ade2f8846486230b4c1658310956b0dcc1ca86cd020e2932559c2d107292ac6133871d00312abe17a8a97002d290e48586de9483188c2594a1586760e3c14649ad8c46053427b84b29347148c2fd491f85ea0bcc1f848bd8292188c4eb48b985ca0b9c33348b5916a2a74146840d08d122d6207840b08d121063118841068d22c616682d51159040e17a84450206052c06348ad930a024c0a083429153129c311885b90b62296179834a9143122409a489f85c20c12444c2e10605216e31183f110820bd41a54841829a0fc2412c8c104ce09ac0078807802e1df23f3c5f905e61efe1d584688f73098c133871701251ed6019807a8f672234135800f111a099c13587b1802e1d3a3cdc48314291e2604589a280371f3c00d476f8f861dba3b6c7d70ed91d9e3cb87668ecb1f4c3b247558f4e1d523a7c7af0e9d1df63df88a48e8b1f2c3a247398f361ce239ac7c70e691cce3cf87328e631e8c39847778c3a290a1fbc7bb07ed1c563dc87148df300f437c43ad809a0eb21d0c7b307411dce1588a408ee3012c48f43cd88460f3238bc7bb0e2d0f2e20d83a507950fde3da83f6803300641fb400f801e0fda00bc01707ed006e45a801a8edf22a400d476d917a006a3b3c7e700351d9645c801a8eab216c00d474f9112006a3a2c8b100351ce6403801a8e6b22b400d4733904a006a398c84100351c5e450801a8e2b227c00d46f98f62006a1f8c3f100350eb61d6801a87430e8400d43af875e006a1f3c3e700350eae1d5801a87630ec400d466f8df219ba35dc6f90d75020639c8080800f1ce400346b98ee21ae2347c7710d1d1c2e3b8870a8e0f1ddc4d646658eee19920f0c70703c1060638381808d8f1c1c36340b58ee602d2389c7730e251a163be86848b071df42c146778efa19da375c77d0dd51a063a28680804f1d1401346b38e8a1c5a052c76701491ab63b387648d171d9c3a746898ece1c5224fc789093d17b63b785ec8d0b1db42f645838eaa160a24fc731093d1a0639a849e8cef1ccc24f41e18d6607820c0c6ad030102d634580b4814b1a2405240818d0a0202336c6810101009e33b8026800f19b4003466f8cde001a520c5850b8928562b68a149477010451d4a138ada284a4f1c00f13c526d617689b487c7107c1f143a98752290250ec47d14390aae21382aa9347023c4d14a4d85da0c52482c601120914ee2b8853a9487110c52649e58b3e27924d5c2ed135526de17489b68437010c10d421d808608722dfc41f0b7d0f2e02283ca8203010408040ff808203fa21cc04714850f0e1d583c280d3011c0344067808e019a036c04700d91086210843882270124089491f854e247a117c04b045d08b6025822c8463012c11844fb884a13ea1e0c3ab07810f161d583c4878f0eac1e345c3884e170a2e2c4270b89171e21385c68a5b0ec429643cd875a0f32035c04700d5193e212864e955b080c43e46838d0602024e1c00713861a32555c6490ba20ae432385d102fe0b0437bc6f706e119963328006955301841284aa7842e09124c0c5cf0bae16bc160895c84d3) (ReplayFast.packedGroup 6 0xecc29f4b6b8c3618745b588f08347015c0d1812496db169c5b44b6b8b422da64678019001e005c00d4b6781ee0c525b2c2bf10792d8e1b7836d0cfd2d860f98a7489972d4c22a83fd099516c633286670cfe16c438f4b5f896e14225aec041007e048a5adc419083e17525acc5a311e11bce1d783b10bf5001e00386f28e6f106420e850a8cd710b425e850687fb11541fe8456899719ac39b84ca96af0e9c1d1845696ab168c31c4b53887a127422a449f887a12dc279849e96a310fc4e1c9c3020119f60b981750c9506d633e81b4969f107c20e86469667186427a8b32969718641b489af8b6e19220a1c9af0a7d008e0118837028620d235ac8290d69050e40f8b4b02852d361a887fa828720a431d86370c36187440d8af90b4e050a5a5c653069e208259fc5ad0ab92cde27a86868d6b003c0a1c019002e1cca011c0230d6a24040a188fe95ab069c260842f15a92c7658e85d4828721b4442814316561f5c46b8ad910a5050e442814316570d3c44d4143910a0b8c3fc88e301b20cb443687d711ae195c4768143056a0ae4160885311ea2cac17f835103e60e5440c837914f601c4148828702da05a42ce8b3e965711fc30c80d9065a1f5436886d9128e1a6c359805d140627840cf86870dd629be1ae83948287195c476886d110a186417187f911c6036419687d711ae050c47a8a6f05fe214c0f98aeb11f615a42d985fd166e2ba4323835d165628aa59bc78f0d5a10bc2ea4b2b8fae13c454f8111079a17e423c4a6f88fe186406c832d11aa1f5436886d90dae251c34d86b30cea1ab458a805d0ada280c4f0824716562cdc38683ca8287238c3fc886d110a0b8c06c832d0fae235c2c988f514de0bfc1a8885303e620642d2859d02860e541bc8a7b00e20a1c0b68169167f09d405c800d01e1050e14186cd02da05a405c8143001e03c2537c6d70d5a15b453746b580461ad459f8882969317f447c4b478b6617f43234b3f846e2cfc47e4b41869e226259fc86b069e226432a88eb05c6234c58b85ef0be6186c30e862d080223cc59f82b510a22d045a2c351102d2d064f58079040e07fc0b6816901721d9259fc8e10fee2d142b6847f01b22d0459f4b45865a1f4c46981f30a7e2144206829115960e3c3668817062a062c0b44b3f865a0bfc54486d9041a1a6c59f4b418fee238406c81a7102e2d040f9853f081a0ef40b68169168702e40784b41865a0bfc36b867514e92cfe08f8b3d81ee0c5a59dc50b0b9a193259cc43d096e115259bc19f0ce20a6c2db8b358baa14143264b178c722c5c4794b3386d6192a58bc5a310a125362b485b312992c4e4a585d095b7186c2cd86388d6b1ad443c8b1315b5201e00788069627194c1a7888e8d6b008c35a4ad9873e0e641bd86cc8d6b2b6435a8b13162d2cc61ae8ae8965f03dc18d4b0f911a2c3a589c6b5164218ec2cf85a716252cb6245889095bf003c56f4b218b4618ea3cdc041007e048235ac6530d6a22041a788968d6b194c3cd8857107a1ad444986030ca61ebc328856f0b460f3431c85f10c3a2b3659084748d6b194c41e8893065a2b4c23f86530d6a2b344014b2b8dae1ab436889470ad216cc2fe85d50a0a191a35ac88d0b4618e42f7861b0c3a14dc29c803903fe1d3c00b80790d691e6e328834f10f606bc15f832d0f3621f42b2856f164621fa3cdc0d9133e1e6c43e4b2989ea0402593c36306ca19b23cdc5a30c7217bc3cd8538834b06bc0d2880e964b217c00c800f002e1d5257dc32f15f52c8e2d98af3885e17543b587630ed219ec5794b2182222c7e27d847095ab2b542ea4b1d8e861da258dc47f01a6130422a4b01855a08ba575c5210ade14e2574c6190dd52b8e2ad855f055e171256cc7e115b22c02391c4b7097a1c8a56cc653069e1f8a56ac7690e861432562c05b16311e1e29086890d5a175c2ea85930b5a14dc2ad83b307920f4a375c5fd0b661922011cac50046238c3fc888512021e1c3754a478e261d8a521c0d9064e0bfc36b867500ba276406c832705fe1b6436b869b0d6619d4193847f162a01742b68a03048a27840cf82130d0d1bae37583670c3217fc17483270916145c278864b0f261b9c4ee88fb12da23d23c3c9011136195c375c8ed11fe235445d87d50dd611fc1b386190bfe0ba419389dd060623ec106805d11ea14842b7855d0abe16b41e4864913c21c4c3c646eb81b20ba419383670c322c0c23f85ff0dbe1b9448986e112161bac487869b148e1e3417f8b150c9619240fa81f709ea13cc2d78787027614045784023958a0c04011886f1106194c5728ad885b3003c5714023958a0b641b38023046d10060078ad484bf290c17f40a591a6029211bc8d310a2029657c8aea80471fdc47088990caa23ac47e80d905d20c9c30c8b0308fe17fc46887d1116e214457489130dd2251c4db88890c96192407d820f09e616bc12f8057058206b421a8b15046e1a5434c890b014a0bfc20080230da9097e27983270bfe222410789b701fa03ec30c82e906a204ea11bc2c1086a2c5434a869912161ab417f82370bad04ee04086830d961a8c12f813b06692ba606c847f0c3217fc19388d1116e0ba434986d10e4a2c5417f81f303ea07dc4798ae90f0e168c37086390f1a17bc325853f0a02281258cc4f309ea257258ac057035a049253ac05d0ada))) (q (q (ReplayFast.packedGroup 6 0x1a2435683db0baa013c10d41df903e17f421781af0f5221c443a87010e821e3c5eb850d0cda19fc25e86b90e0e307430a851d06ba0d8442a8c2507b6013c0ef854b122e1d7c2ea821b856a308c12d41df8d32083410d831903be03dc2f6844f023d309628e870f0e26245c3b1854b0baa083415a825318472ab441d4bb590ea21c43d48b1d085e13d443f8bb50e022f5c34383d30e261d8c2ea85cf057e164c40f883b10fa306e1018aea97af0d8c15d838c976b1a2435683d30baa0aec3434b1d885e13d42d985b70b5e1a1c58c84bd076a14345f183d295db10bc0d782c300b219ac2ea85b30c8a21fc1c687010f0e21f2335c76b0ec61da433d87130e862bb4092438b8c160e2c609887e87170b644378c1b17ae21545f9860b05ee220443d87ab0a860f341c584f117a211dc43c810b0fc22c8c5f8438b8f56150c1e685fd0b6610bc1b183650aca1ea443888750716191c30a8617163a257443e8575103e0afc60487690e86142c33581af17692c760d882c3163a142a1c5c7910f1e1d0c356850b0716175260dc60b18362fc260fc44108c530762d986eb0c9a185458c4c1b97ae21545f982d910de182c440887b0f560afc43e856f10fe0f342d98c090ebe1dac4a387050c9a25142788a9b0fc1305630b895c97af182c5eb8c138ade21f25ebc88110fe0b6443783610c161eac1e68bd70b6617fc3a9874d0dce1e34375864d0bca13c418280f708ed2f5e5eb85b30bfe15942a5821717e12f5e1b085e10dd621f43c9878f0aea1b9c3458907103d0bde5f982d910de220443d847b0c16306c60a885505ee21fc2d98c1308fa21e42ff895117a203dc278864d0f261b9c44f42f795ca2fcc16c847b0c1621bc43d856f090611f43f088790882307c2328c1d0c5e2f5c005800d05ee308629385fa983f039c1aa8800983b119c23284e5078930660748467005e04c260acbf308f6182c43d8c191822120c23e8c150fc221e42ab810b08820c5c23982f105de06541d684fb01d2134c2324c1b90f60d741b08855182230663d583cd1829305e30b8646982b11ec241847d176b1f845da887898271eac1e64c1188f6120c23e87e110f2042c5da855706312bf621a8afc981f00e41e14c0d891e1f825cbc5730c0d2b9616c886f06aa267c4008b970b3e2b92605c361071a245444f495392a60e32604c42f0ada1752602c42f18092fd630e84d30c6d2b9643b8ae50b4e2fd2603cae51075301623e850c980715943034c01921e11522a3c42f00ba17543c3824713c2151c43f4bff85fa2f824a2c1af12890b6632982d9140e1f8216cc2d9144621f42ba8bfd865a207a16cca2305b22fc607a881e972f21dc31d863509ae13ac5f840f58aea21f2077c0ef001603d24bccbf9172e29ec0dc8979072d2fe60e482d7073d0b663298609090e21e43298bf9100221f416c86370c7618745ee42d990ee135c2758bdd05b22fee30d863497f32fcc43d8acb1101269624389a4800f001c1ad4bf7860e1b740904bf589ae0b625f9c65114612fc630d82d897df12443044bed89060cbc0d782bf00ba10bc2b681250d321a7435686ff0e7e17541c686450a152ef62b482170b660c1c5de854a97d7194457a4905920a28ea550c44115412fa61298257015a019a5ebc87709a62f5a5f3c9dd122a0e32591c569057e0cbc0d78b2297cb24e43754be38d121d025f0c32f057e29d25efc1ff040e0fca5eec8770b36168416c4bdb8a42157a5ecc5f908c92f5e27282d897ab1ab43804bd386a621ba5e8c48712612f2e1538bca979f2f343b68aa585e62a925e6c2f5028a0d1a5e5c1eb04e12f16170836106092efe5df8bc50cae2f261aa889a978f0bb44cd4bc594622efa5e1c91713212f062a585e716352efe47688ff0982069c23f80d3178220dc1968bbf14352f062ba88f4977f1d1c33d8a02977b1a2c3714bbb88c611945dcc03707892ede2f28648938f29ec18983150456271a5dac10b12a12ece17782f107552ec6323894b0b9d2ebe3d586030cae21ec308847f097e0174217887d0ade21fc1e685b30bfa25ac278847708e203dc21d832d01b2283c51f4bad8d3a1cfa5d5c6ad0bad2ea64a785ce974f11f422d8b39076a25725d2c55f0ab60abe157822c941f283c0904abf95d62afc29e4ba3929617524b5c96b0a0d2e8651988e6973f28cc42440a18ada150c575859301412e4623f84bf172218aa393c481074a0e9c1d1872713e92e76344872a95df11fc21a81ad12c50286193848100ba12fc217862b0f0a1dfc3c087830cf61c4c356874315de27842eb80a1033e0ae43434b37885e15b4315877f0f021e0c38986ad0e8627842eb85cf0a0e0ae416085b3166d2e6e31583db17331c4c3bf4b9794f60e625cac47f147d2e4e174836713ba24e45744b918efe1ca422d4b8f85aa248a5c6c43f08ad1a160b8817d0a110bae175843f0d092e2e0b8812087c70a641f14b898f3220144ae49af8e0e2d8c4d7895c859319fc04086650d9e0b245ba4b8786ce19225c2c395153e1b32264c4c91707165c31540a1858202842eb4b81883210742834b7f8832107c2e74a058b2618a4502853e96fb231c45587c512b92dee56d861d0b421ad25bcc05902492b461818ad106092dde292853e96eb09240ee824696e7235c00c800f002e1db25b8c4f10c95201e460880696df) (ReplayFast.packedGroup 6 0x150c3d583cd0c020c1c4ee80f7059211ec240895110f10b2614b838b10aa2b1407e80fb00ba309443783270f5221c443a83d707b2009405182c9085e30ba622c47f097e1422184c21706121baa621c67b0f25310632589690a1130fe220848717a22544556819308ca24e625084fa861324e41844967848e259c1844c3d819a035c3324a478bae291c1ed4b138dd616cc5894c3b81ce11aa61bc57314112b163f08ac5103e123c43e8c358aea182a613c5b311012b163f0887d03be22142478c3510f6309c3058565071621543d4887110ea15bc43f88810c02085c2178c2510de18442d98c390b2a165c61b8c09063e1d7c3b58913128e1b1c4448647048e0db45624c398c2218ac4a789b0986f0ae416082b503be2214308838b10aa1ea443888750b2a165c58c8647063e2a543c981c50dce0e541ae8888984f12fc43c8441184d30d60ef8885140e195c2a34c338ade182a617ca3310f5291625a84648717291443c838b12c92f760e481b914f62f72522c38b03be221443b87ab185e11ec440887d1862207c247848b0fc221ec06c832d00ba12fc217835710de20ec56c8199148a0492618c5750c0d30be1c586088b6b15a42da85d4985b16dc2d7895c9837149c2e24c11805600d412b4c0f805e00e412b4c018aea080c1294bfd885e159c4d84baf8ae61582439c2b107010e2e1c588808a8f0d5c437438b8a8e21e41c58c0f0fc22ff46088c0f0fc23094437865710f621f407a860b175e159c43f8521044a278c2af846f10e60c5a5d7c1df110a21f421784bf0f5221c443a81190b2620ec16882030a82096c06c83b3009e1c6e22d85cb973a0f6a08cc42f097e1844315877f0f021e0c39486ad0e86173c577850d0b6e16bc08c819f174d151e243860b01ea3094437865710f6121c305842f0aca11040ef88850c22303c3f08c110f56207c02e887d0ade21fc1e685b30bfa24c456684f10942191c231879107661acc1ed438b83be2214612886f0cae21ec25f8611181e1f8460887a910e221d4217871b10fa0e2c264862b0b2616542e5883b152a0364615881f05820ae458c896b0a0e1774600873c8717303c3f08c2510de195c43d81df110a184443e871b056a10bc25f8c110ef21e0c2a389470e86207c286857503320e541ae86eb10fe08941c582528e3721f4612886f0cae21ec21781df110a12fc3088c0f0fc230445d7862b0f02151c356881f0bae174c2ba871a975f3094437865710f610bc0ef8885097e303c3f087a910e221d42c9859510762a5406c8c1b1856207c5d7805d185a07cc53a86d30d7e1b040d6819f121e1d8c5d385b70ba930b643b87ab15d614e45c7887f0bee29ec2d98b8503322bca615c57505a2080c12d8b8f0872150260dc83b0b2615b42b3881f183621fa38dc5670b5a21fc290871a966f0ed41e945478cae21ec0ef88850f061d0c577877f0e261e143638781097e18443d4887110ea2ebc217856d00ba141c1ed8b3710fa0ed42ca854705722c622a3c6ad0ada151a609c48b0c15303e247860b0216077c442835710de304c607477b8c561dec2834c2981ce0714235813502da00bc0538068984f12d4263846501ce2002608cc11184b077c1ab8884983313f432e487385e20bbc4394c1190de195c43d8c250fc211ec23e88790882042c608860b08e6303c60c837b09f615bc1f484a1078a118a612c1df110a0d5c4378657090621ea608c47b10f621dc3d5810b163a182c60883cc982b17d45064c0f891e21dc3d58a33079a2c72606c2ef04520c6a5eec6cd072d2ed61e185a108122e8e31c85ef0a712c8e292853d0a7216841e14aed885e142a572c0e502c9257e4af889e955b11d42388193016e044a2e6c2490e7d1146326894b18110b662e68afd0c2a1922124c6c10d3a049417e824883bf077c16c886f08a20c7442a445197e60b644378ae503be114457687ab079a180c43b8b1d02162ab258ec47708ea295c2fc8195153d2bb60ef82d910de2bb4305445183be0b64437845115db0cac6064aad86561f8235cc52107d6166c335caeb0bdb303c29b445183be0b64437860b0ae60ca440f41df83be22042b3856d10fa21fc40f883b089f168c60d43d5871a2f542e9438b840620ea17bc1af085e0b0c02c838d0dfe1c0c34e87130e86049422883d483cf11bc2af41df95ca0e2c30182f717e60b64437888110f6077c0f381af1819090e1b185b705762e8c32641e7885e079a10dc6151829079e285873b0e8e1d0448989470d8e1ab40f385ad0b6621fc227820d0436207c15f82430bae07cc2c98aeb10f9113e2ae852110f9086e106822510aa17fc1b089bf0605079e28587410d5a1cfc38985d5056a0afc40f883b0436013c0f383da84372ab412d41e78baa0afc40f83b3043621f20efcae50716180c17b8bf305b221bc440887b0f5221c443a84f1091e121c3f08879035e10bc5768b1d03be0ecc43e844f10fe148429b853d0b262f74318862d0b9e111c259866b0bf6017406181e7103e0814439444f90fa0ed41d9887510e21ea45f9887b11020b6443781af15da2c7421785fd1646207c10d875f0ed619ac48b8705079e2f5c2a4851d1631086e2e78593152620ea0efc87510e21ea45f9887b15ca220417b838b090e21e416c886f091e1f840d7860315da2c7421784f309ea2ed4591881f03be)) (q (ReplayFast.packedGroup 6 0xc8442c87a510ba04546298ca314463254308842f0906327c06c84bf10ca0bec6488ca50c562e443bc877f0f060ed44a387290e8628fc59c8aef12c617743258175185a1922652c59315d6080c41c42fb897e184421784830bfa16cc2b386eb187225ac3c587910f1e16542cb890f0e861a2c35682fb15de17542f383851631328e64f857506422192650c39707320b3c0ef4c9f86420cb440e4c9d905e0c7c4324c11801a00ac608803704b614f4150852104612afe2908abe993711240878478975f2ebc3054c61828a05aa192c88d0fd60c9442f4191862e06441894c5b98b61faa629cc5318c21f8a64cc0370785325664a87f8992f18443234c95864221b2649c231001a2676033899c99230c844334c8f805e0942646c46708ca10241e24c8b8092012c18b42db84a6095c16d4c8984a600b412c4c87840620f2642c2d300c2320e100825a93db0bbc4f6490d84e22432640c88f1446238a63fc07102d131f6185838f04b131ee195889494930bb41b983150626088c10f8c7705a20b5c04988ad031629241384c798656224a4a7c94f0c55174e2c985d298ef077c1ca4c75912e194c47f4c738cae225a59ecb3d023931c61ca82b303bd31be447865311c531b656988ec98d70aa41384c6986422182633c04700960962632c373072d318e27a864a85f70bec51f4c61863a1f7a62fc5a30a8131761958896821b012c46b832110da087c111876d05e229ec0864c5b86562232629c32b18a6215a62cc32b0e9d0436086809298af03dc0cc811c98ab0c844344c5386421f8a086c10d062911661d383a308b131460d7832f1365255e2428956989f0bbc1148316989b01a40994c4b825e00ac0994c498aae0f32623cc4710420cac3ed4c4786520cb43f14c2f984a208418e881c984b0ca418f885698470bbc1d6425784a602b412b4bf181b603443f64bc986b22f2250cc2f106260ac418b80c11836162e2c585c48b1b08942c6887385e228622c6c5730c162ebc5cb82250b1a095c12c89bb044a306c2af846f062e0c6417782ed071e0eb44398201010a0b6a5d7c2250ae62ebc2ae846f0bee0c5a5e1c521040a07f41d6855e8b1b15cc30582251506011c56f846f062e0c642fb82ef0aba0eb43b982b1005a0184014825314f6171416d858d051d2b7e02382250ae62a0c5d7855f0bde17dc294831706261bcc0c882b100c2024a405c80b15bd2b162b9860a952b110424284db1775287e469859b0b4210024e7c183139d26ce02e84830249241630f862316e512ce15482ad03e1104e2098a1e8897112c05c84b2910b28f431544b9897213cc2844871885e141a3d5c2d7059e29ec04987a9820e0c621c5c10b091225420c2c135030a04c21c2c299052a152a0efc1c903bd097e050888283bf06e404940f593ba085c2f4854a81430e2c42a8ac50642028440f80f504be013c050881f1846077c44280a1103e0d5c437838504b5151e220848708c9097e0ef888504be151a3aec6450a0a174a12fc0a1103e097c1c2c2d11075097e3d5838b158a0454050881f178630bc5e1887b120a2b140ef888510ee1eac3d4887110ea12fc1c288810c22097c1ca819901b2049454a86950d3a06e40e4891d0e7e024c31584c9188a2bbc14985951631097e1c588550bfe028440f8ac5022a21dc3d5835d07222fc43ae89b30126063461e820d184a096c0f982e101b2097c4444c25958a04540ef888500ce00ac0148165152926ce1c5875d17e20e44050881f158a045415689b3184a094a1c2c397073e061c050881f158a04541c58385010e0ab45f88c3d84a60964612c02d00cd2fc60508bf0920b24146124c2f977a21e2613c657039a0e7a612c87b1787077c4428a330a8d2ef6243860b0ae60f3461f46698426083c33442c98cae2bd2050cbbd059221fc612886f158a0e2c42a81df110a1ea4519887b1786121c43c88810c2221f405081f314852f0e164887f186621f2482c483158915160f9853c859322041c58855158a0c9c10b856b00ba18040ef88850f5221c443a82c90a8a11ec243848b10f221ec2178bbd148603640fa81f717ee2f0c57789051476245c15c875f0b692f0e193873b0e8e245c33d8b1512092ef61c582e110a915161c58855158a0c9c10b856b00ba150c3d583cd0a8a1af43928247048a0b0415c8bc305c22ef25e1c0f708ea10ec0fa8c48977b2b141c58855064e0b24550c60117791516164838b10aa085c2b5860117850b26164838b10aa2b1419382170ad601742a187ab079a18042f485e10a8a309c55082470d7a244c4a38c2e95430e2c42a8ac50a861eac1e68327042e17a42f082c90a8a309c623890f0a3e179c30082c10572312418386e10f1a30f45508878987b0e2c42a85e9042e2b141938601060e1b843c6851f0bc201743d4887110ea12045fb8c3d16c61baa624cac507162154438887501ee28ec4a888790902035c1db8456988f085c30083270dbe1e2c617c30701ee24ec23b4c278a3e17a41c58855158a0c9c10b856b00ba18040ef888510e221d423d8487091621e443d842f184e1b7c35f87110e7a0c1c4ee8247048a0f6c5778297004a28ea613c1df110a179c562890f01b22e52164c38b10aa085c2b586010592309c2a642c987162154170856b158a0e2c42a832700ba085c3a986c7048a091c3a886b30dce) (ReplayFast.packedGroup 6 0x159c2d985fd0a8610bc24183010f8e23244638c7d079a10ec2f185e7053623d44bc8811034e1304286845b12d61cec3a384f1122e19ec23c854901ee0f3c08e429b890603645ab8b390086159c2d985fd065610bc25f82fb023216542cb896b05361c1c27a86f506a60dc222bc0430ace16cc21784830e561ca4356873f0baa0a544638457033e06b4162445791921f1c4b1850d11ea130456f43a198f204362b385b3021a0cac21781750aea30c449b88730a320e8444780d90e5a0ad42ea845706ba27b41898c590bee278a396c253191207f462c44578ace16cc2fe84830ebe1dac3b08917128e19ec48786490c9a2ba42f085e30142152422a845705da0f3c2808b3c8a33012439687ae8763159c08681750a32316c2ba8c31126e21cc1d883a100921cb66488c66876305d4086851918b621cc2ba89371862159c195842f090613f432e888f01b21cb462c81fd16450e86618857514462afc1d085f707620c4c38ac38f19110e862ba848313c627441d087150df21df43b685930231316e19587c718b622ac3e288c7112624dc511887311b623d417d835d13da212c39a82d11911316e2b3832b085e120c464889318b60b5c1678a7b0126044418c4c5b8a860f3427e889318a623242d985fd11b6036463e843b0bc6179c2a587510e9a1d0c3c686470c9213c41ae84710c060e740cc896318f6316a63ec8c9172a2c6c62dc8f515bf25e440845198ace16cc2fe810d065610bc241817509fa1c943958729122e251c356873f0a9a152c4d885d50792146c2f08593056a191c32484f106ba27b418983190be617e4178804918a611c44e888930e6a236c6448603073a06644b1850d0a3223d24e8c57513c60eac29b410d885e05d4106804b044a087c1e689bb0bfa16cc2b38adf0aea04344e887250e56245c4a386ad0a9626c428d85e10b26191c53284f1193631624e8c32b13a2043444d811518b605d456f8c3109fa012c6298c6f01b215d44dd8567044a0f3410f8223041a10bc2418c7d0e5a3164178810f1936112418a84f10c9e065427d850b018e024c1c083f50c3a12840cc80ef069605a403882708e5b16cc2fe82050e5a152c48b875f136217542c982b519621502396c51b0bce1cb429e4c7d8b6617f439d8741122e1ab42a589b10a36179c2c9872d0a6d31ee2608b1b0a1a179c5e0c93f0e7504364e8832b02ea2b7c61884fd0096314c6378575044a0f3451188d702192b7e4dd85670b6617f44e8804b041a0cac217848302ea13f4464889311ea25e4629881111b6069c260850d0e761cf448b890f178127464e88c7913a218440ba822500960f3410f8223085e120c27e8cb71376314c2fe85b311b6232445587c5118e12fc08c896b0b2613c44258c9b05a21cd4100830d196a28660378290861b17e4186847893a318940ba822500960f3410f848309fa15d46188cb7137624dc32e89d1084a105c3db889d1182326c08c87170b260814422854105a232c24e8c353085e17f42d9822500960f342ba862509fa30c432e82230c22286410f80a114922f1c08783590e71043608a81750aea25f451189bb0b6617f465b89d1041a04342f085e30c32152c050874b1492243c58d8818821b05d408a857512fa274410f820d144626ec2d985fd196e10bc27e8a19021a1db404282f11936112427884fb0c8e12ac3c785fb0d16146c2a54a19840a31a465a85f70bf20c3429c84790b2613c45d849d18aea288c6188873157e1db450c89d0957f27b40fe838f04a528664f180610bee32d24bec97d04460b3c63d802d04a526ee4dd817511de15d455f49bb82ea150c2b98225172e2a0c5d78abf0c16286463e855f15be26ec60d4c7d809a11bc18b831905de0eb463c8c7d00c229ea65bc32d02ea159c65b882f0b1a23ba65bc1750aca182c2b3832d022a32dc6238831144620dc65fc937197b19ac2378cb9978e328a335c5210ab62b8c1f585850cd532de2b38565157e05d263dc08700ce25f255fc4fd022a24dc55f804b044a088c10f8c7b079a232c46e8a2301b223ec3088cb7197214f429c8cbb8766164c5c84cb9840a0d4c3a280a113370bc44cd4cb7926e17dc65a8cb7040a0d4c1d880a11337043c4cd4cb785ae02142fb85f518d2096c1d880ab014e043c64d864f09f6031c250816901dd32d653d8a9f01252afe3038115157e31ec65a820513c6094c2fb838f062532d651188fb17d207f41a9874501420bc41b98312957f24dc2908baf13c628645e18abe99670bb4111837d062532c6017825a995f1d0c28684b50c7132b630f86389957118c2328037016e0ec22e5c5cb08a52eae2c98baa995313ac31d4ca7856a0e5a652c5f908e125e6329897899470d4c0504c91871e0c62634c2d700c2096a629c9370882121c2ba8573079a2ef65e88acd17730fa425085471772118a0bac17503db0c844354175822a314c6518a23192a120c64f832110ba1e9442c81751922159c49b8c69023221942c9883905a2080c60085390a82096c0f6802f0ebb019c043823082eb2ef464f811518a6328c5118c95064228fc308862b02ea0d7408a8c53064210bc2418c9f0f021e0c35687430a0e14340cc8865194a27c43ae4bbd86421e9c08a8c531946288c64a8c9f09fa12fc5de417586421e9c08a8c9f09fa05d45decbbd18d128fe652886482eb)))) (q (q (ReplayFast.packedGroup 6 0x31261ba8342985b0aa41434bef829205a25f3c4bf08b52f4e03b8290979f06b402b8122978b243c48e88849787243c51a48a58c4222925dac263050d1c763118149068d16262c4871c975f187426b8636950f11245434ba78d061a440804af786c22192509c65d0c110d36176844112a22f4456680490c9e188c49a84a1069a07bc57b49098cae2fba21bc1f703ea199a20ac8f5174e23b447f848101b210540f9820703fe284c5e7876d03321ed40a284e100f205a220aca9905da1f5c46b8415086e17bc3da841309c2169451289eb053e0d044848168886f235c1a38bcf02920ef40074415882a17bc3da85a50a7d105654c82ed0fae235c4da8347179e01c40a4800f09c2169421b8414974f23fc5c4c0d917d92986179852903f629825bfc44112622ab40c98c8d0016044a5bdc5ff17892cfe1068b3e96df065427d4a41829229025b6c5f50a6d0b6620c82d8935f17fc4d744cb96ae132a17bc48105ed2b7e1d38ade96b315cc5d74119802204624abc44112ad2aae5a78aaa935f2d3c4d7498196fe260222cc459174d132e20e84ca95e715b457945b1883e16c2568c32715a1290e1708a4284930cb41244ad589022b525a8cbb5078d2cf620f8c2c95fb106457e495f8642257a334c0430cd103d630080f4929b17f44a64b2386462f9a58cc41d16312bde2fa8caa95bf01045a84abf90122e2255dc23300452ac63ce8aba95530bcc558497f991625fa4e8c571178516d615c85b48fcf0bd43f342698b3a09a208cc62302310ec616983b08d0f0d5c5e9449f8c2e127a022c0450d0d26b622489ac920b24144274789810a1e224ddcc7311d125e61968834920b167c5b6490396b2213a441c84515ed10064698400820703840814841809631223dac62112091dde20687b4879b01341e6426983fe09a22f3c1eb045d0a8612d82a104611316135834a8973167c31a43a9899a136400c4273888223820bac59f0c7505360ca84a909f504660a682f5002a002c1fa884118d60d2a05ac11502ea04341968835065622643e988d311e60464441837305da095c54f89ed06260c545248cb311f2024c10680f7021e205c3b281a701a200741028c690aca120c05a827306670d6448042738c3e0d1c4e98638816b10bc2d985fd11a21f442c989b10ebe1d8c3b489170e86152c57684b9120614342f485e709e20ea426384c1016a240447081370eee287a08dc2f10ec9046608c8619021a05d4196883511e60cac44c84fd022a095c47c82730bfa16cc5a3820d0f221e3c35987430d161ab41868483085e159c57689b10a96046c2c9851b16de0f6a186c20310a104660868175065a20d447987d30656226427e811509e2095c139821f023208144bc4119821a0cb441a817509fa0cac44c88f3022a095c139822309e2234c3e98119196a0f341864119821a0cb441a817509fa0cac44c88f3022a095c139821f041a23e42d985fd09ea13c446887d1012a0b5c4dd825b0aca10bc08c851b0a96245c3a6875f0f1a17545a582c48233045427e8175021a234c278832d106a23cc195889905ae095c139821f1376096c3e98c4913a203dc64d8765003a10bc2b28095041a23e42d985fd09ea0b8c30c88d10fa222dc08c83bf0a7e164c4d8875f0ec6245c4a3854b0dd62d2c2f3851f0cfe1994065833301690466086832d106a05d427e832b113223cc08a825704e6087c27882d71376096c3e98c4919361d9421784830aca025411188f90bfa234c46887d1116e238424c84710876111c08c853f076600cc1de89f5084210043928729016215f44a3873f0332077c5a5850d102e131458c4119890623443e888b70b26287c08c890093a311e458e8441093126ee3e9806112f30f3464d876484e70cc446987d304e627b40fe8a7b05ae0944053835312022144396c5a3052109ce43988d30fa61d94102897914f60c640888313012617dc396827292f30b5c5544273840a0b3c1bc82b304a200bc29f858904e6168c32c83968e5b08142e385c3059e1614128802f0a7d095e46987d3044a14842b8825710e625f42ae87651786171460785850a810bee43982fa8deb03ac3b2458b844a0bbc4f6852906f211042c5856288af0dcc1768312879f0b4446987d310e60c6418b8a7b05de1d941d8c20115510bee644825303f61d9212bc9ed03fa095c53d429b8ae22f6a086c175022a0cb40868c47105e32dc14d883705f620c42b78cbf18650bee417879f09fa150c1e682fb1056121c220838597a20e142508acc85f7036417d4385926e121c2208bd1159a118c255852f077e0dc65d9893485f716cc2fe8115188e20bc14d88370c2220a4411879d0f3e209c195842f09060c0425f82fb023225ac2ca859709e613d440d87070dea0dc41d8850c86e31cec39e8741122e243c356845506a617542f3838506e10ec61ae8199035a2e1458c82ed06d2028214dc79f1446194c2b78831079a259441580d9053618ec5bd863687431894011837307310a6e2178483096a0a6c28681a70ff613ac26b86b50c36166c31a429b8b6617f421784830e761d1c39e8741122e251c33d890f0d5a116c22a85d50876178c2f382b50dd625ac2a4835d09e20f3c1ce8c5708f104763298964821b26ec196817509fa0ec408683a1023a121c62980490f7601340458a56823b236c195845701b2) (q (ReplayFast.packedGroup 6 0x11ec24588c500ba23242e388cb198a048409280f7033211e421d8ccf0f261e2c373890f13522e5422a885f11ae12d41d04ccf919e16cc217856d113a1edc32686eb0a02185422a85cb0e560ed43568cc798ae3022662c8cf0b6610bc2b6889d0f6e1a4c34c89470d121ab432686eb07b6302430a83b518ad2f565ea85d499430d5c65045c78ade171a650c8d707ca0d3c12f88450f6a18d42d188c898e30d844678329057e0fb41f783e50ad22e4c2d9835713520d5412f88d70f6a1b844058a610f1a32dc4624bf988ee11240894bd39466231255ec20703fe1c5a554c20117a51eee100803105211ee63dd808f01121c5c3dc81fb05110ba61748abc94db108c04884270ab62a0c294822c93530c7c547494986ae22322e3c423084e29b2110ca070fd507c617989490c3e07c411083e507de223432986350c6e30c42d5826705a20d2c0ae839e8443004c11082851079088632988b483e3252411081f084db135c52041f1870e187c17981f10c7213ac45288c904da14ac13785910b8e0d12452c525114907c64d481f10c62248661888c883e3187c048808f070e18dc0f88383154a21120f8c3e507de2aa42118091084a0bcc006821f1242099c0f885f508e2277c3018be89243087c4904aa983fa07ec2d54a618ca2138c31b45c78562171a4d4c387135209b42cd8285109526a6142861f09d618e42d0884a84db0a1430f82f30032052426b834b0c7207ac1368921924216aa4a4c8d7050a214a490c1fd0aea0b6a45acbf9130a3282452c1fd1291170629482f30c3e17ec30f82f3055617022e1c1911966024a110c529044215cc2af855d05e6182c247846d0bf6188466782a5010e30f22e0c52905e617c431c84a309d6006413788a50b2217041a2814107050a1661381e882f705ec08f422791b603643f841e9850a099c11381e907d6332c009800d135233142e1892106e622d2113c1e907d6332c009800d1352099c1428cc5044e22c45318287153a07cc2e188b506ba26140e4816d0192219464e88f111de0b8417f8cc30da122d61338285002622c414381e318e1089e009800d1352099c1428cc519aa224a0f4c013001a26a4133828500322aa4295862103d20a342c882a3184e171a0f4c28504ce004c00689a9003222940a088b5198a20bc1428267002600344d48019114a050445a8cd514c2004c00689a904ce0a1466281e9044e224a530ca6119aa164c009800d13522aa41ae8ccb04ce0a146628cd9184e331c44a4cd994c2004c00689a900320a1413388a5028222d4554835d199633141138373193a21944778a8f0c222f9266ac3571995284602e8481048e28440904c2784ce089c6658013001a26a41428cc51241268618f886a844f099c1428013001a26a466288b1044e309c479422799961844009800d04ce0a144d48cc511e233540098161001a099c14288b11352332c4d08cc5051a164c113852919ba101c1ca89850ee633640584cdd99aa004c0b0800d04ce0a1445889a9199626841468593044e14a46628019155216144c28cd919b710840584cd9809e158c1e4882f11ca336438889e108fa236a66cc91d0c5612fc46d4cd7953a13b266ac013001a26a413388b113420a146628161199607340e281df06ea2a9430788f111ca0a1c0f9828d0b26335441587db016a334a66ac28703e60a342c987f1065a236c669c0d9097e11fc31587850efe1b6c3948a3499a324bc08f4ccb802600344d48267050a33146658cb111e9333e31085c49997332c1428267002600344d48cc511e9299e533864a999b197450342a5854a1712665c26700260a1414688b1001a26a46628a611126187c31c826700260a1414688b10c3e0a3c0fd82f3068a0a8c1a5818d06ba078c0b0800d13523314271838313be1fc446d88e515f620ba664c0d90fed32de37f8763166a0e32530c013001a26a41338285198a23c2515c35710ad0a16009800d135201e41428aa89343088453048b58026298c16989a082c3099c6648aa5002600344d48aa90be232dc0b08901145622d44588cca945705840098cb71202099c1a1814102b228aa665c357113128ae1ab8a2b113133261428013001a26a41338cc502c223ca663c61116260afc4494cc583fe12cc1474cc3928e18443754cc18af2182a390c1ff0b4a1c8265fc82d057e23a20b0c44102c13246456882e896716746484161890e0582142c267002600344d482f300f201c400c89850a562294310818d136a0e0c25982b1050a164265bc013001a26a430f84e90c7232c62d3859f003132ae20384209923169400c4c7d86ae20da490c357112507a641788ef0ad223c20b0c267002600344d482f318fa05840ff8525096607a41dc80190b3a2294147818d124107a629281ff08c614fc273859d0031058663e8267002600344d48c8d03d2118c2738161114a00620f4c26705e6004c00683c5081610242068a25051a07a43ba8169067e17ea63ec267002600344d48aa515520d0c30f84e700f20504231840b07720a34366889318f70d5c47a48ad8ada23c2113c1e303d6089c55c88ac98f318d4207863698d7016c5254abd86ce2af2538c3eb14e1319e2d1861d0c7126a60a48623123e26a262dc0d908a931660668af098af0b0415c8b188b9317242db850d0a0e06b458c4c538c2e13cc32385c90a0d) (ReplayFast.packedGroup 6 0x18c42fd8539131e00e45d9422d8bba03642408a0f18b5078626b812386aa203a065c48302460d5c065412383c206bc19688fd0b9a15b421786430c7e023a065c22d024617f406588fb047a03241a7825f17da0982065c22d0246032c2ff8115047e08c45f688f0847f07cc2b7852115d614f4205823f056e168c2cd88471072220c57183bf0c3a24d40268bb2856f0c940648bec847f240c47f41e182460afc0f0423d8a8e2372118c0c90a8e089a0f0c34f04be0d5c0f0422d82460d3c1ab825f045a0afc0f0422d81b208b437f869d18a108b619681af071a19041a7825f06ae048c1968af303c3098447f4123819606bc19685dd096a0d540f080d918b61cbc39487050cf61cfc0928509047e048a0f0c3570196078417e8bec819708f406480d901a20d5c06583df03c308c447f40cb81962f82091c6430719032e11e80cb035e0784091832d0d8a1b0434d87430dfe1cdc1c686430a1610d4116423d865a177c1f141e1865a177c02980d5024a24bc17f412383c210ac091423b91c2205c27489008463237c2748814824706bc15b82bf057a0784196834f071208f427a85df07c60f7419685ff0192036406583df096a14343a3867b16ba19b4040867f0d1e1b2c08082310476048a11ec3e1065a17f42ef83ed0e761d1c39f89470db619ec389864d05fe2d742df80cb0eb61d6438586c9079608c411d823d08560f621f6c50907f2142a0f0c2bd057e0adc0d7832d0bbe0d5c1aa834f071207841f1c2ff0db21a6c62841e1865a17f42ed85df0192036406583df096a0fb42be8423084a142439d8747128e19ec3268b5d07c616fc11d875b0eb2199c36481e0884b13cc27a8b19157e1f5427487bc87c717f42ee85d916ba048c58c85090e761cf44a3864d07c616fc33b875902ee1a7c09c4423916e201445189a511750fb61f688e31032139c26a8b7287db237c1f2c4e909a6139440543df91fa151c46f43258a8e238a130c61f120618e2118c5db0bbe0f7c1f0866503c309840f0422d86ca06bc5ae85ff164e1a3c080805d024507ae1768316822727d417f83b30a8904361ab8355069e240440b895b04bd022647c8c3111dd019e03388d30bfa17fc465822d10bd019e46981eb00ce123c44e406780ce1ddc46b88c90b462112033c77711ae248432888c50fd6233c55e888d0b8e150c2d9856700ce0434467877711ae1944462842f0fd6108c2128bd1118211fc0d7884501120ad42ea808f0ed226a4657409185da0d12044c4250846326c0f5877711ae19445e883ed0112024456686030226267438b411383d6080412d8029052102463bb88d703d60fb41f285f1069e21dc31c87b9155213ba033c8cf0eee235c32888c503d610bc3f58abd111a06bc048808910be0c941b0806717f2180c04782b5192630f2047cbd50719019e55e832510be07ac3bb88d70fd6223432888c5035e108c048808f0112109423c847101ee044c301800b002a019c1188259056a302a490c92103d52af63bb88d703d6194c4904a838ca618d2536c6510c1126a63bb88d70c3e0d7c43b470d8cde1c324a4c1c515651dde4698357111a2f4c0f58777113b30d44644777884610945e888c10b8e0d5c44681eb119e022424788c90aea20a42c9884504060b4461585410eee0a42414c42f0ace12fc61c4427891e30d20f5c1eb10510fbe0338250845b07ac41482250ae62a0a110c48f08ed07ae4698233084602440478425084e088455e885f07de235c329888d070631c44658a6d0c060d3c12f861f045a0d140f5889c87df0fbc2e3c8cb0b8e232244ec5630bea11c21f7cabd10be233c30883ef0f6f2f944d443ef99861d7c66288cf157a217c18f85b30c22085c300856912922314170889d0f6e0db41b783ef060e2a84370851d0f1a2d1c2798afd1362175420bc59718ad0fbe1ae888d1292231455e885f063e108c21280f707de1fac20b847687df252446283ef119e07141ca82b51811330e4678abd10be085c3008949118a0b8418f8423084a244c661830701ee11dc24784170fd5331655e8c7110bd25264a48220957b088455e88c51293194432b894911ad2af666287eb065a108c2128bd111820364110847f199e223432988d706a612fc12f8bc701ee2af45e2869519ab01740904abd8442333c446865311ae33143f58423084a2f44460832d108a0d4c12f8457041a2f1c07b80d9193608cc46780910b2623242e38abd1196179c2b48289056a2842667ccc50fd6108c2128bd1118203645f688ce8b9b06bc15f832d0ada01742e68aec998b108c212848f1535329e21b871e87df0f941f683ef1016329c1ac88d6994f0f941f683ef101608843298355111932863c68cb6937326e4315422199420cb41104ca1844233143048ca1082e122c462441790be0db402e885f119e17fc170847b113a1edc2118417084a2f4446080d9148607dc0fa88c90b8e232c2d9821717ee28ec16081ad15e53286304847b198a0d74650888d119e108c2128bd11466230430388c501b21594217805d1192171c4658ccf062a0c4c07b820d194e2842667c8cf01b2108c21285f30bf20bb423c887701ee0d4c09088d70d3218d43568593136108b62118091084e17dc179822d0ac507ae0f5822c97f3108c047842517f133163048423084a2f444608ca1111a281c3f580d90466))) (q (q (ReplayFast.packedGroup 6 0x17ea015c11311e6044c2fe88ef022617fc432802b022608b40658893121224dc1a683de845b00ac1168113090e182432988f4869b121c22b83730aae0d321a4c35104bd08b60658893022708b412f8353022508f61c88314822708b412f811300561134480823d06a208ea11ec1130bfa23e4065889900560d2447584850caa307c1dc823d0a6218cc1b8c61b0c3a10021a4c5fd022623e4290802b089a09cc428832d0bbe168c5aa8adb0c3a10041dc872108d2050c064803503e61d9417f80e30db2205c164c69b140108f656d88510b46319c4c783b9080108b62fe811311f21484015844d04e617fc43582ed0bf6187c31086231202100411684e706b2205a116c3b90a4211a41ac881701d6038c3b2872110a1044e01580cb0bfa044c0eb889483c319d41224113805611342fe811303c224240eb8441090e24dc1e6895117a22b3402484ab09420d6411e8463102603ac297837083c317f42ff802b03ae219a089c11303af15bc49b4113823a23ea015c5ff0bfa00ac0f083d70226219c46e88ef174215b41168349096a23ec32981d68227044c46d8113005617fc43083d7019615bc619866b07da3202089c32d074200ac290856f059211fc08981e10cd60f24570411381b217742ef8112859300ac1d0856f07ae0b242ff802b07ae0e842b7866b0196218c3038c3318da0fb62378bc707bf0d4c12f43a187420f5c0158a3311c90e8603383d703c200ac19682330bfe04544258865115a2b2c408834911ea194c11684b50c6e0e842f98c8b17b908b6217805d08fe036419685fd0bba316c11687250e5e1cac39489470cf61a24356873f162a280c4f085070d0a0114321863f05722cd21a4c05d065a12fc1a9834887af078401580cb0bfa2254449888f01b21eb4445832d0a4215bc1ef889115ea2b4c335889b00ba12042b683c906b20fb436c86d70d361acc33a8a0302420f5c1ec8171076610cc0da853d05722d821f6c0670bbe0d6440182ff0d0e07cc41e8aeb158616742d2800f09ee13441f1c44714810f7e2b78521111e036419685dd0bbe11fc335805d07922784089c7190e221b6c487811283c3032c44b85fd11ee17f42ff802b03c221a446f83df186623c21efc8ff065a122c47484bf06a601741a4c22d04be0d0607b8bc683cf079c18b42bd92560bfa0f0c8f70ca62554478402b90a20784470802b120217f447c82bd03e623cc29085a30a7e0a44019841307850af603380cb113223840158901057a23ac23f80d90bfe21ac19681150bba177c17f86d90cf22c6c62d89f5102e12d41d988f30b46050c5aa820703fe17cc30f87651576043c0e4897e857b00ac48080cb014b029444c41e191c200ac48080cb11320784130c8eb014b214432a80a509be133c200861b09710786470802b120203642fe88f9019622641968233022a17742ef847f03c2214447e826118b61cbc36d82ff03e623cc29085a30a7e14e41d9856500ba10bc2e54261920212d40118393014907862ff886b019622641b981e1153221420f0c5ff10d6032c44c88e10056240406c832d0bba078440b8b1b0e5e19ec50041e186e60bb430f834513ae2f340a081e11796115a0f0c067050a0982015c5ff10d6032c44c832d06a60d6412f881710a20dcc17688bd1532100401582b511fa0af4475805d03c10af60338079050a0734270816d02d202e40a082618eca002436641e181b20cb42ee847f172a1cbc33d86c7024203dc18d856d145d00ae2ff886b04c20dcc54c88bd080201e406c85dd0bb2177c01588eb172a1cbc39486db0efe0d2417f402b80ce0dcc54c88bd080201e414281cd09c205b40b480b90eca002401a802b03c109860338373153222f42008079050a12d425f88eb039a05b40b480b902821d94004803500561b340f0c28705220d0420380b11369032e1ab80ca82eb1a3c05981008197032c2fe817511f6098415e890082eb078406585fd07be05d44738651047f23bc0ebcb21109905d606581d7047e307c0ba88d911d2036447285210ade14f40f983e282eb019c0eb80cb047e19444b683551022212c0ba8af914c218ec30e8cb10b4e2c421f1c32d0bbe0bfc3618be0847f122c472856f131e168c42441d781960cb42ee85df0766075c23d848b090e236406c823f13e9075e06585ff03ae2fcc43141d78766032c0eb83e311d211342ee805d090215b447289f50a4215bc35c872b15c61a241e483d687c71134328896d0782262c30f83c7869e097a0ebc0cb03ae0f1c328896d11b60f8654a840b0c750f1e46c84410a8e00dc3b782ef0a5217ec30f834f10f5075e0658387022a075c46c854706aa038c40741d78892043c23a847305e2002c32884f915ea25b42ab854f078e0f1418d85fb12ae100c30f80e3142e075a1efc1e111e60f761a7825f10a20bf630f8b5483c3032c0f0826105fa23ac27182b685fb11ec25a80cb065a17f42ee85df0916239c24388d901b2316c11fc72f11ca1b6c4248521047d098656b890083c317f40f08261120223ec15ecc3311e9098627185fd04c20ade1aa881684c319441308355102509864b6823186aa20420f0c4b501960cb42ff85fd0bba177c47388eb11da218c0f08355101e13a446c80d90902316c397823111ca1b6c42485f5047f15bc17f85a3124d08c6566804d11ca25b4290856f0c5e) (ReplayFast.packedGroup 6 0x219a3efc7df0bfe15bc43247df8056282412bc5ff0fbd0656015819504ae1fdc44c85fd11f2089408581eb078d25fe0318c4b0262171c01a825084af00ac12b87e30bfa30dc44a425792fe095c127c497158a042c3058609079a283423b85f90a22277c127813292ff095c247810b0cfe256e305844f8ae60f3212bc02b08da113c12b47e1869e028212bc02b158a11b20cac19511321f8412b892a8fc3065444c87e112570d5c48047e1832a226430681950cbd1836479834f10a225cc12f4195832a183449584970fc217f444a810b082a0f3c211870b038e04bc625893581be1d3a3f0c1950c1a24ac24b8415079e108c1ab81c7050a042c0978c4b01be1db2306cbf3032b1f840ca892b082a17f41768407091e042c4ef860d125f155c33f492b8056075a3f0c1950cb9075e4cb87e2832b00ac0eb819508da123c66041958fc2123c085860b0cfe01342ab89df063207ac2fc88c10142233c23980e5069e06540978131107a0e042e3802d005230b2494cc8b08711f860eb802b0fe1075e01581d708da19ae247866182160f3433f446d8bfa1fca0ebcc3303ae123c290856f186600ac3f1834f0fc2187c176866b08da17ea1e2c4410789133608d86610ec90ea626683a88deb038c37a49278b3e1002467c8cf06aa0d3c400492191c624261a988789207223c1ab88e291af223c1a7887891a7135c2758b24919f21bc1a888029197135c27584008d0f1a1c02584569193166c29f48c5866a0974143429b8ae214844e585fb044a0a6c460c2f118450ea626c84850752003c00b83ad126122d6242885f183d22c61d9898e913b005c00780190edd22360f9824490ef003c104485f877e0ee41fb801700320eaa422c0170032003c3a2481f99a20bfa1ddc4e70775202e05b80ec8fd72d5441e411b85de046a1fcc4bf07f11ee6024804d08e91eae024804b06311dde31b859f09ae201a3bac521040614f23adc4e5161d1d6607b89508e4311045bf84748e2f14c431947158b26321c575470d85ea1dba1e2c4e90c7207a423185a70789019e03388b48b83019c2e0428580ce0a12385c067184d1b360338a788d97019c65844b380ce12ca1d4c06707511b260338cca82c3019c0b046c380ce31da35cc067139d1a7e03387aa8d0f019c524468580ce32d233fc0671639077e03381de8cef019c4e3464380ce2e12320c06715b1003e033800e802f019c00b463f80ce2aba2efc0670d990c4603383108bb7019c458401980ce00622ecc067156917360338a7a8b8f019c3ba45c380ce26622dfc06712fd162e0338a568a9f019c4ea454580ce24a228cc067132510e603389b48867019c4c2409380ce024a215c70d0795101e20388fa884b28ac4364423932a20f220ac25f0d0e2caa1f0c5a507c10fb61ab8837082a238a1ddc0eb077611aa1f0c207077a15021e7cbc910320d5c40143b180ce2a3400b800f07ee1bca0f3c63718f218d453084cf1016167c3fe40a580ce2a64557800f0de5022606c832b141500ae2ff808910d617f447c802b106a0894052890106ae0d4c2a78898814b02240f380a50112079c12bc34f04ae097a17ec5710855095e30f835510a2205c27186390b3e169c20084f707c5079e04488fd011217fc43585fd11f200ac41a811503ce095c44c41e7811223ac0f3838707da197c25a823683cf17fc044886b0bfa23e40158835044a238413981e7090a136c23181e910e61d9417785290bf6186c30e861f0802097c1dc83e10caa2d020f3c08904e60bf412f834f113217fc43585fd11f200ac41a81e711c20454112887306a2214440b83cf05a211bc2c587650762080407582510872294a17ec067011217fc43585fd11f200ac41a822510e60bb430f8c8b0b8617ec2948765076221420f3c0890bfa17fc470827310d623e40158835044a079c12f8089069e226401588350bfe21ac2fe88f9022a095e12b88f283d3118c01b846483cf0bb430f85fb0a42149c294811308c6119401b8765078a043c1f4847316de0c6a089c4d309ca1002044c5ff0112044c0f3886c822717fc0448113090e218406c848b10c600ac40e85fd10ce17742ec842483cf02242ff8422811300ac2fe81e7106207a404488fa83d3019c2fe835706b20d4c44a881304be0bb46458a48811317f40f38113005620c40f48603011107a603385fd03ce044c24588e7090e237401588311446225447b834f07da097c42684b509820bb430f8cad1026322c5aa859f03d226d42968c850bf6112437941e78226122c2a282250ae60bf40898115172e2d64219825f069e146411288730cba25f460d85c50abe079c23782ef06321c541f9454f88ae097a2a2c06705fa00ac41b835706b20d4c41087fb103e206c176845706e6322c11581df1709113e21983c685fb045408982fd0ae608945118873085610cc12f834f112510ce1128b590ae60bb46598c1b03cd10ae29089d113c62fa217ec02b105a20cc0158113090e20ac17e8821045a288a17ec02b07da0d3c25a881f10360bf44174425897e2e54394877f147e18aa211c5fd10ce00ac40e8839089e21921ebc037006605aa089c02b0bfa0f5c089440786ae22521fcc9b917290fb623f85dd18b61ca439f81af14350f5e015822d0c150e861aa87fa869b0d3c40f422d8ae615bc4174113906230d447740cb8956)) (q (ReplayFast.packedGroup 6 0x2baa21fc84d050a0b643a24425857e0c8c1b08a8f0b6615a43708ca0807f21043f0803f0279068615f847d0341090e1b085b30c9a1e4c3c786e70d16241a0d0c32306c215b44a9842f08a206840d882430b6616bc0228671085e1c8c438873b0e7e251c389864b07a60ed410d43838c3e037c17a8145179a0d2c1358263070605940b3807909ae005a01fc03f1081055e26b80ff85ea05142628016807f11f408a898502ae23c4456832306c20afc07f8041007e010c4b340ff86460d844a981b1034222b42178243057e11442d780ff097a12dc5be415788fa187c0ab828516aa12d416c801b0df203fa163c2c7151d03fe1b08a4f01fd0b6630f8b5509ae13ac03b820713ca003a07fc32306c20afc2b68953085e21c422881a10362090c39d873d0b5e1a0c489890f0d222dec22c80cf01fd055e0ab884e858f16cc370878d0c99055e15f832306c2210c3d0883f0fbe15b44a98451085e21340d081b10b6e16bc2b786710f0e1c8c3a08870827b210409887ff02622194098842510720d3c05085a30c3e0a144c286390eaa234c103807713c9026626080db155e1154350866d087e06a409e850d0132055a14cc21705d10a5614a829901472edc18140818146020416c86cf058d29ae16f85f914d60c1204fc09f0a19261606f898492a70afc4a98aec955f036c51a8455087e10da546c42f13012a2e42f846894ff187c5154a7b8ade1dca527c41f119a0afc22847df86c22a3c2d987df0dc524d60728934930b0bd4082875a9083210444c492f879231ac35748418c1a24aa1c1c1870705157e10383c2855f157c2ad81e3055d1dde4f8861f0b4e1dda3b9c521174a157c00681e315851c2e03b816d02ca00ec253870a8eb711243b9467f922e251c2a585e1168d0e060738a4e83d70124025808b011a1eac0f583808cc3003c1e145bf8a461642098c1310b7e197c3308c3311250df60738a7a83b319e43c840f3802a03ca098c65f0b7e1984305865f021624bc32d8a8b009a2104625831903d607640c380e5070204c4016837c8cb7042c33f45bf8b7e22622eec98508ca134c3ad410d8cb604322dfca7f11f20d5440b85bf01ca037c2ee87648b7f16fc5a0825e9517042c33f8c4f075929e6226898514f211920dbc141036d29fe2a1865f0cc116fe32f82ed025f042c098812f015616fa53dc4e9156e18e253cc3e51019267e2798b5e8b8f17e44608a0c86fb171c154837d133e01dc14341d9830e07641c04a7381ca037c3b747bf875e1efa530c43b0bc62dc423c463d8bc218f42a5465f8cbe294e24788988cbf197c5294a5785da07ac580831494a7123c49545e785da0d1418982a7854e179a32fc48f0c1b197c30641b7836e0592524c011028a2a2c0494a3f8b462dda517c61914fd28ae32f8636941f068428449f18c3e18d24e5c5af0e45271606f80e50ed917764288355069e177440b49858c363082497c10f125e21ca3b9c145018d095e2d382908457003c00c89ca832b164c2d18b650bad017e072805f038604b2052c3f7014904a6112831880570efc4e2402984ae2d24014802b04ae1fdc3e981950bfe21ac08581290c822142094c7d3039e173409489848053095c0148b488253073c0de8129012608ac18c470b881213b22eec70b04bd15661df8453840e14fa014c02b04ae1fdc0ca85ff10d6278c12f80290caa08a2014c1950056095c3fb85ff10d6278c12f802904530d4c480402984ae00ac3fb85590912238423d88eb0bfe21ac08581950fa623f421787730a42114c014837b0b9a0e441c782290236017c0958037006200d40588cab0a7d08a6290810b062e155c11485dd0bf611e430e84fa8bbb1f4c2238449075e287c02f812b006e00d429f402984ae23ac01587f70bfe21ac08581950fa60c5418c85f9023608ac2ab847909e2193c236802b04ae1fdc2ff886b0216177450785070e7a243c22a80c901b604ac40b802902c91dce12b88f288a723f42ff886b13c6042c290845306f20e3c3b985f30c36187431683170802263c29c8229044a0ef4206820904ea0a32229c5ff10d6042c18c8453044a20d23b9c52102161f4c2e6839113e2046c185805f0aba04ac3b98037131d27c6290810b0fa60c5c2fd8229088e11241d78a1f00be263c01b812a88a717fc435810b0fa60c64115846d0bfe21ac0858315023615b4290842f141e114c39589f10f0d114e2ee845308aa0ecc0648a730a79283e25a84c1102e03940b680290255156612b819500561fdc2ff886b021619fc4c2837b0722312c08d83170ab208a43b2844908e6032c27d49858fa60c5418c811b0456312c236c1cf037a024a12bc02b04ae2614503846c930b00ac4aa8a0f0c1119ae2ff886c84af0654015865704ae11b43358984942f17f447d4a0f891e1fc212bc1950ca600ac12b88f506a602843f889e30bfe2192504c13508ce00bc64649e382162f1a12bc02b0ca615bc619848f126e095c65e87f893ab232c40b49d1840a07f43b2498d840626324e7c5a50b3a10024e5c0170ecd271e09781350212019404947df8d5a1f7a4dcc00f002e006439a49b589aa217a4d4c56f17b526960e1812b133b03944ccc0df0ec9265e3e98317063225fc08d499389d230ea0ecc08703b1262e02f81348fbf0afc6044195832a1f7c2ff886a8fbf1f7c4c2c5fd0bfe) (ReplayFast.packedGroup 6 0xd842dd86490f261c143738a5b07190b1e1aa881710a20b1c47944cb8c9a178c30a84ca884b007c1eec1dd147500862f582e505ce27d401086650d1a0f44594850a878313ac26b8807104a167c14643a7874e0e8c45189f50fc90b1e312834f04be1b2430f83dd05b213ac26b80ff0ec9022602087bd01121e52121c3b303e62a120c2c5f10c461884545410d8a46232201fc5230b36299201dc03b021a00fc0e18898807f00ec01f848903522264086c03b021a06140e1c65d12c9043601d810d030b00ec01f8185092a06a64ad844117a2254461a819309f60fa42698bba830b00ec312844d06aa0d3c11d82c6807700ec01f8243091e140a01dc35506ae06a4121803f091e30d440c8995082a1f5c4c286c9138a1db4031807704021c2c0c2803b0386024c1e082cb081627aa121c1a9125622620d4c243035200fc2128503986a224a121c48f084906a61aa8425091e10943f0803f084a30d44088c351096182c227814d0212012412186250d9206a41d783f1163d06a610081a8829b187c23a84770bf2193c0a6834689cb15d42d1820305b22d442a044258c1a22621d0c5230b3614e2191c1dd04390b1e53f825e855713d450740cf819e2e3212bc41f083a1932121c449020a182c2278474835330d403180e500ee061409a803b0386024c1658257078104c61658bb482070d5c476405f86460d8402f403f807e2394081803f112220b4098886306460d8432f88e91866239c02fc05f0485040e475803f807e333415540e18a8e0f345e88475032624e201fc03f055606a409888570cbe1104163836710de040c07080e9084a1d3a081c4410a8e119c26984e5161e0e84281874f020613ec5434503807200cc4f2883c858f06a432f803f134e0b1c07080e90e9e233c22084258362149444942c78352208432f803f0556269c16388ce8777244c4a38a67113d0b1e2a384d309ca2c3c0988c250882215c1d082c710790e8629581b0858f119c44b82c7112a177417a84250e9d0aae44c81a9855633340d4416182c217e42f88443088a0ebc1a283bb04d6003a1c0c54307990aae155803f0cbe269c1d040f5868a03d41a5437d9326187c274863908160e04221837d0b3e0fda1c1c40b0b550df61c0837d02c20e0c22183af0b4e167c00743078c32299c4db42ab8262197c01f81a90556269c1838355119e269c22087fd10260ec428180e101d21ce2281c4410762151c2338a7907ca0bd439c8425806600e44f243b18a5206c2183c425056f0d5440a42ab934e0d543ff41b185e625020d4c92b0cbe00fc4d382b6832b17dc1d8403f836200fc42081a90262215c1b38821184a0db41b7865f112e0aac2788645150e13cc278888f10de208442b87ad110e222c23e842f060e2254449856f14f60f240ca87410d521b5c39580991006170441e430788fa0b8443787ad110e222c2a18217079a11dc07b830711261b7c37186e50d4e242c48786ad0e86302404c8b6510060a1416c874e855700fc4478841035204c442b836710de20841b6836f0f5a221c44581150a06225423e856d055612d426084bd096e32b42c98a8d0ec61da4389874311262bb44978a7a8a0b0f2463542ab911e208423e842f0a0a0aaa281c2170a051a46345854c8cff16cc33f45038ad2187c2818617896a157e3f588928a0710bc23e85b312d60aac2f08bc0835306a40d842c780be0b1a155c47d10e106a601f888f0556130442088210262215c443888b185e036c28184f5112e017c44a847d085e157c44981a90ade29ec1e481950dc61b5c3958889147204f40fb86688abf2254447882108fa10bc286850591261d042b78a7b07920652281c841007e04c428142ab807e200c098865f108200fc1558503912e223c23e8c2f1042215c163842f112a224c2b7852114f60f240ca86e30f1e222459f864c855713c45438897111e11f42788c2f1042215c02f842f112a224c2b78a7b07920654371878f055506562b686890d5a0f4c0ca88b0855714842b7885711120aac106886f145e157201fc355007d06360228b36807f00fc0c68c7c869b2cf410d8648831b00fc0c687fa8343193432586171679063601f813110360d3414283830e660b64417413d819e2bc201fc355007d03d60c6814e807f210432f813d007e06842818a1280bf017c07a85e513b9140e2788a870ffa140c40988110b462bac10381ff0e71140e2128814834300fc406813d100a20243cc81a1102911462b785210b462d5429c85370812157a07ac5b30ad21bac02f894301e900fe01f81b0887f0bd448c41b1999a210201fc8410fc200fc420813d0262237c4c2842511ba236c2b787730b82211a02fc6e10f1a1b8c34582170ad218f4375403f807e04f442087e100be2614478812d909e0a1416c801a80bf10941b088410cbe04c44c2843f115a109415f84f509e613c4191836108fa10bc02f86e312261b8434486fb0f1a32dc1c685b70b5e06c402283d3076a2df202fc42f130a0afc30f832306c22dec53580f708ee11cc026844710960a14379805f025a187c0cc8519071a05743808bab0c7104b603b80e502da04b4275802d13ca26e221fc2bf09e20c8c21f856f14f60aac37189130df60e34282850308a1170614282d9075911462b68786855715bc290861f111229ac106855d0b820aac1d685370072))))) (q (q (q (ReplayFast.packedGroup 6 0x1865b38a0a800b0d3c050861f05da0d1c4d58aa50f3211fc06c832b000a07cc5c487fb0b1a07ac18a818b017e024c188873913a6053c1e6806104b618dc257860308e1000e000836106ba0b1c1a780a100061e9401087a080070b1c346834f014200041ae861f179a00ec23f890f074e0d8406c832b000601fc04a843500fa0a1432f80210eaa007403b808103e627944698b2502920d1c0b485f903b606245204081921e2ce4485861f0b720bfc25a84bd05be17942f488b90c720d1438f859304ba16bc2c1407d921e187c06c832b10720bb41a2807d035e11fc22a850d08761d1c2fd867b0b1e282c5e58b2e80fb12d431c858917960c4a001c34f01420d7430f8bcd06c60d941b0800300a30a14010875505b22bda010c61f0cbe0a141768a99068e05240524005921e2ce4485861f0b720bfc25a84bd05be17942f48639167a0d145a7859304ba160c4ae4003869e028430f890f01b2189442188390ce20bb41a28b89103607c465982710afa1c8c22c4001858e1a340d7847f01b20cac1aa80010f32201440a80030f261e2c38286db0cf60e34161802103e60e3415f87fb024a013c15a825b0aea2042001c1af102a2014404879908fe0cac00186fd0e7a0e344cf82c30555000e0d7834f0142205440288090f3211fc06c832b1216243c59c80030ffe0b844af80fb1472001403e82c3086a0e3437d86ff0e06244c34e87430606049458a850d03ba014425e86670cca1c7c35b821c800b036423f81af12be03f407d82e1065605340d086fb0dfe244c34e8303024a077400f81f8800720540d7847f01b20cac002830108fe03644878b391216205440288090f3206bc1a780a106561b8c07c87fb0b1a204c2d986eb0c9a178c30a84f507fa257421785670576023a000c2c70d1a0d3c0508081000223c430f865f025a055c5aa4001858e1a340d7834f0142020423f80d9065600ec044800300021e4c3c587910e0a1b6c33d86e7121e1d0c5eb838d141604941d38737013a008417c801f04aa0f741814255835e11fc19580d9024a187c17b402181b20cac51c802080031a3406c847f035e0224163834f014202041958001000b0b0c1c686ff0d3a2de2000c0d908fe06bc001800105b5000e020895f0f4900060d7847f01b20cac1d28001000600141d1885916ae0b844af80fd0e4a1cbc39589130e0a1b6c33d868906062f5c1c68a39024a083411a8ab1056a07cc0278255085e15941e942db84ae06bc23f832b05b6095c0d7847f01b20cac485890f0dc60be4191895f01f603f40d086fb0dfe1c0c489869d0e860c0c09281dd003e19bc51d85030e4630120d0c47f01b22ce412b81af06562f5c2e081a0864711fc06c861f035e0cac1ea86ff0e061a743a1812505ef0bdc19143d58c3e068417bc4b516aa21920d0c1af06562f5c12b847f01b211542f186490c9616bc27a8458829b095c15f81f701f2251448a8ad081130b1c34681af069e028430f808108fe0364195803b0602022417b81a10f261e2c3c887050cf6243c3a1838d141604941d382b5057e03dc027802103e60c8c25a8b550c6e20bc0a6825a864706bc23f85aa85ef0bb404a89288343095c18081af08fe036419581a100062d5c39787290e0a19ec39f8bd7071a282c59d84f5174d068612b81af08fe0cac0d082db8dfa1cf44cf82ab8dca090625e842d0a190686485890f03410226044869d0dfe0e3415f879d09ca1f120d0c47f01b2095c0d7834f01420bb41808081050a187c19586e303e603e40d081eb087201c4169892313ca164c2d182410a5a17ec21d8c5b07fa1be447742418ae6089412941a188fe036430f81a1096a2d5441741a188aa10ec2f185fb0dd620c4290882e81f311fc06c8b3904ae06bc19582bf03ee07d44a286ff0e021c0c34e86ad0e86282c09282ab048212d425e8cad0b2606842e880f90d4d02064278843107e06bc1a780a108fe03641958b8905b620e4170895f0102242c17b82ff0f261c1433d86e717ae0e340928303013a1092040c1af08fe1bf434a852901010bde06c847f035e257c07b832b05c203f442187a1107e242c48782ff16720bdc25a84bd195a164c0d0807d058610d41c683d50df616cc2d789130e460c0c35d832283432cf41a684ff03410bde42187a108fe11542f18a610c920f242db85af05ee116216dc81b0f4220fc0d7834f0142187c23f80d906560c04176837f03d632cc04980950102243c01081f305b6213435487930e0a19ec1c68125056a013c12d857510951aa642187a1107e06bc23f86a9096a12f465685930df10b6e2b9822505b51be62d98c1d0c9a13fe15d84ff07a91b965eb838d069a13d459d46a988aa178c37586490d522132040c8430f4220fc37e873d0f162f5c1c6899f167613d41a68081160900860d7847f01b20cac485890f05fe1b8c3c987910cf61d0c505802102490aae1558adf08a91b8e59c82ff146a17944df84bd0c921b3e27a8b3c845713ac26b822a8d5316b45ac46a78cde272a350c5230a711a36163803b0bb9197e275860d8b4e18e22eec3550fb21f741a780a10fe2187c31286c916aa0b6427584d701fe1d9a2e0c4bd069916ee128825b061e05362278603029916e64858bc2858f0b1c49545ab81b2116c1e8850c8a532704092421d8c2a244c4a383030c9216e410e45038c2a) (q (ReplayFast.packedGroup 6 0x3642dc86bf02761cbc36d8a3910ae0084096413b8c3e2f343f1845b076604ec0528b55025904ee3d7810d17be04b65b28a7480070004001889681f32804401405388fe116c28683d10249000e03e8001112200ec030800303e6223c02984b50982200c03f8821107a02bc449400d8f5e18e430e861b161e01e451289eb053e09d400a800d01e205b435c816a815f15d42d18ba280ff07cc3128233112620f45aa85a315b6319c30f8b0f157628944f5829f015e0b72029c2f9112200ec03087e308fe1eb4443888b00fe208407c886f0c320d4409687250e52244c37489470e7e2ccc5a5864900a6192c2d7885709e62bf44db830301f614340ee81ad027504b641e882103e611fc06c845b0766224c08cc57518bd03e601d87e31122018403f882108fe03e4394873f028607cc31281f1025a32b444980898c3e15d42cd8b550b422c3c0a481190e9e02242fb83d70a7902262cd85a1161e052430f8b55069602241548346825b187c0f984eb09ae029441e89e501fe01dc3a741038aea0e8207cc03b0fc62244030807f10420be423f80d908b603e43c88743020604b40a1c803034e286a096c61f014a157a081c3b303e6043444940f988fe11542f186eb0c92014c04788950b5a215c39d89130606224c106893c80ff07cc312847f01b2224c41e85a315d622542d9809d08b601fc1d98331021a050c05fc8cf014b13ac26b8b0e813b16cc2b487250e56245c4a386ad0dd6193431e8235181101fe23f80d90f5a221c22a8c590bc610dc32486f10f220b241ad407d80022262030c7e3016a3172001c001111e000c44b807f0da21b644a3869b0cf21d0c01d87e31122036404784bd096a11fc59c807d0f5a221c30c864b00c214045bc408f88fe2ce43d68887111611542f1864b0c9213d42db85af15fa14340d6845880ff208401d87e31122226423f80d905fe28e42f2885700a61e2c2dc84b500fd022630f8adb0b422434587407f85c601f6437861f0abd014e32486eb0b5a2d6444a40038002225c000888f0006014a030c6490d9e192a029c03b0fc622443d6801d9486215a001c03b0fc6224423f80d9000621bc17182ff0da21b644a3869b0d662ccc5a58ae9162a0114570400388fe036430f82ed00060bfc36886d9128e19e430b84550876178c2fd86eb112a1484449400385da187c41e847f01b21ebc00e84391006069c26080030b721a540d1401d8c3e0cc441e86250f5e1eb44438095000606640d3880306b6197c14280710de201fc45c80ff003a1bca001c61f107a1eb44438003096a2d54449400385ce0b942f2847f01b216e462086950e7a1e2c27984f5024a14343248053085a16c2000c00112060004001800586ae23fa001c001082a00141b08001058e0d74030835710da19741e7842300060fb2030c03b03ad00160008103058e000401d865d03ae2bec63e8357000730c447a40018002237c000800306aa2032001c001058e000c002835d06c20d7c43080210141001600088d7058e000401d8003000a236430f806109ca236a030c86105c21fb40d7882b057e2c8c46e845111b5001616380030c3e197c000877705da00844d5837f12de01c4002882b05a60f0431c859f100e052403f834b015609fc2dd4005800200ec3f688d917da0afc46c89450dfe1b045ff4003908e000600088e900020b1c001835d06c20d7c43180a106aa203c0108848800700ec00087ef058e0d541a788490142000c37e86df101e187c32f87c300fa218c1708005033206ac03084d7029201fc044863880c3187c14287c3114e230c44e80ff00c20fcc416801d15a1001630f832b071a32fc03084d70009018630f82850f86227407f806104020fca03ec80f0c3e197c142832b0f8610e4038807d033201fc44e80ff00c20fcc040c20711c9000e000803b0fde120400140618c3e0a143e1889d01fe279403b83f280a3167c1358288803f0b641f94003921e242c163800110920d541a780a10c3e00ec3f780d90656229c461806110c60b8451c80030f261c1433d86e716f60c0c07d81dd003e06ac02887c1114e230c22d802515a207e200fcbd7071a0494161801f1475000e19580d9121e203c30f865f0f861f04453800312be06640d5819d010212d431c859f113a052403f808980ee0a0442d408181b2115422d85e3087a19241da8b3c80070364407861f0cbe03dc028890f0c3e0a1422a80030bc601dc325876f09e20bd407f875b09ae112a030c2c7000221241aa880f069e028430f865f00761fbc06c832b0f8610e403880610f261c1403e819900fe22742cf89e5195a07cc25a85b880ff135c5f7407d871a0ad465f88e504061cb2030c84906aa203c3e1834f0142187c21c80710cbe0364195800300a312d4002cb5511c9000e48785b908aa07cc21d85e313ca192c44e84f104d9000600082c70d1a036419580030f2619ec50580f706c20d741a780a106aa0012001c00106c20d74163834f01420d54001881510d20084427400380020d541b0835d058e1a341a780a101b20cac0018695141603dc002c005149a1ffa002c35d0c3e2f341b08051149a20e2001c00107120d541b1836506c20d74163868d035e0d3c050861f08fe0364195803b121e0e9c00187fd0ffe0bb41a3864f000a10d403086990d3a1ab439f850d0a1612d432285d30c71) (ReplayFast.packedGroup 6 0x124453641c38006121c11881b188821ee430f84e9078a0b0c31c8c1f036214ac1c14003870e00a4001800080bf24ac1ab805f18f60f1c1c382570cd600140e188e284af0e1c12b856f03de238c243865d0c09095e50b800511c6121c183405f86ae31ec04788e300be02962ba893680bf0d5c04788e3092231ec41b825710da23fc02f80a484af0d5c04788e3092231ec1a7825f05da095c1e6852105ce25b212bc4411392095c26c8b730f6a268a12bc25705c90c2622087b907090c1e22087b905da0f34070895117a22b3405b84a10c46307c0f485fb0a4a0eaa17cc6230bf50bde311885e85cf11042fd862104ae143c1d442e5888227244d188b485bf13c45e842dd80520002161c2c308c90b6e075816c85b3038c075876e8593251c4898306858f0afc56e891112890b0e23181e901c60eaa155c4870e410a862438441177908763c986e7029d050e10e814305420aac3fb8029070e00ec249834f04be0d54428837d102d050e1e382ab043a0a8401483870fee00ec26d86250c3e0d544288143102d0aee01c83aa8557087449542a1843a0a7e04788e084db118c29785fa84af17c4310862304ab217c231421d86ae087412b8029070e00ec12a8a6d00520e1c01d826d089a039c26e832484db0d5440c40e981d2262a12bc21d005200141c3803b06ae2fcc4714255892e093e014803a843b0d5c2ee87f8813b139c26a809c83e3042c3fc408f878e00a404740ff828a0cec07880351571023e07f808f06aa001440b84e30c3e2c5a0f7c029000907ae2c781ef0a5905e600780190de503fe01480fe8147251c48985b70426028a0bbc947122605e40bb89bf0609079e21e8680825f15c4097405f8bfa017a0edc1ff147d076612b834c83af16bc2e441af80520eea0d5c5fd061106a63d5864283470db458141a18bfa19fa0cec48703510656004897e8317081460841898ae21dd20bac4d718cd055e014889e829f00a4444414d8c3e2a0a0a1c7d30d9210e44ce8a5c825f14844c640ff9256001604780ff000a15d4609412d8a722b042d2859d001d03fe047800318f503e62c3852c800b023c0018004813f16844414003869e000c328835503cd0016047800506ae027c47a40f3969e252c5ad409d81fe188400b4005800a0d5c41b88ff11f6017c436400598fa0e1c203800501e6027404784fd057e15a42d9834f01420bb41ab80d90902017407c815310a61b2452b80f71422048410686930d2a0c4c4a3890f06ba132c37540f9870e0f3a079c08f06ae1fe424b834f01420bb409780f301f22712079c44d021603cc52b411993da133204ec32b0139027e2458c32813b027c04e831d10d5040e1508c0e813b027c04e8103011e125c61a831d10c9040e04e808f0fee122c61a87f08203019409a409f813a027c080808f02320894081810b132d046624b8ac4820304041e6809d013e023c08c812c8277266440b412d8fa6042c5068997131211241d782230a8a312a08cc09f020712340474101813a027c127808e813b027c047809d092e29b41948c7c81f30a144ca40af8ca227fa052cc3311f5027e3fb808f06ae2fcc3fc409d865220d2047c387089a0002044c033078501f60208ba680c311240878472804318dc30f8c06803f135c1f1401d8c5e2aea001c61f014100060008897000200ec3f18891111e0184001801d00fa226c32e8899003e0084410401f83e612fc30880d90f5a221c4458893003e164c2ca859715d622542d9807f0e4a1cac4a386ad198e2d1a03fc47f01b201fa00fc4bf0c2211fc3d68887172218ac5e2877f0d2a1cf43b08729162a007c59c842f0ada0ed459e85ce80fb226c44b81f3097e184423f80d9113201f42c985950b2e022441088930aea1c542a0889507661bac0ec845a811322640f9847f01b21eb4443888b11262bac44a809d00ff2ce462c8ca680fb12fc308847f0c562f143bf873d0f161ca4047403f81b211fc25f85b90e7a06b404f86d2803b007441088990cba00866188892803b00ec3f180d9112211fc030889b097e16e43c5873d0d7e1844669801d112d007e27a81731889007644d88910f5a221c01d87e30b2a165c2e48c9718ae29d2006c5971679000e0008897001a000c01d8001112201f400f88cf003a233c44981f3107a168c57588950ad21f8c447847f01b201fc25a80a5021a0ecc22d872b0d1228da00fc89100c21f8c00f80211126208430f81f306ba1fac08185750c3e20f408c898d154a10240ca40219006223c5658890803f187c1ae8bcd003e208401f8892803f1ebc03f8893107a0294142801e801b000444b8001111e224401088990982200c006801d81122082006c00111260004447803b1122018401084c1100612d400186250fc611fc06c87ad111600744378abb05c60d9c1b4836b03320bfc41e86d90b461a6c0068b15023e081c0ff866d02ea1d3a00ecadb11220d7401d87e30f5a187c65685a1161e05241a382ed00390086000800300762244030888f0fc6036423f85b90e7a0084410814311320226449883d040602bc08180a4807f15d4312861f179a07c43a7803f040a029404486388043223c3f180d9112211fc03085b90d2a2c5444980f9111e1f8c06c85b90f161a541ae87ad1116008443782e306ce2d2c1b582ff0cda1b64347867918b2040466a40218fc6))) (q (q (ReplayFast.packedGroup 6 0x9ac143802d114101ae3e585df0622008427e8357051a0a442768263005a10140588092807700943f988f9005213f401d402583060ec41e0802111f60d64409884d00d6103c01288dd09aa21142ce88ee804b00840358593076223ec1a9887f109a0d644098311022a12d427e87cb089a2a4447c84a706aa0594308862b004a1dfa035c021076223ec1a9887f109a0d6440983110306045427e87cb06ae23e4477806d074e13b425388bd06aa05940c5834706960e3c3b88c01084201aa0c5c5f7123e00dc229406d804223ec1d8884d06b2204c1a9887f06ae237447c8311022a23dc27e87cb0f920fa42048405069a20c41e6806b00da17bc2f8853f0a6e07cc3018a43159a219a035c391071e10cc14880b1040e01aa036c3cd069a0a142f38bcd0e8a081c1f089eb171e14fc301839300da17d4556870a81230dcc04841838316204c1a8884d10fe060c47d897311dd062e0c188fb109a008427584d7108a0f1c25c418380421f2c312840706b20d4c409887f109a0d3c0ae83548043066c0c588fb00421f2c203835906a6204c43f884d06220ea40b681830392177c21983968337062c47d802103360d641a9881310fe2134188823f11dd0c4614287cb07c508fe14287cb18c205b43a2839303be081c5da419b9832062e47c823f0ca60ec201dc03b140d057e10081308043008447c40ef8982066a05cc5af08b212f459e40218316008411f88fa804300841888001112a03bc0c587cb06a621fc42680b9075201c403b807908660f7407840b981de0fb405c814102be03c42ef803515460e6a1f6c15906a90d3e1cf839905aa10ca188ca070317062c01484fd007623ec001c35306b221fc426881301be0394001418b8042237447b88af0f921fcc077800108fe225432988fb0c2212fc1a9887f109a00943bf873f0ec623bc264862b15de21c42c9859503ae30ac58c883105723022012c2850fe6000444a847f07da032447b88af0f9219cc389872908b628d409e802503e623bc18888310d0e15d4168825b03161d74129431183ea10ac56e4021804221fc47c834f06a20d4c44a881311f6213432980eb01c60c443a2403b8ca600ea1f6c7f3016a23da010c02110990cc630f86530c6d00861d883ed10260cc41ac88fb078200821f6c0eb01c6000a1abc2850f96027427384d50e8a211403b835684af087c12b43e380e201dc03c84330e8a0f761d38bcc87af077c1aa826302b60a321eac44109121192051c36d01450f4630c8960878f187430d88448337066c28443c5898228a200ec62500390f0632988f887770e7c1cc837b0d990b6e03b82da8763000444a43a986aa05a21d3c6230c4221121d2c4b316ed0e8e20a8423050a24d4142816d02ce01dc0a2874e874314844fb438d8052272401d4385840a31a2192c449020a11d208ecc4b1899038646f811d12ca23fc24a80e11866110419280e7038a2822070c38718e6125422080e101ce0c961ac8814863b2ee427d430987ee0064007801707560ebc23142e7891e277c2fc8a0c84ab016c127c2c1048d06c60d884db0ca2095418e41b18c1615bc2ba8309049e06c4410424f849e0b9a184c3cd0611070e30c8b868363224412787e30906225c243844100ba0e1418085ff064e0c9461f886f0792278438c87130cf61cfc0e1838d100606c4509438d9402069c0648a45144d070e12783850602070a1c2c4870882215c449896d0a4215bc18483850cba17ec46081e9077e18c429b43898b4a16745874385849e0e144b683cd061230fa1c2c65d0c5e09521c1c65d12ca0b72192c36709fa0c0408a8c3f090e11041e4832481af035c567437f8916121c16e437d81720d1a1b2c97515510bde31082f686c70b0415c895c86c318842fd435f850a01e4038807708661efc3f3835b8e3a18fa1abc26b0bb60a321aac1df04c631221a6c57515250cbe32882dc84df09bc1a2432585921c3c56e43238c9205fc323431d8c6e18d463c84d30b362c3a188c63b0c6e18743654307890e307a14bc917122616cc2b482171249086e323864d052e086a172c001161a2142081c02f0205055e0be815685bf0744236803a858f119c4da8464857f167435042b78406043214fc5a7124d095e0fe825283f3121c46c41ef89ce135444e41dd83ba07e20f3c16b0152059a0bdc2e105c621520bcc3f7002e05e20b9c17302f506964e78850833b184c25d81e682872d3c30888d481db188426240898332280a02fc40d0111007e2f6853880070a143a24001878e017c001844d000218940a18115070e187c00f8a2b06aa08ea00fc61f0882136c24289570c72118c0f4840b152a287c27b89ad003e03b2001c29f0003017c000800317e60672091c3b10621000e001805e8003000402f8143022a048c0d281c305ca0f1a0e1c487060d0696243865117d6136c60f82550e2d048e000805f04ae0e1c0f788d68003017c0918bf3070e00a4000848706aa1fec0d883c68247050c0e1805f063a0f1c191848703620adc0d2832f057e0e3438187430246120c1638aed07920b7a191c08f11b50c765f9805e84ab17c430d861d04a90c464a082f50759070e0a1805f06be097c0e1811504ae121c1728bf3060f30cc173c3cd187d0b9622084870c3e0bb44a08521079a0c1c26d82e484af00a40028387000219444b988468463) (ReplayFast.packedGroup 6 0x21ec46c808f1122054c424835b001a2a5c38e889d0b4a2392006c849071e0032194c849052227ac03b81f90651065e2078057048e1af414b81a101ee13c40cb440f811e06d451d82970d26280a1adc34f0372077c1f38375072d0ca6424828500ee01c43b7804906b5079e0ba815f105a0cb43f7832903ce26f41d442d3891e196a0f3c17502be20b418f88630652224419687ef1092020c0f342cb85a60b2c023412788da088c093898287530d64407415f82be203c19ec35902e9057e424800111220b440a9830510f6057c1cf800d0729057e424828503be0d540a2815b02be1dba182c35302e9079e1a9887a8097212414281f90ede051404e81e70096059a080c26b0b3a0a3a07fc1cf020100b6247842a801b203c02481c906ee0dd4142807101fe00340b28a4906761dbc55c8a9d005a336a006c0ff096a203c14281750c22012404a837310c60d743128a7305b21fbc46c8a7111d613141d48337067a00345c78593081e2a442d4862b09461de44a386eb02fb0c442fd400d86420b8406481750c2217fc45387c103e600d417f876f0da21b6433980b7017a244c4a386790efe0c1452f86490c5605f4278800d08e611ec5a943a99572335c01a809281ff203c0248071050a07240b683a914e60b6407f44c5800226ea0bac17511d50e6630f8c6506e6275c1cc82cf09890aee15d8c8e8a530194099452780da0132290c049068d14661068a6f060514261c787a9099907e6179870c82eb00a447681f911b205d40028ad282eb23b4472817504be25cc424417586a2212440785a312e232a40ba861b113907e60008c6d089a07e4304431d944e2f8c56e42a1863a24dc2278487186a2594150800118e50c762438441126e25942808c35089e1c845e88109000231cc18e450380b2292a280c487126e113c4a842d786a6140444040f585ae29da00ac01504ce0a1407a450186b22054142884e81c323f407087f48777012402387890729000e00183ba8043000c010418b8006062a1a7c003069d0f5e00183d68753000c1d442df80060b7a1aac00306a90d7e001835e8577000c15d42c380060b0a0b0c00302c113fe00187be88db000c23644e58006271a033c00300cd133600186cc8997000c36144c580061ae225dc0030d3d125e001868483bf000c0ef446780062eca219c00317bd108e001842287e7000c37943f1800619021f3c0030bbd0eae00183aa875f000c1f8425980060fca0a6c003075d024e00188a8811b000c2ed408b80060f9a041c0030bb101b600185cc809b000c2e1404b80061462024c0030865011e0018092807b171c0858c4a80770c441f1853c804b13a44ac8b6b0c75004e02089c2802313d433e85088013180c21c400380061f4c0098011001200942ba8734804b004c008800900da000c025804704b20b44398400380061f4c0268049090e2542001c0090026004401e808d0116020c4b7846707860094009800900221f4c329876d0c2205343b784bf007617fc00d842f08fa022c02680490e6a000c2d9896b0b1613c4301847916da164c249c94f17f9119e00980090022119c3b387d3091e18243e9446781060234045896f0012004c00887330fa600ec233819b0c02085c2b580d900760b8402e801300220024000874f064e05343b78493056a091c35e86c512261a6c0a78a211365124e193839f072e06641ae8a030dba0c0a233c0130022002439a418393b216e435f40038f8e060c00141eb8a8607aa1d0c3a10005040e2a181028247048c00140f98a8603e2097c12f0005114e2a18a56855f0abc001445194f6000a094c12900050a6e14d800283130624001422d845a000a153c543054d112e562800285fb0bf4001443b9586000a21ccae3000510d64c78002885b3034001442b9866000a212cba50005108e33b800288432bac001440d8f0e000a205c53b0005101e4b68002880b155c00143fd8aaa000a112c22500050fde2a1857887db154c00143e38ade000a1f0c57100050f762b98002879b150c3b8422f8a8608ba1e3c56300050f062ae80028763156c00143a78aa2000a1abc52700050c462908002847f150c2bb42218a8615ea0cdc9550005060e3e9804d009626a201ec7c7007a16943d1403d8026002400880250fa600f43cf814d0116013402580470092162c0c1860304b20b443d14183807a1e7c3e98c310f8d05363e9800114661eba01ec0130012004401287cf07d60fa404685c50fa6066c01e8a330f96022c27d8182807b00f41108796807b1f4c01d808d0116020c026803d002600240248011064e1f1c02e823f08f6121c245877d0ede13ec2178479172617d421d8a69029a1f5c25f85cb076614fc0f98a42847f1f4c045804d009228cc2c542218fa6022c02680470092261c27d82208337013402585650ad215843e54183809a012c02487b081630174553406b835a143201dc03b00da01ac3d3804b00260024024801106a21cc439c83170be602c432f86370972135c1fb40b18ca61f4a036c01300220024012406b8fae0d4c01dc7a7011a022c041804b00260024024801114d20bb418d8373004b00043a7400391f20ec40018ba08043187c2ec89ab08d9000e01287f30076101c47d800300420d6440981c506a621fc426831102ca129c27e81b7050a05143a2806b15221f2c2ef840f108a)) (q (ReplayFast.packedGroup 6 0xa9411980f50be6042c039c317062a0de40f1402383fa0dc405c82a503b603d430f825f168a08cc30e861b0c3e17cc31288cb1952070c01a8151084601cc01141518c3e17cc00e80f1016e08f2011c0850392008c0b480df02a1070e42884eb195201e418340b986e207f415281db01ea07cc30d861f0c1e17bc4d0817b0412097c47088b70fa221ac1a88817119623f40d180b901b21fdc12e807910a102e6002856d08fa00a417f86d10db2244c4a386b30cf20ba40e18b33167208342d680b90a0a0f1a0f1c1e3045d0c361128872854b03d4186883484bb032406d83e4841303cc1ec41fd81ea187430d85a1001e00642d1862d041230c450f40f581ea16840fe40f583b603d40c8861d0c3617bc29f863b081219820c8c653065d03d630f825f01ea0d9c43583710bde187450f84130002226430f861b0be62144148828f07ce27a40c840f586e217bc30e8a1f0a7e14e42b284090766104c000889903b6238407a861f04be0b8c30d860f06a218ec40b885111fa08840798291051e11f42178393054a09744f48169078e04dc1e4833507a61a2437643e593f6205a07ac1db0c3a17bc1f2815f143e0dc447e853f0a720e84209840308120ef42b2863b0702187c12f861d0be203cc231886b01ea0d7c08c847106f60cc2231c42f0b66070c3c786ad0baa0ad4148885087cb000430e861b0bde2264587857513dd07f630e861b0bde005c00c800f075614fc2d1888281eb03d40fe430782d605b44f3823c83fb17cc29341db8916186c30e885f0bde0c1c24684910c36187442f85f107ca11a40fe8463060e14cc31d86f503b60b920fec1fd09230c1c40b41fd8c36187442f85f107ca11a42f7830703fa123650f853e83fb07f437a448b8c3e0d22183c61f0142186c30e885f06a20f9418344858c3a186c30f880710f21684470865319520d4440644638c3a186c2f785370a7a16842d1801910ed032e25480ca883f12bc25885fa883b000441e441b8382011a20cc4a10952118a207c441177505860b0860887bb05cc30443d983de18ea1ebc65303350b262ff82c8816315ac05840a38bfe028a0bbc5ff02ed0f46241850284ab15b412a40f5839e03d20e1c5ff03850ea62ff83d085bf021c16f438389fa19621afc4fd09310d6e27e84ee867b13f4276433189fa13ea006c51700190cae28a800c83a3074400641d583aa00320ddc1bb001906fe0df800c83830704006432989ee0032182c4d100190b76267800c83a7074c00642d9890a0032169c48d001909ee27c800c84ef144400642398a1e0032118c4d9001907e6270800c83df137c00641e789ba00320e3c1c70019072e0e5800c839b138c00641b18a2600320cbc4db001905d632b800c82e7122c0064161892200320aac1cd0019050e328800c81e719540064005800a2342012c20307410016002802507c6231a012c02901e61fa40a1815502e623540cb8155004a00320a1c0050336231a079c005005a231a047ca230c0e1944047402588fe0092057c3dd126d00960aa800d0c4a12fc5c0873b128e050a002c8c7000a234401287e9065a0cac413888b1862233432b80b500190096002841f083600a40128827119a15a405788d50c220584079878f04721a42057c00511a20094413831f10ba0e0405782d2804b109c468400591a200940028827084e231a002c001111600142b5841f083600a40b0878f0d161534106821710ba115c1a9887482c318940a14025804a00343f48005083a107c20d84190052058441384830ad601741ec870f128e325a0b0c00d11a205d40cb841d083e1064014847f02c1065e49b88be82eb15d44634161897e18444b54025804a0556468865702a9009651888d0800b234446a8025000a1fa42418bf3001900160b088d111aa05d445f8a33000905d646886511235058601288d111aa00340b9847d12ca22fa0aac0011115009646a8025117e055441388d1118e0004445815f8ca630c20aac8d1083e106c20c80290ad600143298a070fd2036402e83d90e1e1c6448b867b0a9a280c0cc821710ba0fc4421400591a200a4002888a804b2354012800d04622342012c8d111aa00a427e80250e76251c0aa80250e76245c25a88d111aa13f40b9841d083e1064014896b0bc2300c0af4025804a23520aac08f169e0cc40b04025883a1064283873711a213f40b984b5083a107c20c802902aa20244ac80250c76183c2c98567176105ce329808e82c3186443a415f8836107c2a4408f8002023a04ec28502c20b0a047c08f07062262047c89905ba02361bf80818362224a025c17318c500360ba835310f60d644078001112223940068849009607bc04e826b0b3a10cc046828880970034424828505b20d7c0c2816d0096081c0dc81df07ce2ed2006c30510f62364424808f1122020419e880f06b600340af819707ae0e520cbc2770119057e182887b11b2023c448833d101e0204475832902be1084472415f867a203c424830510f60a1446c88e9011e22441ad8393011a09e41f3814102ca29cc3f780c902de0ad400681750c22079c0af882d1186229c3e08569054e115c43182e10346085c54481f703ea065a040c175075223640478891060a21ec424808104f60232040c30510f6103c42481f900ee2364047889102a60d6c00684cb04c60204143440f860a) (ReplayFast.packedGroup 6 0x213c04f8853023203e441f87a10422211c20e847f097e18441a980b5005203641ac825f0ffa1a1c22b8bc71036083407b856d00ba048434986950d321a744a3890f123a2f1433a873f00222ce42648595000a091a108c84b013e214c1ac87fd10a204641088381090e110449b895117a2044419883f50956106453e82c7006e09b2108c3e3126d07ae108899083bf085c12741c187c610d204fc41d109621440af881b10a218940ef809f0ffa046407c884f065a25945658846813f007431a863709ae166c04f411990a22e7c20e40f990a207ac07c81eb109e077c0e088470fba046440d8851109600b430884bf107e1e842fe85b30412165c2ca838108fa10bc247896b09e2315c23b8a9b181203dc41c875f063e0a5a104c611092507ee3c086ad17f907ae201885083831f740e08a0710a107063ee81df03822144000883d03d605d424a8381126225441ea819314fa0cc20f5c4950856212a0efc2e510a50706073819586b21ff20c3c175140d0466425842710a103e60ba841c81530e0464d406f906a061c0ca824d06c608a403788e104460704480885103f629541ca8441023220d4114822306c6077c40b8195049a087c05482ed069102a6100848501520cdc396862d01f217ea0e0c3df06e607020eac353072a0dcc12f406f80de2404167806f1202088c0e0c359072a077c40b406f889a087c111806f04be0dcc176861f099607541ca83bb01220d1c05481c104e20824396829103d6107c14f4209840623ca0e0c37305da187c1f583f50b120d6c31c406f91fa088c10681c106ba0da41b581d5089a1fdc1c0835f023201bc54f81110bf211d2037c381085e159c23f86190b6600a43e888b7008e0254104806f088e11c42788b4712d62ec43c783350d1616042a5406f90a201bc100829f05210706226822304760dec18781c107020d7c23a847709520cc211dc8fd0ace0754217845906a204642c98817155221420eac0f303aa106c1ce4229906a09341b1823b062601b411488f310a202fe10180bf0e5908a61b9822904bd08ee41a824d05e20bbc08d82bb032a0bb412f8c89047e17dc4e8853f10a2168c11441d583aa03cc1ce41fb86e6097c171861900da0d74480844d11fa2cc43c986ef10a20d4440b823b039201c40b682df0dea04dc0fd88c485bf13a40e48c7e859f0dcc1ef42b383d2202c232424d906a0d8c1688850832b06541b1424b86ae16420cac83510a206541f088f2832b0b4411282fa830f20d40018362825300040018a530006042c4c4824b0e9e018c0148133025206540c3822305be011a094c10b13f204a42fc83811419092e0018873044a11241c08a531419049e0318c82820f11b41c882b280cb194c30440038216278c4c180031312097c23681330256123c4ce8b44809b05d430440038006092c032806d0631000e0268003059e049a026c24d009a088c083846d021614a4242404d8a120944032806d020e0132126c24d00da0dcc1c7806504be094412d821f061e180c4d28b44849b27e4083c24d020e0944093830b072900de01b8466820f13340de824d020e04ac22280e505a20bb4203883a888b0b4417782f10e610936222824d097511160938063007a123c08d41d18236108a0dfc1d1037e011a0a6c44502990036278800c891703fc0244455886e02e2167c2cf08d90df605d837c86070c4429c41c181e6000c22a81c1099a0e5a14ec35d0092297c3248303012a15fc14e8b188137047c04d812084570e3411543a783ee035451c439985a215d4101828904a60f34210414b85ea14840a58046866f0b5450c40ab869e187c168839914aa012405480ab050e094412d854f066e0f341d385fa857b11fc25f80d919a6179415e8a3c849f00a4528405780ae093a242c06d1502125a214c1970c650cae27884290655072e0e5804688c701241a244599362252c574445580da0754001432f82e6181214cc001111d08ae084833083fb29d45858adc83b70b0419740bf814e094204dc09b0369007600e80bf02e315d404740f5864e2e4a05fc00103b602fc242888e817f03d400e81db032207f431d861b0002187c05f40f58c3e007405081fd0c3a186c32980f50d6a32a45a640f583fa00744fe81db0bde03d429b8409003d03d630f801d014207f44fe865301ea07cc30d856507c605c4503822b06a21f620b8c61f01420b8c25a80d9065a0bfc36886d90dae244c34d86790cea0a640b8418f821e326c063818f066105c602e848114060484122845501ae05c41088ade882702d4565440786a21ff2201ca070fb90f960b98406803b00741b1c0011131001600283628437001410d43d9800a1b5203fc00500fd01f6002807c878f001437b4371800a1aba04cc00501310b1600282c4866b0014391432f800a19a218ac00508b106d600281b4860f001456842e9800a2d8a152c00512b909760028662845f00143834209800a19c20e1c0050d0505ee002871e817300143364023800a28ea00ec37100460a940ed81fd01ea187c05c801d168a097a00ec20903e6187c2f98ca9003a06640a881c301ee08f40bd89a105fe1b44489825f053221aa0e1c25f11c21fdc171832d08fe207a0a8ccc911c102e601182a501ea07cc30d861f0172268412f886b05321b7c4858a3906a20324428881700f2232c4fd40b98046)))) (q (q (q (ReplayFast.packedGroup 6 0xfe3ec8001100602943fd8815100a1e64408803f07920b5c40c8611000a05d41f240a5814a2042054c74917f902961dd80a9014a057c40c40a982ea30c2052c3bb014a0a7c2ba83bb04060294406828904b600a425f88150c2216cc61a847b085e20a44b58593053a13c41a688a5005e02a439c42ab862210ac0cd8009055610821ddc00110050ec6241869702490d06308893a839f0d4c12f808385da108c0e78082861f07fc187425385c221a205bc341014101a60058069016d078e0f1825286cf006c41942a9944e2eb44d942a385520a8c14342ad8c360ab2164c36705910dc65c9825e86270dc429c401186260042019c033002102fe05f8010874b1cb400843a18c1a00421cec559002102ae0558010820304040084015802a0042165c2cb00210096012801083130624008439988160042010c0210021062e0c5801085b70b6c008434f869e00421a6c34d00210e261c48010870b252400841318262004215bc2b700210afe15f801081db03b4008412d825a0042097c12f002101460288010850b0a14008437b8f7600421b8c4b3002109a6134801086d72a940084369990a00421b2cc0100210d862198010835306a40084357971e00421aac7b300210cde31f8010866b2acc00842ef87ce004216aca1500210b4654e80108107020c00842cd94c60042150ca9900210a464f2801080e301c4008426584ca0042140c281002109f613e801085070a0c008427984f20042147c2cd002109ae1358010851b167c008428b8b3a004213fc27f002101de03b801084cf099c008428985a200420f2c1e50021098e147801084a70a2c0084207851a004203cc079002101d603a8010840b169400842018b4e00420d7c2890021049e148801081ff168c00840e18402004206fc2070021033616a801080a7033452c401b91fa0bbc1c380530fea006c195881480a723c418c8815070e014c47f8c7500cf098c5d7890480a70f7c070838700ce037c63a80530269038615088de80371fd41c3801b18ea281a00dc0e101be1fd41a9825f00ce0e1c0088975050a252400d804901ca049c30180fe81bf037c61888f081bf0e1c4ba801118ea18440ba84bf06a6097c0a28355072a07541bb837510d2292406480df017a1fd462a81af0c56164c1cc88f0835f0b841ca835d00521de43c28913035e1b6c30182ff03e6094a029c001112e0364014817508fe31d425f83350ef21e143bf8783122619ec394874318b6116c2f583b311e215d4102853d070a17dc242886918aa014c0cc897504a50cd6308862b0b260d94008432b91fa0cac50388fc86570d6463a43198002225c1ac88ff11fa0b5e32982c684c732a431a861b0c3a2da20bfc2630021055e0bf8156850f0a1c008425d84ba1d5c2cc409d813a004209ac2d7003502de09980b7026902760f3809c862716742d28b68861f0e9400842419812095462b83710481016e2178c6b0582016c2eb430b8fee0c3c329830a861f1fc4163c2c700210c360368396861700043f142fd96aa0042019c2070a7e00cc396405b87960114384805b01f208ba16ec2dd13710bee000889285df000444b41ff83fe004200cc56d0fe9003e00c800f002e0eb2172c35d072d0b7e5638c0884a7146412942c7803a25c2101c2030021075e1c3844d06b21f643f687e30fe21fd40eb8829053f0a7c00842bb889e24da158c4c3170507ae28f81ea855f0fc40084225861a089417e41d78b2630ac0084005897e120c56e831d0e221c4c0cf891d0e7e1d8c264862b10e216540eb84f3000a3022156c4b90021091e25f86110ada017424182470d7e1b14360891d0e861d8c264862b03ae3022155c585076100fe1f1803e853f15d416881890406096c017843a853b164c08fc3990021034e0d380d3078a2eb408f4271897e18aa137c6110efe1d8c3c6862b0b9e191c25a832a849b00441f38394837b02140c9c33107d212842074085810a06f40c9811c84870ac415683c0847f05d41ee423b85b224c20e5c1cb0a1908d62798c168397127428541bb8376072a018c03101e1088e4bc87f683db07b43fb421186ce1162104c06f10d5065631082f304dd05de0cf836f02ed060622082d908c905de07e817709ea06020bec52505e617ea08cc1f31409040e00e817c81f30ffc1fd83da813f0d5c1b04011813e214c20e8011032902be0d68022807f0c441d88439055e16142104011802203e408a88510422206c01f8847020602bc1c082aa815f00fc42380af10a1040e0528850807f027c42988510c22004441c80f90642213c08c84bf01b2212c01f82bd172208240f983b3007500fe08c809f10a6004441c80f90642120c06c884f109621442ba8223128e244c41f87a1097e0d4c12f861105c200a42c985970b2a0a74452810303e600fc2dc86950e7a012c62989ae82070e8429c85410bde040c5e68730844712fc36887250ef228e45f38243110908464258851002220e417080f90642213c04f88530c22068c10888470232120c02e84870882088c21580c907020b1c4a88bd107ea08a60c9833084470c841708029090e10ac10b83810eb22fda108c011107203e4190884f013e214c08c8851107e1e8423f80d9109610bc52181f503ee0844011821f962a2eb4577421180ba15b419082e1005204845fb8699042e08d41f1840c8023) (ReplayFast.packedGroup 6 0x8940da822b024203dc526835d0dd62c4c3c9878b0c521b1c48780d718b22dd4009422b8902184434986950d32251c48786750d5a29d408c8aaa844b082c34989470645082e240805d1716280a0dac2b905820f1c0da86eb1886280a0fcc14501d9066e44983e3011e066c2158c1902e505c644981710aea07e20b8c171183230c20fccb2d0c15059601687e282a7054c1ad407b82a601ea002c165000905a60b4800482d705ac002416782ce00120e6c1cd000907c60fc800483df0c1400241b983720012038c071000901de03b800481cb039400240eb81d600120acc159000907260e48004838b071400241eb89d20012071c0e3000901e603c800483cf139c00241e389d600120a4c149000905760ae800482c7058c00241418282001209fc13f0009056e0ad8004828f051c0024145828a001204dc79b0135060e18f818280c30bc403041df86da0a52026c0f3009900ce07f803281a711fc06941298252089205fc289017d01ce0018072814b07fc05241d58bfa07aa0e3c1ff062506fe3008932837b0cb41d340b1864e02c20dbc47f0789064e311843e826b188409a418d863e077a00ac2f30029035e24080d6830f000c4be41818c36166c2df416d840628b20a1c11104f611ca09ac26b049504ce22380c8823b00b447941158e3a0012083c16d0009032e0ba832e80b7016c18c800480c3043c220841f0196031c22f806081cf135c00240c985da0be2056c4d50009021611889cc810303240688069853a0602033c1bf05a61392032c2cb01c20a1a016c48f0059016e3298066809b0ab40f782dd0c6d00b6000805b005a26ec503402d80ca013401682fa809b016c02640658102016c0008065030e224a032c3810002013461a80650c1201a413b8a9a80cb208442b8c2f00c901a661a8381071a042c1738389026604741538087014e02b40f1406586b22e4c002886f050a071c1c6832507121d3c07280df00ee098c0b681f906a9016e040862500b63064304405b940e01940408115010a00b422588f10f8a22ac648882f020e16dc2d7805b0b26039c1a9835904be00141428069010e0d5c03880cd0996082c16a8ae480d30a140248069072a1cd417780e5036d016e23e842f097e1844315877b0efe1e0427a84f30e261ab44c0805b0319041e21784bf0c22041c5d4862a820f11f421784bf0c2200042cb8595005225ac27a84f318ae08bc2ea87090d621d8c3b483cb0e261d0c63583590366258a042c06501020e0408385b30c16159419285fd097e1844000811508fa20a421785930b2e16544b584f109ea13cc2388477194a039c2f88109010a0bbc4b18135115608bc358835306b20e5412f81b3012a012209ac35306b20e5412f800500920a141ab80df07e5041e1c0806501020c94308800106ce006c478824701ee0424085832b10d2001418f81df0dbe24741388593026a037c03b82ef024d02162d986110e761d044a386ad0dd627cc2ea40818102019422681910c110206000889b11ea061c47f80011136019401685b3070217f445d87d5022a11f42178427048e20dc07b81f110da085c18f82e117260a5c1278aa10d4a1af436887250e761d7c37085e10a3a16d43c686eb168e08d41b78099048101960c98495010a02040328193092a050c0428081020e23fc47a842b070211045e88951064a2834084802b066212ac3b6886d02fa0c7c1b840818002020444d4193810a00040c94143810a00040a1819398de281a0a1c085000212540c9889b1042256c0a1850104560a8a0a1c1431235064e0428193092a01920c9c837140e12540ba84270a020a8c0848192810b123c3128001010a06f444781d503ce071c1d141d58c4a0f3a01cc41500720f3a0dec085030d041e0ba891a810b281c0428107084e236a083c085020e10ac46d4107810a20ac46f88a30f7a189460c8381048e03dc08581ab10c103a617781d481cf071415940858c4a306449b844101ce02140de83f708e62f44084840507da0d4c177825f020e0e5402480e9191a0d640dd410788da05fc083408581ce10ac1c08bd1010a0cc453e8c2905670d6400241b780ee06da151c2bb17a1039e1ac8353000a097c1c280e7091506ee0738004813b00140a682c28073079c142809d05860534075807705b611ac0dd803905450aae00e82fc8537110414d429d83ce00120aac155000907be0f783a0800b001440b421b81e610a2052cb7704ce0bcc17b8463019a06ba01fc2af08da0de41478396800b029401f821b0c0e0fdc0028819007e0b1a10dc03f0336204201fc0051032194c1dd4005902202943fd8815100a1e64002803f0002200c2478a07070205d412380f70356042c3ff41ab8b661844014831f05c2085c14b81df154206ac35e875f0ef21b8428e836f04aa3024158878d18ae086a123c47508ee111c0428330807f0eec11f8611000a00fc40688150b661f640148381085e120c24389310882254427882b3096a25aa01fc815000a16cc30880a50ff61f641968029100a1e6423f8353097e200401f87ff042e10bc414824712d6165420b403f88ae0dcc1768bc7054e043c4ed4005814a1fec40a88050f320f8c0cd803f005a1f641dd82ab02ea0f2449b8611000a203201fc3bb07c610ac01f835301be07fc400899b0e7100fe2478937007e20320afc1f50045)) (q (ReplayFast.packedGroup 6 0x81a0cbc1b905dd06460568468829f0ba4109814e82c70d641a981c507060d3c12f406787be074c41a83350512055c1ba809f00cd01de0b182ee80cb041c0b3807900ee05140a48401002a1d92022c071031a011419d806482e30984480415980f2056200ac621002905be038806c82c30a240ab80ef02c105760ae890082c3041c235816700ee05141d5415d81e605840cb823682b31ed410a40ef81c603ba0abc099059a188c3108079080100de5ec8037183d052e53e8013802611c209dc48300b206b458483d0827332cc17683350392125a092c059035a049457f83da8267011c0bf8342811f023c41b411d82b60d0a077c0eb0ec9025606682ef051e05040a5809500090396144819a81c306e411540d784b202ae17a81f8813f039409d409580ee1d92048c127035e01c403b83cd07dd01160c68b43020d00fe000800d113100e601c803f06b223d201cc001007e23d41058191008a224c055803f00720e440e481b9008e05fc1a1815d02b2151c1c14039832202ac01f8383008a224c01c8157015a079c4dc862104d602444328171012900e6022889305e600e43118621137201e40f3816901de027a04ac0451126091c04a815701de059c0ca8149137102564498045048e02b44dc826b012a0d0c04fc14104990256022889301560ddc04a8331054620ba04ac893008a091c478803f11ea18441ae80ef00921edc0568071137200142208339013d011601f88f50156236c44988f311e2064408e87f1016a0d4c12f804507220e4c0e481b9008e05fc1a1815b050e08041034045812a011417681a8808b025405588db023a1fc447880b5044e00fc47a88ab0f8a21941ca828905de20bc0b7804508fe087a022c61105c2068c23f8029026601740298045160d025608e82270fe223c446d80ab007e23d445587c506ba0e3c0248373012a01c4432822901c220bc25f80b506a611fc3088029027216dc32487930f161b9c48785b9029e316406b81dc827312fc308847f033e02541208139045a02cc1b480f0833f067c27a8c40827312fc0e186a3027207642ca8597062a0a9424f872483b311fc30884bf07f22f145c8843d0f160ed40ec4241885e184425f85b30dd620a44b5878b0b2a13d4487831481c31f1401f88f50fe2219417088f1016a184445580e10346014e23f80528453041c00284a706760b4419e4191807e23d40c8820b86a621f20c8c893032207240dc804905de0e5a100c59303e60af20c8c34f1125014e02e820b1486014c22a415782ae05c607180eb0e6903be02480ef067e06320b1c14102e1055e0b38107028a0902077c071031a041c0a4814501d6005439a40ab91e602ac0ba82fa815702ac43e803f06a623d2055c0010156224a070c2e100521a4c34a8913121606f418340ab82aa0d3a01fc2fb007e194c479409985e600e2049c149031a05a40248281068500fe01f8191051a08044dc861d045218dc12780ab04fe0384049404d8132055c077403f905e01341968c9d007e1fc2026c8f3140e1fc40c882ad040226e430e8bf5009a08a446d88f1159620ba076c0ed02c60a420c8cbfb049626e40c889f1049f0d4443e424b8c3a18d2124c2a507b203ec5e7424783ce01e4083424180ee1cd2118c2af03720724177830c8457072402342298c6a18dc63c828d01ce26e210ac07100ee01241b5876d05ea051429041b588c232620cec23300dd066e0e2839e8323078c31d418d80e205a20b8c16904f20d0a046c0ad12ed00e6133801502920d2a006c37f001a0a64304808d183200e2046c00d011a0a620b2c0d1026f069c1544013845211d2006c171002600340b2407f81b2243c03f85b8801b12040b8882100ba036409b889b001a146c0cd8029112e221c3d6818d097e0ec40d6842f097e15a441485b30c2225ac2cb859518ae2c646048215127e1d7a0c6c48102e2208402e80d903360e0400685f50052225c2d9861102e611d423880f709e204846218646826f224c2268191058d004e0168c46801b11340068191058e224a006c89702e220840cd8029110e1eb444d800d10ae30941708013026710bc23e84bf042e20a42d986110346165c2ca896b1632315c16f82548027225c0b8882103360e0444d800d10ae309400981730266247410b82e10ad2224c01488870f5a16cc30887b706a6068c1b784c906ba21bc0df851d031a03dc115847508ee1e4c3c885f90be213c4363834704aa04dc0ce82a4831b1edc1ae836f0b66085c01488870f5a063414b86e10d7a1e3412a8647135e13c424d8471194a0e242f8844906d60d143a7835501be0ef429f401380521d4c3a686e70f1a004a099c19b02e220841c0889700521b7c3c58013831a03dc115400d912604cc01687e3090205c441080d9188e004c44d889703361eb4118835906a604643138629096a120402e80d9060215a401481730b66089413781b5049225340cc800c846304cc01687e302e2208402e848101b2311c34a812101ee1e2c44d819b0702225c014822b82e611dc2d983408267226c0cd889702e220842b48893097e11f4217802d0fc6311c06c805d06a621bc09981190d2a1c4409083db01ee0ecc18784528233243c5e281190b71004e60c83011136225c0b88821033615a44498029110e1eb401687e3188e16cc30880d900ba12041ac841506a6) (ReplayFast.packedGroup 6 0x2e07f80df005d001613f800113aa0014146800a80df23f4000806f0466011c47087f704462b2c02387f702a200d413f89d5008e238423f84b511fa000403780050ada10bc02e828d021a0ecc38d403586c6240400081cf006900e608582d3189500d60008901059e24041ac8901008e000401a83df0067055401282a1034a10040f8807902d201dc0198064806b0d8c4808035039e000201ac363000224041a9825f06e60a84176806f0fee01741198223008e0544470847d097e09a41ac8025034a100408e807900721a5435f812101ee10b418d820d006a089c2048105075500d610782070aca2232005c0ff005d001613f81e301ce03fc057828b008e002c17880170786040c08680c1018a02f418b823d000a0ff40844033824e00d40a280f0804b0bb41b98114800300cc1b18261120200941ef80c906c600cc1ac81a502aa000404d81f1080209ac3108015013e025407681ae8137019406b809f04ce07fc0d7400180660d8c4358835063e011c47082e10c2223f41ac8155019206940d185ff000209a43fb8151069e120407984b503e206c411c8401026a16b4112801f00720fb434a847701ee026a079c34f01ae0e54024807105aa0632064c3df06c600cc3118359018605540f780690292059c038818b0a41009606481a500490326480836301e603241ef40f380660d640f740c9920203241ac8092803b03cc00e81cd0c6d048e079828a820b05140b440ed81560a32072c04704d2048a06bc0cd009201da061c1ef012502ee2518152815f007406b86388067011c072836311fa21ac47080ff025e09fc41a84b508fa035c019825f015e00bc07684f106a207fc06f87650892040c05d827f13aa071406140ed90e225a41d440af8c320b8418f81a311c211f445b87d10fee054402e8a4305522b240fb81f5015d00ce023886b01ca04bc41a831f06c623f4470803315961fdc07f802f03fe037c082876481af011c13482630812007a019c04701ca04bc41a836304fe03fc47e801d04d227540f18099023a04d400f83ed01da027c04a803301ad03b613f80e713aa21ac47087d10fee0d7c521801303e617e407640e581ca0d8a099c22b04160ecc2c98b9a82572e6431540e581ca058c480412383fe091a072c86b1202039441a831f008e238425f87f702a20d4c12f88fd07060aa40cc834e81cb2404308804711c20d6425f80250b2618ac1c1877f01ca1ca43fb815108fe2f9c1d98188820b112417a810281870a342248105020611e406183ed000a042613e8180805f007431a8639008e09a4103805f08120f0c0da8277005e0e4c17781090255032602382030512032414240938292024c075c1c90372012409940c980be049a023c0c9005a011a052c1eb04fd011e1b1804701fe03ac1a4804704fe134c07f801d043609a414080a5029a032413484890246004a0a3c205045a2dca064c0c9049a24da068c20d03c10326068830101920074185829704120d8c4bc813f91fa189407f827f02ba0594075c01d03d618e2064c0d1120209a407581a501920f7a075c36304d20a0408d80eb03fe05342fd835901de04fc0c283de827f12940f383530802188412f40eb87be09a410382810236067a030c2f1088201840c740e3842603ac4964061875e02b4071806112590346023812f027e07b41b187f702ba20d447e827f00ba12d40f581a701a20ec209fc625008d0036000800c814f029c1434047808e00fa08cc095035d01a60a48168808f2404023835903fe037c0a680ef00d2085408c406983fe03bc09f8068823311a405681a4808f0d640238119034a110c1ef862302f9046605283de808f03bc08c8047034a08a42218190808f03bc1348281040e1d94023813f8706041e0b583de808f0a740aa8167020e051c09f807104820bbc0238265035d05ae08e834e823309a412582710456090410983ab015a051c071816702d605540dc81c905060e0c0238243072d00e608c8038810b021401c4181830200e20b6c16d0071016e02d8038814b029401c4297853600e206fc0df00710a5615b80388407080c01c429186ca00e2147c29f00710a361b0803881ff03fc01c412f825e00e2145c2c7007106960d28038850b0e6401c411f823e00e2012c025007100ce019803885030e7401c4011802200e20e3c1c7007107fe0ff80388383070401c427f855600e20c4c189007109ee1f28038817f02fc01c417d82fa00e213bc3a50071040e0818038803b007401c4271860600e2080c101007109be1eb803884db114401c4269862200e2131c4350071062e0c5803884af095c01c4255887600e2127c421007109361f18038807700ec01c4185830a00e2125c2bf0071007e00f8038825b04b401c424984da00e2123cac1007104360868038805700ac01c424190be00e211bc269007108b61458038845714f401c42298a6200e2113c3bd007108161028038843f0ee401c42158a6a00e2109c3bf0071083e29b8038841714e401c42078a7e00e2100c52500710776291803883b315d401c40c988860322094c1290071067e01c8311073a029417b814d0bf5059625a816480af0a94124820f00ad01b60cf806c838704740d4419f80e2079209cc3730271011602483770089066e0328247015a10020bfc2ef040d04760dc81c905de0124023817f023a))) (q (q (ReplayFast.packedGroup 6 0x6c58c89af05d2086410e401b835a01641d84015801a0f7a009c20502390046002800311be0d9c3fa847f01b20cb402d88ff06b20d4c25f80a1002600541768373004a00440e140158002000c02d88ff0c220d9c196805d01b222cc3e6802910d2094c10b818317ee07dc0fa80fb0cca008c17485bd15ce053a009cb15175a0052002c0010702000c0028bd10882121c49b8013029612ac01b8248800b0004001838100090066329828a801f000410b85b305c2245c007851d037d005e00086110562165c0fd400f80020684014800918ae07dc544400d80020764144820300320a441ca825b079a029c024400b81f600a406a811700121a4c35e873b0396015a004c0010b66245c4a381d5046a0f62002c441090e052c556846480070014004800b00020e041c580010006088400081d307020b4c085803d00723054039824680170014004800b02460cca005c01d120223f400b8066801300140b88009000a002c1ac800d07bd002e1ac82d90882003c0a182ee801300140b88005001220d400d88fd06b2002a00dc7f701020542004c009000a0d641a9825f02d6030c0d24009800a00241ac815480130004002835900360d4c12f828904060024022809103de0692004c001000a0e0400481f103de08e40d88401194a188413583448013080c144815700ca00240d2837b024e1d9403c833680370d6416c83df053a0582007c00107020b64220829d010a07a404e823706120ca411d4005800a006c47e800f000210bc2d9847d089a17f41c080ff04fe12d401580030042042c110825f003e18642fa897b12d500ae000844d0056036c13f80ff085e159c2d9847d116e1f44435802f0466088400f851b037e1d4c3a58751122e1b6c37386ab121e1d0c3af8b390b6a26845c9804c803f007c204820e805f000413f80ff106a0a241018277035e10441e680bf04a2018c03d400f91fa001400d844d0fee054405a8001085e159c2d987d1089a0e1c13f84b50056069c56580d3036e2b541d8873b00b2244c4a38209000217f407e800e8057000413f80ff13aa078c0ee801f04420a24101829500be09da00dc0011202001447e88290b260e0c1ac8106802b10c4035400f83be0b12002c8e10002003c1c0838b000a003c18087f704120cb409f400591c2000400a8221001e24041398359000a069401283de800b00041c0802b0036079c05680050295006e077801a800b001422e820e805708040ff820a80370004220838101c624b427f821f08ce01840878c9b000a12b40634015833a003e4708001001e00541c0827304fe12240a54015801e07b400a87f711c204fc41a401583da003c00a87f711c221ac0d3801b04e609fc1448203096a044c5138051052a1cec12f845d0591005600780a511c1003e1998031005e0714470886b106a06ec18f88fd001e09cc12f84890336023401580ab002a0962018c02f0666000447e838312021fdc43588350c2203d43db825f05ca065c1a7402f91c20ccc1c1890107be080c144801902ae0e6c0778049033601c4080401984060384075815b02610026004862306f9005e000861102aa21ac4d0800f0f6e097c1ae801703e207bc20081a5066e18840ca826b051a027c08c40178136024c0d2400f97260002006c3730065002e3fb886b0002085c1708569065a055430887b701ea0d7412f8395056a0bbc06b8a89028207c40f781f30686100413c810080130524034803102cd00162f785f703ba05e2000c001001a00041378001001a0004126860b091e000412680090c1605cc094800500160d6447f87f90826023a005c005008e2fc447187ed11be20ac26380b5026d0026005804700020014126828f04da0f24065800906b223fc64a87f9106e2b7457f8a1c8013001402388e30fda237c41584c7034e0c72002c001049a182c2478001001a0014126860702ea182c23d81290602003c00480a105c6005c30c88ff0ff2023c05a80d90ada017400c81f303fe037c17f876d0dae03444394019885e01742b680d90052000401d824f0766164c09283db148e1c3c38c87110572251c33d890f00960484067807c802f0004651800980020934305860704d20dcc1508bc708de0022007c001001a001402388e3001e07fc06f877d021e32e2007c001049a011c134812d004a328a002c001001a002c002817504f5002e0168000800b0004023800d051e09b41e4800b001e1fe43fa87db003212fc308847d085e0d4c12f800501be00ec12783b30b2604ac1e9400f8002011c006828f04da0f2406c8c9f001e1f5445d886d11fe20dc2b68add02761c3c38c80a30cf6014a007c001001a0364308835304be001406f803b1976093a002c001049a0014072820500f2022c0e0811d028a10240b4400b808e0004006828f04da0f24126826910c2238c3f688df10560c84308856d085e120c02e8add0e1e1c640bb86db121206f400580df049e04b409984b50125002e023800111be2b7438c86c700ba15b4451824d04aa03940f9877d048a07f405981da800b00041268269000a0bd417983ab075a002a002c269000a07e40c98016800b00041268269000a188431181c7001e0eac005c16d0849001604c83f2800300d4000812306c500061b1803501fe0004023827f00de020c002800b023607440818087019a02ec1f5807503c9) (ReplayFast.packedGroup 4 0xe3c036401580020e041ca81a905de17e408884788027000417180d9005212d425b8abb04ba0664070851d15e6280c14982c10d2a02e448582eb086e0bfa007c0010032115c1768373004a05641538a9f028e05fa006c003000a004400380b506b2002c006800f01b212fc1a982a90142066417683730351003e0018359003224841768373004a0a840d48013100d0036000800306b2001c415882906a6164c050811d05da0dcc54f80e88017076409c82890406061c12b824b01c209d419a816f050d001e00080b5000600642b385b30016238c06c8007034e13045658ad5177e0ec441b82b5009e080c12d40078002000c06c801910da0b8445d87d5016a120c2b3842f00520e1c006883700ba03d410b8a4317ee07dc0fa80fb000d0036000811f001a164c10880a08017000405a84830006159c21785b30052184400b8359002a006c02e800b001e1c9c25f882912d6165400e804100861e941708bf6803b000424185b318ae01fc3b08c08801f000400b800b0c22120c2b388a30f7a21840d582e1034603ec00786930d7a1b4458a80b1037a057a005c0010c22120c2b3842f0b66036445187bd10c206ac17081a301fa002c28e8595015206fa00dc0010c22120c21785b3005220743ce88231056036425f882912d6165427a84f3045e)) (q (ReplayFast.packedGroup 3 0x6001823f000200442b3842f0b6600140018029070e006400387e50f2a1fe43f68611002e11f425f882903ae25ac2ca87db09ea13cc62b822f02f63024358875f0ec21da44878743027a0d644b18009086e06cc02a83b701ba025c013400780060064008842f000a02d4003800d11c6002c0698351016d002e0008003000a006400688e301b2004445d87d5000e02d42b3842f0b6600a4118800b106e003c050861900262ff422c8bb10ed60d74278867b01120052009c00100ba03642418567002612f41ff80f9173a116a009c0010b2600a42d980d90c320894241842f00260aa44b5819909e200742be801506f2) (ReplayFast.packedGroup 0 0xfc000802d0005))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h22 h26 h30 h36 h43 h50 h58 h60 h63 h64 h92 h100 h107 h120 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3964,(R u1 Z7 1),(R u1 Z7 1)⟩,Z902,(R u37 Z1915 37),(R u57 Z3014 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4061 u120 120),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1112,(R u36 Z2238 36),Z3385⟩,⟨⟨(R Z519 u43 43),(R Z4165 u60 60),(R Z519 u43 43),(R Z519 u43 43)⟩,Z1341,Z2439,Z3617⟩,⟨Z728,(R Z1603 u127 127),(R u37 Z2706 37),Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,Z947,(R u101 (R u71 Z1988 71) 101),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z343 7),Z4084,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1161 71),(R u101 Z2304 101),Z3445⟩,⟨Z570,(R u26 Z1397 26),(R u121 Z2516 121),Z3666⟩,⟨Z768,Z1659,Z2796,(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4004 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z986,(R u121 (R u107 Z2093 107) 121),(R u63 Z3229 63)⟩,⟨⟨(R u65 Z428 65),Z4115,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1201,Z2342,Z3510⟩,⟨Z628,Z1493,(R Z2593 u122 122),Z3761⟩,⟨Z794,(R Z1759 u100 100),Z2845,Z3925⟩⟩,⟨⟨⟨Z179,Z4041,Z179,Z179⟩,(R (R Z1047 u5 5) u22 22),Z2161,Z3317⟩,⟨⟨Z470,(R Z4137 u60 60),Z470,Z470⟩,(R u57 (R u26 Z1239 26) 57),Z2370,Z3575⟩,⟨Z685,(R u63 Z1560 63),(R Z2645 u123 123),Z3827⟩,⟨Z833,(R u37 Z1876 37),(R u57 Z2923 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3969,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z911 u90 90),(R u101 Z1936 101),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z322 71),Z4066,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1124 u94 94),(R u107 Z2253 107),Z3395⟩,⟨(R u107 Z526 107),Z1366,(R Z2458 u64 64),Z3644⟩,⟨(R u71 Z740 71),(R u30 Z1608 30),(R u101 Z2736 101),Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3989,(R u65 Z62 65),(R u65 Z62 65)⟩,Z958,Z2011,(R u30 Z3178 30)⟩,⟨⟨(R u71 Z362 71),Z4090,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1169 71),(R u101 Z2313 101),Z3455⟩,⟨Z579,(R u26 Z1405 26),(R u121 Z2529 121),Z3710⟩,⟨Z773,(R u37 (R u1 Z1678 1) 37),(R Z2800 u120 120),Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4010 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z996,(R u121 (R u107 Z2106 107) 121),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z440,(R Z4121 u50 50),Z440,Z440⟩,(R Z1206 u22 22),Z2346,Z3519⟩,⟨Z635,(R Z1497 u94 94),Z2615,Z3784⟩,⟨Z798,Z1765,Z2862,Z3929⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4046 u120 120),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1056,(R Z2168 u122 122),Z3322⟩,⟨⟨Z481,(R Z4149 u120 120),Z481,Z481⟩,(R u57 Z1248 57),Z2374,Z3589⟩,⟨(R Z702 u94 94),(R u63 Z1568 63),Z2654,Z3831⟩,⟨(R u65 Z847 65),(R u101 Z1891 101),(R u57 Z2927 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u50 50),(R u65 Z25 65),(R u65 Z25 65)⟩,Z921,(R u101 Z1940 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u71 Z332 71),Z4072,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1128 u94 94),Z2261,Z3427⟩,⟨(R u107 Z538 107),(R Z1388 u92 92),Z2471,Z3653⟩,⟨(R u71 Z748 71),Z1642,Z2748,Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3994,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,(R u36 Z2029 36),Z3198⟩,⟨⟨Z386,Z4094,Z386,Z386⟩,(R u71 Z1175 71),(R u101 Z2322 101),Z3470⟩,⟨(R Z596 u92 92),Z1447,Z2579,Z3733⟩,⟨Z778,(R u101 (R u65 Z1704 65) 101),Z2810,Z3912⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z4014 u22 22) u60 60),(R u36 Z154 36),(R u36 Z154 36)⟩,(R Z1017 u92 92),Z2135,Z3302⟩,⟨⟨(R u26 Z452 26),(R Z4126 u60 60),(R u26 Z452 26),(R u26 Z452 26)⟩,Z1219,Z2359,Z3563⟩,⟨(R Z651 u69 69),(R u30 (R u26 Z1506 26) 30),Z2624,Z3791⟩,⟨Z802,(R u36 Z1831 36),(R Z2881 u64 64),(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z287,Z4051,Z287,Z287⟩,(R Z1072 u69 69),(R (R u107 Z2217 107) u123 123),Z3328⟩,⟨⟨(R Z490 u90 90),(R (R Z4154 u50 50) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,(R u121 Z1277 121),Z2382,Z3601⟩,⟨(R u7 Z710 7),Z1574,Z2677,Z3854⟩,⟨Z859,(R u101 Z1898 101),(R u121 Z2940 121),(R Z3954 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3978,(R u65 Z33 65),(R u65 Z33 65)⟩,Z935,(R u37 (R u7 Z1962 7) 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u7 Z338 7),(R Z4076 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1139 7),(R Z2275 u100 100),Z3436⟩,⟨Z558,(R (R Z1392 u92 92) u123 123),Z2487,Z3660⟩,⟨Z758,(R (R Z1655 u92 92) u94 94),(R (R Z2778 u22 22) u50 50),Z3897⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4000 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,Z975,(R (R Z2058 u100 100) u120 120),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u65 Z418 65),(R Z4098 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1189,Z2333,Z3501⟩,⟨(R Z620 u5 5),Z1485,(R Z2589 u122 122),Z3756⟩,⟨Z787,Z1755,(R u63 Z2817 63),Z3919⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4036,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1021 u92 92),(R Z2142 u58 58),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨(R u26 Z456 26),Z4133,(R u26 Z456 26),(R u26 Z456 26)⟩,(R Z1231 u120 120),Z2366,Z3569⟩,⟨Z679,(R u30 (R u26 Z1519 26) 30),Z2636,Z3820⟩,⟨Z808,(R u36 Z1843 36),(R u57 Z2919 57),Z3939⟩⟩,⟨⟨⟨Z293,Z4056,Z293,Z293⟩,Z1105,(R (R u107 Z2222 107) u123 123),Z3337⟩,⟨⟨Z494,(R Z4159 u60 60),Z494,Z494⟩,(R u30 (R u26 Z1293 26) 30),(R u107 Z2415 107),Z3613⟩,⟨(R u7 Z720 7),Z1584,(R (R Z2696 u100 100) u120 120),Z3873⟩,⟨(R (R Z887 u22 22) u50 50),(R u37 Z1907 37),(R u121 Z2944 121),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3965,(R u1 Z16 1),(R u1 Z16 1)⟩,Z903,(R u101 Z1932 101),Z3095⟩,⟨⟨(R u71 Z319 71),(R Z4062 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1118,(R u36 Z2241 36),Z3386⟩,⟨Z520,Z1363,Z2442,Z3618⟩,⟨(R u71 Z733 71),(R Z1604 u127 127),Z2722,Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3985,(R u1 Z41 1),(R u1 Z41 1)⟩,Z948,(R u101 (R u71 Z1997 71) 101),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z344 7),Z4085,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1163 71),(R u101 Z2307 101),Z3446⟩,⟨Z571,Z1399,(R u121 Z2519 121),Z3670⟩,⟨Z769,(R u37 (R u1 Z1666 1) 37),Z2797,(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4006 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z992,(R u121 Z2096 121),(R u63 Z3230 63)⟩,⟨⟨(R u65 Z430 65),Z4118,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1202,Z2343,Z3512⟩,⟨Z629,(R Z1494 u94 94),Z2594,Z3762⟩,⟨Z795,(R Z1760 u100 100),(R (R Z2853 u120 120) u127 127),Z3926⟩⟩,⟨⟨⟨Z181,Z4043,Z181,Z181⟩,Z1051,(R Z2164 u122 122),Z3318⟩,⟨⟨Z473,Z4138,Z473,Z473⟩,(R u57 (R u26 Z1242 26) 57),Z2371,Z3577⟩,⟨Z687,(R u63 Z1562 63),(R Z2646 u123 123),Z3828⟩,⟨(R u65 Z840 65),(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3970,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z914 u90 90),(R u101 Z1937 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z327 71),Z4068,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1125,(R u107 Z2255 107),Z3405⟩,⟨(R u107 Z529 107),Z1378,(R Z2460 u64 64),Z3645⟩,⟨(R u71 Z742 71),Z1614,(R u101 Z2740 101),Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3990,(R u65 Z63 65),(R u65 Z63 65)⟩,Z961,(R u36 Z2022 36),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z4091 u50 50),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),(R u101 Z2316 101),Z3458⟩,⟨(R Z593 u92 92),(R u26 Z1406 26),(R u121 Z2532 121),Z3712⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R Z2802 u120 120),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4011 u22 22) u50 50),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,(R u121 Z2109 121),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u26 Z443 26),Z4123,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1209,Z2353,Z3524⟩,⟨Z637,(R Z1498 u94 94),Z2616,Z3786⟩,⟨Z799,(R Z1791 u43 43),Z2863,Z3930⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4047 u60 60),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1058,(R Z2169 u122 122),Z3324⟩,⟨⟨Z484,(R Z4150 u60 60),Z484,Z484⟩,(R u57 Z1254 57),Z2375,Z3591⟩,⟨(R Z703 u94 94),(R u63 Z1569 63),(R u36 Z2657 36),Z3832⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),(R u57 Z2928 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3975,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R u101 Z1941 101),(R u57 Z3111 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4073 u50 50),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1129,Z2262,Z3432⟩,⟨Z540,(R (R Z1389 u92 92) u123 123),Z2473,Z3654⟩,⟨(R u71 Z749 71),Z1652,Z2753,Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3995 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,(R u36 Z2030 36),(R Z3205 u122 122)⟩,⟨⟨Z387,(R Z4095 u120 120),Z387,Z387⟩,Z1177,Z2325,Z3486⟩,⟨(R Z597 u92 92),(R u30 Z1450 30),Z2580,Z3735⟩,⟨Z779,Z1712,(R u63 Z2811 63),Z3913⟩⟩,⟨⟨⟨Z155,(R Z4015 u22 22),Z155,Z155⟩,(R Z1018 u92 92),(R Z2138 u58 58),Z3303⟩,⟨⟨Z453,(R Z4127 u60 60),Z453,Z453⟩,Z1220,Z2361,Z3564⟩,⟨Z652,(R u30 (R u26 Z1507 26) 30),Z2626,Z3792⟩,⟨Z803,(R u36 Z1839 36),(R Z2883 u64 64),(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z288,Z4052,Z288,Z288⟩,(R Z1074 u69 69),(R (R u107 Z2219 107) u123 123),Z3333⟩,⟨⟨(R Z491 u90 90),(R (R Z4155 u50 50) u60 60),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u121 Z1279 121),(R u63 Z2385 63),Z3603⟩,⟨(R u7 Z713 7),Z1580,Z2682,Z3861⟩,⟨Z864,(R u101 Z1899 101),(R u121 Z2941 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3980 u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z938,(R u37 (R u7 Z1971 7) 37),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z339 7),Z4077,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1146 7),Z2276,Z3437⟩,⟨Z563,(R Z1393 u123 123),Z2488,Z3661⟩,⟨Z762,(R Z1656 u94 94),Z2784,Z3898⟩⟩,⟨⟨⟨Z87,(R Z4001 u22 22),Z87,Z87⟩,Z976,Z2064,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u65 Z421 65),Z4099,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1191,Z2335,Z3506⟩,⟨(R Z621 u5 5),Z1487,Z2590,Z3758⟩,⟨Z788,Z1756,(R u63 Z2821 63),Z3920⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4037,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1022 u92 92),(R Z2143 u58 58),(R Z3313 u127 127)⟩,⟨⟨(R u26 Z459 26),(R Z4134 u50 50),(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1232 u120 120),Z2367,Z3570⟩,⟨Z680,(R u30 (R Z1524 u22 22) 30),(R Z2641 u123 123),Z3821⟩,⟨Z809,(R u36 Z1844 36),(R u57 Z2920 57),Z3940⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4058,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1106,Z2223,Z3339⟩,⟨⟨Z496,Z4160,Z496,Z496⟩,(R u30 (R u26 Z1300 26) 30),(R Z2432 u127 127),Z3614⟩,⟨(R u7 Z722 7),Z1585,(R (R Z2698 u100 100) u120 120),Z3874⟩,⟨Z891,(R u37 Z1908 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3966,(R u1 Z17 1),(R u1 Z17 1)⟩,Z906,(R u101 Z1933 101),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z320 71),Z4063,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1121,(R u107 Z2250 107),Z3388⟩,⟨(R u107 Z523 107),Z1364,Z2444,Z3619⟩,⟨(R u71 Z736 71),(R Z1605 u127 127),(R u101 Z2729 101),Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,Z952,(R u101 (R u71 Z1999 71) 101),Z3158⟩,⟨⟨Z360,Z4086,Z360,Z360⟩,(R u71 Z1165 71),(R u101 Z2310 101),Z3451⟩,⟨Z572,Z1400,(R u121 Z2523 121),Z3707⟩,⟨Z770,(R u37 (R u1 Z1672 1) 37),Z2798,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4007 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z994,(R u121 Z2100 121),(R u63 Z3231 63)⟩,⟨⟨(R u65 Z431 65),Z4119,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1203 u22 22),Z2344,Z3514⟩,⟨Z631,(R Z1495 u94 94),Z2606,Z3763⟩,⟨Z796,(R Z1761 u100 100),(R (R Z2856 u120 120) u127 127),(R Z3927 u50 50)⟩⟩,⟨⟨⟨Z184,(R Z4044 u50 50),Z184,Z184⟩,Z1053,(R Z2166 u122 122),Z3319⟩,⟨⟨Z477,(R Z4147 u50 50),Z477,Z477⟩,(R u57 (R u26 Z1244 26) 57),Z2372,Z3578⟩,⟨(R Z699 u94 94),(R u63 Z1563 63),Z2647,Z3829⟩,⟨(R u65 Z843 65),(R u101 Z1889 101),(R u57 Z2925 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3971,(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,(R u101 Z1938 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u71 Z328 71),Z4069,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1126 u94 94),(R u107 Z2256 107),Z3424⟩,⟨Z531,Z1381,(R Z2461 u64 64),Z3651⟩,⟨(R u71 Z745 71),(R Z1631 u64 64),(R u101 Z2742 101),Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R u65 Z64 65),(R u65 Z64 65)⟩,Z964,Z2025,Z3186⟩,⟨⟨(R u71 Z366 71),(R Z4092 u50 50),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1172 71),(R u101 Z2317 101),Z3467⟩,⟨Z594,(R u26 Z1408 26),Z2537,Z3713⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),Z2806,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4012 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1002,Z2117,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z444,(R Z4124 u120 120),Z444,Z444⟩,Z1210,Z2356,Z3545⟩,⟨Z644,Z1499,Z2619,Z3787⟩,⟨Z800,(R Z1814 u100 100),Z2869,(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4048,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1060,(R u107 Z2198 107),Z3325⟩,⟨⟨(R Z487 u90 90),Z4151,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u121 Z1274 121),Z2376,Z3594⟩,⟨(R Z704 u94 94),(R u63 Z1571 63),(R u36 Z2666 36),Z3835⟩,⟨(R u65 Z853 65),(R u101 Z1895 101),(R (R u57 Z2929 57) u58 58),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3976 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,Z1957,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z334,Z4074,Z334,Z334⟩,(R u7 Z1135 7),Z2265,Z3433⟩,⟨Z546,(R (R Z1390 u92 92) u123 123),Z2482,Z3656⟩,⟨(R u71 Z751 71),(R (R Z1653 u92 92) u94 94),Z2755,Z3895⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3996 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z971,Z2031,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z410,(R Z4096 u120 120),Z410,Z410⟩,Z1182,Z2329,Z3488⟩,⟨(R Z598 u92 92),Z1473,Z2586,Z3739⟩,⟨Z782,(R u36 Z1723 36),Z2813,Z3914⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4034,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1019,(R Z2140 u58 58),Z3306⟩,⟨⟨(R u26 Z454 26),Z4128,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1222,Z2362,Z3566⟩,⟨(R u30 Z668 30),(R u30 (R u26 Z1512 26) 30),Z2627,Z3803⟩,⟨Z804,(R u36 Z1840 36),(R Z2884 u64 64),Z3935⟩⟩,⟨⟨⟨Z289,Z4054,Z289,Z289⟩,(R Z1075 u69 69),(R (R u107 Z2220 107) u123 123),Z3335⟩,⟨⟨(R Z492 u90 90),(R Z4156 u50 50),(R Z492 u90 90),(R Z492 u90 90)⟩,(R u121 Z1280 121),(R u63 Z2392 63),Z3608⟩,⟨(R u7 Z714 7),Z1581,Z2688,Z3866⟩,⟨(R u26 Z866 26),(R u101 Z1901 101),(R u121 Z2942 121),(R Z3956 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3982,Z35,Z35⟩,Z940,(R u37 (R u7 Z1973 7) 37),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z340 7),Z4082,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1148 7),(R u37 Z2278 37),Z3439⟩,⟨Z568,(R u26 Z1395 26),(R u57 Z2499 57),Z3663⟩,⟨Z764,(R Z1657 u92 92),Z2786,Z3899⟩⟩,⟨⟨⟨Z88,(R Z4002 u22 22),Z88,Z88⟩,Z977,(R u57 Z2070 57),(R u63 Z3225 63)⟩,⟨⟨(R u65 Z422 65),Z4100,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1199,Z2340,Z3508⟩,⟨(R Z625 u5 5),Z1488,(R Z2591 u122 122),Z3759⟩,⟨Z790,Z1757,(R u63 Z2824 63),Z3921⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4039,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1023,Z2154,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u26 Z460 26),Z4135,(R u26 Z460 26),(R u26 Z460 26)⟩,(R Z1233 u120 120),Z2368,Z3572⟩,⟨Z682,Z1553,(R Z2642 u123 123),Z3823⟩,⟨(R u1 Z814 1),(R u37 Z1873 37),(R u57 Z2921 57),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4059 u50 50),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1108,(R u36 Z2234 36),Z3382⟩,⟨⟨Z499,(R (R Z4162 u60 60) u120 120),Z499,Z499⟩,(R u30 (R u26 Z1305 26) 30),Z2435,Z3615⟩,⟨(R u7 Z723 7),Z1590,Z2700,Z3875⟩,⟨Z894,(R u37 Z1910 37),(R u63 (R u57 Z3010 57) 63),(R Z3961 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3967,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z909,(R u101 Z1934 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z321 71),Z4065,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1123 u94 94),(R u107 Z2252 107),Z3390⟩,⟨Z525,Z1365,(R Z2456 u64 64),Z3620⟩,⟨(R u71 Z739 71),Z1606,(R u101 Z2732 101),Z3880⟩⟩,⟨⟨⟨Z61,Z3988,Z61,Z61⟩,Z956,(R u101 (R u71 Z2000 71) 101),(R u30 Z3168 30)⟩,⟨⟨(R u71 Z361 71),Z4089,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1167 71),(R u101 Z2311 101),Z3452⟩,⟨Z577,Z1402,(R u121 Z2525 121),Z3708⟩,⟨Z771,(R u37 (R u1 Z1677 1) 37),Z2799,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4008 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z995,(R u121 (R u107 Z2102 107) 121),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z436,(R Z4120 u50 50),Z436,Z436⟩,(R Z1205 u22 22),Z2345,Z3515⟩,⟨Z632,(R Z1496 u94 94),Z2613,Z3764⟩,⟨Z797,(R Z1762 u100 100),(R (R Z2857 u120 120) u127 127),(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4045,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1054,(R Z2167 u122 122),Z3321⟩,⟨⟨Z479,Z4148,Z479,Z479⟩,(R u57 (R u26 Z1245 26) 57),Z2373,Z3579⟩,⟨(R Z701 u94 94),(R u63 Z1566 63),(R u36 Z2653 36),Z3830⟩,⟨(R u65 Z845 65),(R u101 Z1890 101),(R u57 Z2926 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3973,(R u65 Z23 65),(R u65 Z23 65)⟩,Z919,(R u101 Z1939 101),Z3105⟩,⟨⟨(R u71 Z331 71),Z4070,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1127 u94 94),(R u107 Z2259 107),Z3425⟩,⟨(R u107 Z535 107),Z1384,Z2464,Z3652⟩,⟨(R u71 Z746 71),Z1641,(R u101 Z2745 101),Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3993 u50 50),(R u65 Z65 65),(R u65 Z65 65)⟩,Z966,(R u36 Z2028 36),Z3187⟩,⟨⟨(R u71 Z368 71),Z4093,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1174 71),(R u101 Z2320 101),Z3469⟩,⟨(R Z595 u92 92),Z1411,Z2570,Z3715⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),(R u63 Z2808 63),Z3910⟩⟩,⟨⟨⟨Z141,(R (R Z4013 u22 22) u120 120),Z141,Z141⟩,Z1006,Z2124,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R u26 Z450 26),(R Z4125 u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,Z1213,Z2358,Z3550⟩,⟨(R Z647 u69 69),(R u30 (R u26 Z1501 26) 30),Z2623,Z3789⟩,⟨Z801,(R u36 Z1822 36),(R Z2880 u64 64),(R Z3932 u120 120)⟩⟩,⟨⟨⟨Z285,Z4050,Z285,Z285⟩,Z1067,(R u107 Z2205 107),Z3327⟩,⟨⟨(R Z489 u90 90),(R Z4153 u50 50),(R Z489 u90 90),(R Z489 u90 90)⟩,(R u121 Z1276 121),Z2377,Z3596⟩,⟨Z705,(R u63 Z1572 63),Z2675,Z3839⟩,⟨(R u65 Z856 65),(R u101 Z1896 101),(R u121 Z2939 121),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3977 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,Z1958,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u7 Z336 7),(R Z4075 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1137 7),Z2268,Z3434⟩,⟨Z547,(R (R Z1391 u92 92) u123 123),Z2484,Z3658⟩,⟨Z754,(R (R Z1654 u92 92) u94 94),Z2767,Z3896⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3997,(R u65 Z70 65),(R u65 Z70 65)⟩,Z974,Z2052,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u65 Z415 65),(R Z4097 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1187,Z2330,Z3500⟩,⟨Z599,Z1484,(R Z2588 u122 122),Z3746⟩,⟨Z785,(R u36 Z1727 36),(R u63 Z2815 63),Z3918⟩⟩,⟨⟨⟨Z158,Z4035,Z158,Z158⟩,(R Z1020 u92 92),(R Z2141 u58 58),Z3309⟩,⟨⟨Z455,Z4129,Z455,Z455⟩,Z1225,Z2365,Z3568⟩,⟨Z674,(R u30 (R u26 Z1513 26) 30),Z2630,Z3810⟩,⟨Z805,(R u36 Z1842 36),(R Z2885 u64 64),Z3936⟩⟩,⟨⟨⟨Z290,Z4055,Z290,Z290⟩,Z1103,(R (R u107 Z2221 107) u123 123),Z3336⟩,⟨⟨Z493,(R Z4158 u120 120),Z493,Z493⟩,(R Z1282 u90 90),(R u107 Z2409 107),Z3610⟩,⟨(R u7 Z716 7),Z1582,(R (R Z2694 u100 100) u120 120),Z3868⟩,⟨(R u26 Z878 26),(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121),(R Z3957 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,Z945,(R u37 (R u7 Z1974 7) 37),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z341 7),Z4083,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1158 71),Z2299,Z3443⟩,⟨Z569,(R u26 Z1396 26),(R u57 Z2503 57),Z3665⟩,⟨Z765,(R (R Z1658 u92 92) u94 94),Z2788,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4003 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z982,(R u57 Z2074 57),(R u63 Z3228 63)⟩,⟨⟨(R u65 Z424 65),Z4114,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1200,Z2341,Z3509⟩,⟨Z626,Z1489,(R Z2592 u122 122),Z3760⟩,⟨Z791,Z1758,Z2829,Z3922⟩⟩,⟨⟨⟨Z178,Z4040,Z178,Z178⟩,(R (R Z1046 u5 5) u22 22),Z2158,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z467,(R Z4136 u120 120),Z467,Z467⟩,Z1235,Z2369,Z3574⟩,⟨Z683,(R u63 Z1557 63),(R Z2644 u123 123),Z3826⟩,⟨(R u1 Z825 1),(R u37 Z1874 37),(R u57 Z2922 57),Z3943⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4060,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1109,Z2236,Z3384⟩,⟨⟨(R Z515 u43 43),(R Z4163 u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,(R (R u26 Z1312 26) u58 58),Z2437,Z3616⟩,⟨(R u7 Z725 7),Z1591,(R u37 Z2703 37),Z3876⟩,⟨Z897,(R u37 Z1911 37),(R u63 (R u57 Z3012 57) 63),Z3963⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
