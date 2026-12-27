import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2425571 : Store4 := (node (node (node (node (node (lf 155653) (lf 97318390292621) (lf 1826911) (lf 3277149)) (node (lf 10805715085) (lf 17181376672) (lf 9076870068535266394310) (lf 10805715085)) (node (lf 1270064574955216914) (lf 13758931085) (lf 1957999) (lf 1270064574955216914)) (node (lf 8338730055520019054755) (lf 53332287234073) (lf 69827243663423) (lf 8338730055520019054755))) (node (node (lf 10000375941) (lf 7449600047) (lf 140202699579551) (lf 116558433779736)) (node (lf 1946329107) (lf 125908377215173) (lf 7047258185) (lf 1946329107)) (node (lf 88521223397517) (lf 5704933395) (lf 60480119504944) (lf 88521223397517)) (node (lf 95119098552483) (lf 4501428942933745877018) (lf 3187075) (lf 95119098552483))) (node (node (lf 92918464454789) (lf 11879686313) (lf 7181475939) (lf 125355600674856)) (node (lf 117108525703317) (lf 15436792007) (lf 7449960547) (lf 117108525703317)) (node (lf 6375612447) (lf 121510599237829) (lf 1859795) (lf 6375612447)) (node (lf 126455515504802) (lf 68725987057749) (lf 3326223) (lf 126455515504802))) (node (node (lf 112711552966797) (lf 12416516248) (lf 486445941139210276) (lf 139651399532616)) (node (lf 117658348617879) (lf 1925325) (lf 8389500973) (lf 117658348617879)) (node (lf 10625473221738958618640) (lf 9076798001593970114710) (lf 8389615707) (lf 10625473221738958618640)) (node (lf 129204361732267) (lf 139103053766813) (lf 3195205) (lf 129204361732267)))) (node (node (node (lf 1335443) (lf 130304007577741) (lf 69825498701855) (lf 3309923)) (node (lf 5570207763) (lf 1613893) (lf 9076870068535266164902) (lf 5570207763)) (node (lf 120407060603027) (lf 5436448841) (lf 8523735143) (lf 120407060603027)) (node (lf 3020202019) (lf 119311441764553) (lf 572024230268092478) (lf 3020202019))) (node (node (lf 13221798021) (lf 16040452263) (lf 436900847076180048) (lf 138548666662936)) (node (lf 1946361877) (lf 125907840311429) (lf 860201) (lf 1946361877)) (node (lf 88521223348365) (lf 14698586323) (lf 974931) (lf 88521223348365)) (node (lf 125905692598437) (lf 14967070931) (lf 3285391) (lf 125905692598437))) (node (node (lf 92919001391241) (lf 1466419) (lf 13060772241828668530722) (lf 1736788)) (node (lf 954848893111279762) (lf 3837319128084159971396) (lf 16040943787) (lf 954848893111279762)) (node (lf 10805829783) (lf 972894631594852500) (lf 2023543) (lf 10805829783)) (node (lf 468400752277372936) (lf 68725987057693) (lf 3178785) (lf 468400752277372936))) (node (node (lf 1302673) (lf 1392794) (lf 130307497435301) (lf 126458199326806)) (node (lf 396334361072549908) (lf 6241787981) (lf 68726792233005) (lf 396334361072549908)) (node (lf 15100813471) (lf 53332287348809) (lf 68726792364093) (lf 15100813471)) (node (lf 11745452195) (lf 139103322218701) (lf 3211591) (lf 11745452195)))) (node (node (node (lf 1409359877) (lf 1062944631225090188) (lf 12913288357932669026334) (lf 3252619)) (node (lf 10403111059) (lf 55530236715013) (lf 860263) (lf 10403111059)) (node (lf 14698111123) (lf 5436416017) (lf 140203773485287) (lf 14698111123)) (node (lf 55528357437477) (lf 123709622493385) (lf 140754603131102) (lf 55528357437477))) (node (node (lf 22541666230281) (lf 3288719401) (lf 123710025212113) (lf 117658213859356)) (node (lf 5704458261) (lf 1630279) (lf 128108608659625) (lf 5704458261)) (node (lf 8117288054694580748428) (lf 14698569875) (lf 1007667) (lf 8117288054694580748428)) (node (lf 56627600613411) (lf 1810525) (lf 3211529) (lf 56627600613411))) (node (node (lf 756688309946753156) (lf 1466515) (lf 15772475619) (lf 1884262)) (node (lf 1237015) (lf 128107668906183) (lf 8389501035) (lf 1237015)) (node (lf 999887088878043286) (lf 4353854988144777773126) (lf 8523800679) (lf 999887088878043286)) (node (lf 8560118009301034123428) (lf 68725718491165) (lf 3309863) (lf 8560118009301034123428))) (node (node (lf 1140957193) (lf 8389107741) (lf 1062975421309026468) (lf 126459138850916)) (node (lf 88520954929301) (lf 7315497029) (lf 139104127639725) (lf 88520954929301)) (node (lf 10805813393) (lf 5973401625) (lf 68726725247036) (lf 10805813393)) (node (lf 1417261) (lf 121510330736797) (lf 3195211) (lf 1417261)))) (node (node (node (lf 4630814725) (lf 4228259887) (lf 123710025162911) (lf 92369177608216)) (node (lf 1220629) (lf 11953940561512800755716) (lf 7047274537) (lf 1220629)) (node (lf 33537319477269) (lf 123709085556881) (lf 7449976913) (lf 33537319477269)) (node (lf 3020201989) (lf 1008925627905540248) (lf 17249067233) (lf 3020201989))) (node (node (lf 9740061028098951421956) (lf 11215841098488869093392) (lf 9445746397715736690848) (lf 138548935098396)) (node (lf 86321931657363) (lf 179227241136199) (lf 128108541542568) (lf 86321931657363)) (node (lf 990879889489035404) (lf 414379549934632980) (lf 549504032302579762) (lf 990879889489035404)) (node (lf 96218610196643) (lf 68725718605909) (lf 3162383) (lf 96218610196643))) (node (node (lf 9887797121270329483268) (lf 3355738132) (lf 486445941139456068) (lf 117661166649416)) (node (lf 87421443301523) (lf 8560262142083443769480) (lf 8389501029) (lf 87421443301523)) (node (lf 18143888220177) (lf 8191327264458147414166) (lf 17114783959) (lf 18143888220177)) (node (lf 8560118009301034107016) (lf 139103322218715) (lf 3326269) (lf 8560118009301034107016))) (node (node (lf 3288604689) (lf 17248493745) (lf 4353927054535982596166) (lf 3288604689)) (node (lf 7969822186296669536392) (lf 14832771277) (lf 139104127393965) (lf 7969822186296669536392)) (node (lf 15100813457) (lf 5973385289) (lf 17181941980) (lf 15100813457)) (node (lf 59927477723173) (lf 8265136760400524181660) (lf 3342667) (lf 59927477723173))))) (node (node (node (node (lf 141839281831940) (lf 95119232770189) (lf 69825498701915) (lf 3211615)) (node (lf 14026940553) (lf 17181311136) (lf 9076870068535266394278) (lf 14026940553)) (node (lf 87421711769747) (lf 15906611405) (lf 7449960551) (lf 87421711769747)) (node (lf 1351717) (lf 6510288921) (lf 572024230805094494) (lf 1351717))) (node (node (lf 13221601413) (lf 11879702695) (lf 1144037465621479582) (lf 117657945423896)) (node (lf 46731190509587) (lf 117111478853765) (lf 7047258153) (lf 46731190509587)) (node (lf 121506840682651) (lf 6107619411) (lf 59380607877168) (lf 121506840682651)) (node (lf 125905424130211) (lf 14967087323) (lf 3195139) (lf 125905424130211))) (node (node (lf 92919001325701) (lf 97318390276241) (lf 6778806307) (lf 138549740404776)) (node (lf 117108257235077) (lf 1646665) (lf 16040960235) (lf 117108257235077)) (node (lf 4228112407) (lf 121510330671253) (lf 1859763) (lf 4228112407)) (node (lf 1384489) (lf 53332555767837) (lf 3211543) (lf 1384489))) (node (node (lf 918820095555379332) (lf 12013887643) (lf 130307497681093) (lf 123159530176596)) (node (lf 117658348609682) (lf 1925339) (lf 7315497005) (lf 117658348609682)) (node (lf 10625756950164884652048) (lf 1777753) (lf 8523833451) (lf 10625756950164884652048)) (node (lf 11611234467) (lf 123709890928845) (lf 3227973) (lf 11611234467)))) (node (node (node (lf 10872832132) (lf 792728653582860428) (lf 69825364451415) (lf 3178861)) (node (lf 10134659219) (lf 46734412161093) (lf 9076870067985174806694) (lf 10134659219)) (node (lf 14698127515) (lf 6510223437) (lf 7449927727) (lf 14698127515)) (node (lf 6778298403) (lf 119311441764505) (lf 572022031244836926) (lf 6778298403))) (node (node (lf 22541129293829) (lf 1071953480082866342) (lf 436900847076180000) (lf 92369446043676)) (node (lf 46731190542357) (lf 125908377182341) (lf 7047028777) (lf 46731190542357)) (node (lf 121506840682637) (lf 14295916691) (lf 974899) (lf 121506840682637)) (node (lf 125905424130181) (lf 14967070875) (lf 3293443) (lf 125905424130181))) (node (node (lf 110511187435657) (lf 417827) (lf 15504023779) (lf 1753174)) (node (lf 954846693886673028) (lf 3837319124235667931144) (lf 1071986469458690218) (lf 954846693886673028)) (node (lf 10671579287) (lf 990909030104334484) (lf 1040503) (lf 10671579287)) (node (lf 468400752277356552) (lf 68725718556749) (lf 3178789) (lf 468400752277356552))) (node (node (lf 1433745) (lf 11946770586) (lf 1062977070778040516) (lf 125359358771296)) (node (lf 396330512580509704) (lf 7315529805) (lf 110016824868412175078228012) (lf 396330512580509704)) (node (lf 88521223381137) (lf 6510288983) (lf 68727664902236) (lf 88521223381137)) (node (lf 15772016811) (lf 123709890863261) (lf 3227975) (lf 15772016811)))) (node (node (node (lf 2483101701) (lf 1062946280693858444) (lf 123710025195735) (lf 3187075)) (node (lf 12013723795) (lf 55531042086981) (lf 7047274569) (lf 12013723795)) (node (lf 981871590655615122) (lf 6510223377) (lf 140203773452463) (lf 981871590655615122)) (node (lf 2751766533) (lf 123709622493337) (lf 140754603065566) (lf 2751766533))) (node (node (lf 40133852274697) (lf 3288703017) (lf 141302345474257) (lf 123155772080156)) (node (lf 1946329093) (lf 56630687899719) (lf 128108608430249) (lf 1946329093)) (node (lf 990879889489084564) (lf 1744981) (lf 811091) (lf 990879889489084564)) (node (lf 56628003282983) (lf 53332555817045) (lf 3227913) (lf 56628003282983))) (node (node (lf 900803498022609028) (lf 4093943829) (lf 15504007331) (lf 2064508)) (node (lf 47830433718291) (lf 8560262142083443769540) (lf 7315742765) (lf 47830433718291)) (node (lf 1318945) (lf 4353854988144777773078) (lf 8523800663) (lf 1318945)) (node (lf 8560081976655523119240) (lf 105180088500219139439820828) (lf 3178801) (lf 8560081976655523119240))) (node (node (lf 2214731785) (lf 68723570745373) (lf 1062977070777794724) (lf 138553766936676)) (node (lf 6789122479188201341064) (lf 7315628109) (lf 139104127590605) (lf 6789122479188201341064)) (node (lf 15100813469) (lf 53332287332425) (lf 141304224653533) (lf 15100813469)) (node (lf 33538393350181) (lf 139103053717661) (lf 3244363) (lf 33538393350181)))) (node (node (node (lf 10000343173) (lf 7449485359) (lf 140202833862815) (lf 94568200896536)) (node (lf 15944596496403) (lf 11953940565911115702276) (lf 860261) (lf 15944596496403)) (node (lf 51131384569877) (lf 114912656949392) (lf 7449976881) (lf 51131384569877)) (node (lf 6778363941) (lf 1008925627771322520) (lf 17249050849) (lf 6778363941))) (node (node (lf 9740205143287027277828) (lf 97318524526761) (lf 9445746396616225063072) (lf 1376296)) (node (lf 117108257235091) (lf 127008023060679) (lf 128108541313192) (lf 117108257235091)) (node (lf 1302559) (lf 396363501956268052) (lf 2023651) (lf 1302559)) (node (lf 127004935774371) (lf 51133398294557) (lf 3211535) (lf 127004935774371))) (node (node (lf 95118293082253) (lf 32988704571412) (lf 486445941139456036) (lf 123158724870216)) (node (lf 118207768879251) (lf 8560262142083443753096) (lf 7315693645) (lf 118207768879251)) (node (lf 53328528777241) (lf 9076798002144061571222) (lf 16577781975) (lf 53328528777241)) (node (lf 25841543503907) (lf 123709890977949) (lf 3277119) (lf 25841543503907))) (node (node (lf 5436088337) (lf 17248428193) (lf 4353927054535982596134) (lf 5436088337)) (node (lf 7969822190145161576584) (lf 15906513101) (lf 1135037413930598604) (lf 7969822190145161576584)) (node (lf 2617548835) (lf 48933972287513) (lf 16980476124) (lf 2617548835)) (node (lf 3984712917445207425036) (lf 9298167940976811344028) (lf 3244369) (lf 3984712917445207425036))))) (node (node (node (node (lf 1204357) (lf 130303739125901) (lf 69825498701911) (lf 3277151)) (node (lf 7674638256168252833928) (lf 140749837828256) (lf 8781695141208057757862) (lf 7674638256168252833928)) (node (lf 10671595675) (lf 14832738445) (lf 8523735147) (lf 10671595675)) (node (lf 2751766563) (lf 5973286937) (lf 572024230805094462) (lf 2751766563))) (node (node (lf 11074183301) (lf 11745452199) (lf 1843297) (lf 123155503644696)) (node (lf 5704425491) (lf 125907571875973) (lf 57731139051561) (lf 5704425491)) (node (lf 121506572230805) (lf 5839151123) (lf 1007735) (lf 121506572230805)) (node (lf 125905692565667) (lf 14832853203) (lf 3227907) (lf 125905692565667))) (node (node (lf 110511187370117) (lf 11879686289) (lf 7181492323) (lf 1409068)) (node (lf 117108525670533) (lf 44535120453641) (lf 15906726115) (lf 117108525670533)) (node (lf 6375596055) (lf 990910679573217476) (lf 1728691) (lf 6375596055)) (node (lf 26940786663433) (lf 68725987057741) (lf 3195163) (lf 26940786663433))) (node (node (lf 918828891648401540) (lf 1458346) (lf 130307766132933) (lf 123159664394326)) (node (lf 1253401) (lf 15705260236) (lf 68726792429645) (lf 1253401)) (node (lf 10805829789) (lf 53332287348821) (lf 8523833435) (lf 10805829789)) (node (lf 129204227498147) (lf 139103322218709) (lf 3293509) (lf 129204227498147)))) (node (node (node (lf 1089541) (lf 1062946280693907620) (lf 69825364418591) (lf 3211631)) (node (lf 10403094675) (lf 55530505183301) (lf 7047274597) (lf 10403094675)) (node (lf 10671579283) (lf 6510223433) (lf 8523735087) (lf 10671579283)) (node (lf 3020234789) (lf 123709622509721) (lf 1153061708850118878) (lf 3020234789))) (node (node (lf 22541666164741) (lf 1450033) (lf 436900846807679008) (lf 1277980)) (node (lf 1677893637) (lf 954875284611965060) (lf 7047028777) (lf 1677893637)) (node (lf 121506572181645) (lf 14698602707) (lf 1007715) (lf 121506572181645)) (node (lf 125905692565637) (lf 14698569883) (lf 3326211) (lf 125905692565637))) (node (node (lf 110512261177481) (lf 417811) (lf 15772459235) (lf 1835104)) (node (lf 954848892909928580) (lf 3837319128084159971336) (lf 1941613) (lf 954848892909928580)) (node (lf 14966579355) (lf 990910679573102740) (lf 974951) (lf 14966579355)) (node (lf 97318121824421) (lf 51132995575837) (lf 3211559) (lf 97318121824421))) (node (node (lf 1433759) (lf 4094009373) (lf 1062977070778040484) (lf 126458870415456)) (node (lf 396334361072549896) (lf 5436448781) (lf 139104127639781) (lf 396334361072549896)) (node (lf 10805813401) (lf 5973401673) (lf 68727664902204) (lf 10805813401)) (node (lf 15771984035) (lf 139103322218653) (lf 3342663) (lf 15771984035)))) (node (node (node (lf 4630585349) (lf 1433647) (lf 140202833862875) (lf 3219847)) (node (lf 12013756563) (lf 55531042021381) (lf 7047274537) (lf 12013756563)) (node (lf 1286173) (lf 12396644407632368042000) (lf 131407344877742) (lf 1286173)) (node (lf 6778331173) (lf 119311307448473) (lf 140204243271902) (lf 6778331173))) (node (node (lf 40134926016521) (lf 3288702993) (lf 8302034753247350751392) (lf 125354795368476)) (node (lf 5704491029) (lf 179226167279687) (lf 128108474212521) (lf 5704491029)) (node (lf 990879889489084556) (lf 51132995510293) (lf 811059) (lf 990879889489084556)) (node (lf 1324083581899038754) (lf 68725987057755) (lf 3326217) (lf 1324083581899038754))) (node (node (lf 900812294115631236) (lf 4026941476) (lf 1876069) (lf 2080894)) (node (lf 47830836387863) (lf 7969930299079227113608) (lf 68726792478821) (lf 47830836387863)) (node (lf 53328528793629) (lf 4353827965996922093590) (lf 7986798679) (lf 53328528793629)) (node (lf 8560118005452542083208) (lf 105181121517887267174711324) (lf 3244349) (lf 8560118005452542083208))) (node (node (lf 3288473609) (lf 1423205656064000028) (lf 1892455) (lf 139653278580836)) (node (lf 7969714099905612644488) (lf 6241755149) (lf 139104127590573) (lf 7969714099905612644488)) (node (lf 10805780625) (lf 6510288981) (lf 140754468831452) (lf 10805780625)) (node (lf 59926672416805) (lf 139103053652125) (lf 3260747) (lf 59926672416805)))) (node (node (node (lf 11074084997) (lf 4228243495) (lf 140202699612375) (lf 1245208)) (node (lf 1677893651) (lf 117111747322053) (lf 7047258185) (lf 1677893651)) (node (lf 3394345040695296950284) (lf 5839167571) (lf 60480388137040) (lf 3394345040695296950284)) (node (lf 6778298373) (lf 1794139) (lf 141304291885280) (lf 6778298373))) (node (node (lf 9740205152083120300036) (lf 11879702701) (lf 1859683) (lf 109962437656616)) (node (lf 117108525670547) (lf 14362935495) (lf 128108407095464) (lf 117108525670547)) (node (lf 2214846487) (lf 414379549934518292) (lf 2023635) (lf 2214846487)) (node (lf 127005338443943) (lf 68725718605853) (lf 3244303) (lf 127005338443943))) (node (node (lf 112711552868493) (lf 4026826772) (lf 468429893160960036) (lf 125357748158536)) (node (lf 118208171548823) (lf 181426532859980) (lf 7315693613) (lf 118208171548823)) (node (lf 53328528777233) (lf 9076770979996205891734) (lf 8523849851) (lf 53328528777233)) (node (lf 96218878664867) (lf 139103053766869) (lf 3350935) (lf 96218878664867))) (node (node (lf 5436219409) (lf 12349472928) (lf 4353927054535982366758) (lf 5436219409)) (node (lf 7969822190145161560200) (lf 14832738501) (lf 1067481769849749676) (lf 7969822190145161560200)) (node (lf 11208532131) (lf 5973385241) (lf 140754468831452) (lf 11208532131)) (node (lf 3984766962290204639244) (lf 9298154428528259072156) (lf 3342673) (lf 3984766962290204639244))))) (node (node (node (node (lf 1335429) (lf 97318390243469) (lf 53332690001951) (lf 3318163)) (node (lf 1812111379) (lf 140749837828256) (lf 9076843046387410583718) (lf 1812111379)) (node (lf 10537361555) (lf 15906480269) (lf 7449960495) (lf 10537361555)) (node (lf 55528088969251) (lf 123709622509781) (lf 572024230804963390) (lf 55528088969251))) (node (node (lf 13221666949) (lf 16040452267) (lf 53332690051153) (lf 125354526933016)) (node (lf 15944596496389) (lf 125908377247941) (lf 860233) (lf 15944596496389)) (node (lf 121506572230797) (lf 14430150867) (lf 974947) (lf 121506572230797)) (node (lf 95119098552453) (lf 14832853147) (lf 3252619) (lf 95119098552453))) (node (node (lf 110512261111941) (lf 11879653521) (lf 6913024035) (lf 1638472)) (node (lf 702645114753925252) (lf 44535120437257) (lf 15906726059) (lf 702645114753925252)) (node (lf 6375858207) (lf 990910679573217428) (lf 135255098540210) (lf 6375858207)) (node (lf 468400752277372964) (lf 53332555702301) (lf 3277083) (lf 468400752277372964))) (node (node (lf 148437157003280) (lf 1458330) (lf 128108474179749) (lf 125358687682646)) (node (lf 18143619751945) (lf 5436448837) (lf 68726792429613) (lf 18143619751945)) (node (lf 10805829785) (lf 5973401685) (lf 2072701) (lf 10805829785)) (node (lf 15772000427) (lf 123709890928797) (lf 3342661) (lf 15772000427)))) (node (node (node (lf 872488965) (lf 1062946280693907596) (lf 12913153249393756520478) (lf 3285391)) (node (lf 12013707411) (lf 55531042054213) (lf 7047274597) (lf 12013707411)) (node (lf 14698143899) (lf 53331750363153) (lf 13503584176538450182190) (lf 14698143899)) (node (lf 24741763391493) (lf 119311441666201) (lf 140754603131118) (lf 24741763391493))) (node (node (lf 40133852209157) (lf 3288719405) (lf 436899747296051232) (lf 116558702215196)) (node (lf 46730922074117) (lf 1026932878649892996) (lf 128108608659657) (lf 46730922074117)) (node (lf 720662262378037388) (lf 14430134419) (lf 1007699) (lf 720662262378037388)) (node (lf 1368103) (lf 999920078253867162) (lf 3350935) (lf 1368103))) (node (node (lf 110512261243017) (lf 1466531) (lf 15369789603) (lf 1867876)) (node (lf 954848893111279748) (lf 3837319128084159954952) (lf 7315742821) (lf 954848893111279748)) (node (lf 14966579351) (lf 1761367) (lf 974935) (lf 14966579351)) (node (lf 6789194545579406164104) (lf 68725718556701) (lf 3227943) (lf 6789194545579406164104))) (node (node (lf 11678236816) (lf 8389107757) (lf 1044961022799544484) (lf 139653010145376)) (node (lf 396334361072533512) (lf 6241755205) (lf 130307900350637) (lf 396334361072533512)) (node (lf 123705863938201) (lf 48934106505241) (lf 68727664771132) (lf 123705863938201)) (node (lf 1053937981860438178) (lf 139103053717709) (lf 3162443) (lf 1053937981860438178)))) (node (node (node (lf 4630683653) (lf 3288719399) (lf 140202833862871) (lf 85772107743256)) (node (lf 7748434236364146507923) (lf 11953868503918762827780) (lf 7047274569) (lf 7748434236364146507923)) (node (lf 18143888236565) (lf 123709085556937) (lf 139654017663150) (lf 18143888236565)) (node (lf 55528088969221) (lf 123709622395033) (lf 17249067261) (lf 55528088969221))) (node (node (lf 40134926082057) (lf 3288670225) (lf 9445746397716005191840) (lf 126454307012636)) (node (lf 5704425477) (lf 179227241021511) (lf 128108541542600) (lf 5704425477)) (node (lf 990878240020267148) (lf 414379549934633028) (lf 679987) (lf 990878240020267148)) (node (lf 1324114368627269666) (lf 53332555816989) (lf 3178765) (lf 1324114368627269666))) (node (node (lf 42334217805837) (lf 4026941460) (lf 59930162274341) (lf 116561655005256)) (node (lf 1252047977422446610) (lf 8560262138234951729288) (lf 68726792478765) (lf 1252047977422446610)) (node (lf 53328528793625) (lf 9076798002144061571270) (lf 17114783975) (lf 53328528793625)) (node (lf 8560118009301034123400) (lf 123709890978005) (lf 3309885) (lf 8560118009301034123400))) (node (node (lf 5435957257) (lf 174826577051678) (lf 61029808365639) (lf 139653412798566)) (node (lf 7969822190145161576596) (lf 14027432133) (lf 130307497500845) (lf 7969822190145161576596)) (node (lf 15100813465) (lf 53332287332377) (lf 17181941996) (lf 15100813465)) (node (lf 59927477755949) (lf 9298167940976811344076) (lf 3293515) (lf 59927477755949)))) (node (node (node (lf 13221568645) (lf 7449468967) (lf 140202699612319) (lf 109961363914776)) (node (lf 46730922074131) (lf 125907840344261) (lf 7047258153) (lf 46730922074131)) (node (lf 88521223397525) (lf 6107603027) (lf 60480388137008) (lf 88521223397525)) (node (lf 88255274378863047984037892) (lf 6376104027) (lf 3162371) (lf 88255274378863047984037892))) (node (node (lf 84122371432581) (lf 11879702697) (lf 6913040483) (lf 116559507521576)) (node (lf 86321931657349) (lf 15436677319) (lf 1925227) (lf 86321931657349)) (node (lf 4228128799) (lf 119311307530437) (lf 2023603) (lf 4228128799)) (node (lf 95668787273890) (lf 53332555767885) (lf 3260687) (lf 95668787273890))) (node (node (lf 95118293049477) (lf 12416524441) (lf 486444291670442020) (lf 138551887888456)) (node (lf 86871620378770) (lf 1794253) (lf 8389501005) (lf 86871620378770)) (node (lf 53328528744465) (lf 9076798002144061472918) (lf 8389615723) (lf 53328528744465)) (node (lf 11745468587) (lf 121510733455517) (lf 3178821) (lf 11745468587))) (node (node (lf 9731940489) (lf 17181376688) (lf 131407277777095) (lf 9731940489)) (node (lf 1270031589472165906) (lf 15906480325) (lf 1135037413930401964) (lf 1270031589472165906)) (node (lf 11476983971) (lf 6510288969) (lf 2089087) (lf 11476983971)) (node (lf 97318390292645) (lf 9298167940976408625308) (lf 3195229) (lf 97318390292645))))))
set_option maxRecDepth 524288 in
private def p2425571 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfac25f873506720cf4297831f003215ac26c85ee85b70ec416d812706fa1872093c77d024e185c31580b10e6a0ce40c981850a5e0c8418f80030ad616b426884df0b5d049e3be861701621cd419c833d030614bc144856b099a1364093863485b70ec430e83eb06fa02c439a82db06b3091411e806f020a09a40f383ea85b7079c19c8183041a14bc3c24127896a11ca00ec645003a09141ac856706661a141d883a5047a049c16d85990ed610c435d8592824f049c1acc01d047a09142b38333074a1cfa00ec01d0ace0ccc1d283b10506166416dc62d0f161952093c3b10efa18b200ec56706660e941ed868308661e3413e825f003903d61ac853d06bd007600e80bf0d8d00761cb83eb03ce09a41328127020a041c361820b003a1bf401480f505aa0b6c07182bb09711e3602583fc8f1709c43b045d38eda1e342e986448bdf137c2f782dc8f1302c419c45d38ace0ccc1fd878b0f2a05942e987888f2b1e2c1d886250ace0ccc1fd82c30f1208f4006c06f020a09a413382010d8604bc00680990e6a0ce419e852f063e15ac22b82f1053213443c9c5a10bbd1e263c4878b8ace0ccc1fd862502e2091402d878b025a04bc04283a705f20fda3c6c76d0f1a19123c7c4af08d51e362b38333074a1e343c7823d0ace0ccc3c8c3fb0e7f01bc082826903c6080439f812e8f1f159c19983a50f1a04922dfc5bf00cd1e362b3833307f60e94122804b00b6021417c83f7074e04bc2b3833307f604b41ba864c8f1705c4026826104f91e262b3833307f61894096830587f60c14091816500de1e1e0ef8268825b0ec404c812d0e6a0ce40c1852f04261e16266856a8d9b152c32a462586ea0df4312412587f60c1405c8125017e002c36186cc860b0fec3c0830506060fda182c3fb0f020fdc182812f0f071b3c1074781874e1e04097805f0d851e061d382668ee71cd419c833d030614bc18e82890ad6133422b87728eff153c32543fd810a0c1402d83fc8efb09c43a6477b822a0ff23bcc05f024e1b0c135477783521dd6225846e874b05b40bb83fa87470e941d183568cef152c33b477388e6199a3b8c25d0edf063431d46b3848e1aca3b6c3b10ec51aee35d85148ed70d8c21c841b00dd1a1617086848ed314bc19b476384de1d8a3b3c30d0a451d960de851309050ffe13786db0d1d0fee1ff82df07f51d8e27085708ec315742b7475f81a210041ad475d899207ba3adc1a103c6082a3acc1e303011d5e36d82568eab016c0b581388b3f184c2cf80028bc718442f14753809e075a2d9c6110b651d462b8856b04a61c2a3a7c24104fd1d3605a87338e66095a3a5c3c90add17e62fc82dc8e93065424f81ca8e8f0ec43a2c4cd0af51d0e29e83448e830e240b7473f817e02e4005473d809e0b5a39dc3c106711cde39b87398a5e0ce239bc33d0ad60a2426684708e6b0964399c53706711cc612285d3847a01ba11cc2390ba6019a397c3810e411c5e1c087168e5b166c33745bb8b76019a395c43f08f11ca60ca80a904b11c76247871c8e4f0f0c19c4725863a0ce2391c0ab0e2d1c86186842e8be717cc16e471f851e12742304719816a0f0c38c471d887e137422d471b88ba14cc19d471986e60a3c19e471782b61c521bdc37b0e2b00dc07746778a9a19da389c4b108d91c46058833a8c0302c412c418f831e072a2fac6010b530b742d485f48e1f0184109470d806e0e14075470b8a5a116a384c52105921404158848a8423079c10846ef889612c4377470789560c34166470589620742381c5530aba1b2237cc3dd0df11c06058825c8c1f09bc12a45db82ea091c12f82848b7f16fc30785da8dff13642b646fd835a069400546fb854e0d1237cc32906951bde22582a1095e11ba37ac1ab055611ba379c32d06ad1bc619483448ddf068c23646ed889a11aa375c0c30691011602282a305ad17be14c85ef0c26177a2d0c5a10bde0b72374c43f08b51b9e30a85a28dcb0c4c29146e38aba15b2370c4c30a2e089c13246df863a0d4a2c5c537067516262c585250b111b7629585310b0d03d61cb80f48db714c42b746cf83be1b3a36cc23f04f91b5e150846a8dab142428e46d38b2e15da2f8c5f105b91b4620b85590b211b1e36186c704ce1b3e082806e8d9b078c13546cb818205be1f98327068d03d60b780f48b5f0b742d785f88d9310142c346c78172002c12781e904c91b160eb817d03b11b0e12886c1849e002a35fc44b08d51af627a846c8d77155c2c846b98576156c1ae46b78aba139c2b646b5854211ba359c23f00dd1ac626e85228d5f10fc247845c8d5b0ca41a346a58a82113c35283488b8b18542e246ab89ba126c23046a989ea15da353c3c306ea0cf2352c0bb00151a8e0a681128d43142c281869f80ce0b742dd86150be10cfe2a0833f08dd1a761f985788297112c25884828123052c04880de8d370c9c1ad469987e615ea32cc4cd0aed0fae1f583db05c90dc61b886588d2f0c9c1ab4695899a15b2349c0bb06560d1a348c3cf0add17062f680670b5e1702347c18d04a91a360bf81c08d17065412a46898662151a2d3c00300ce168c30a85ba8b4b000c2d385a48d0f000c16e85a50c2217ca342c2e307f9174e2dc86130ba51a0e0b982828d030a3c19b467f86160f1c217467d86d60e0c311467b85420d1233cc49b0c9d) (q (ReplayFast.packedGroup 6 0x157c2b647e78a1a141434f45a384ba168c12b41d5803600940ea47e5861a124c36a4311806a0c4439547e389261f8628585208e57124c15982cc891b12342a885090e551a1624686848fbf14b42b547dd861a10b206fc35d06ae053c04580de8fb70f6c29684788f931f2423547d58ac61f523bec4cf0ef91f6619383448faf14241ed85890ac61c923eac5650d3d1f4e29984788fa30f741a347cf8aca160a3e6c2a30dd51c1e18987068f9702a438b47c980520ab22f3c2b308f10a6614c85ad0bcd033e18684ab0a4103260648005019d1f1e12382868f8b08cc39047c38896121a3e0c545068d1efe1ca83488f7b17a415a47b7844a1eda3ddc19d04b11ee612780d887ef09441fb47b782fe07ba3dac2b50bd717ac2f945c188f611e40d985c08ebf03a43af842a8b83170415a47b38292037a053c3d7082a10da016c02d014e03ba192c323064a1a1a2d3c0d501a6169a3d8c2970b5616c23d7c2a108de1eb62a083488f57154c20285828e7708a40df46a18a46147c189830b0d410dde1bb873a828b04f40a2842a8f53110422c437b8e1a04f41bd47a78be6110c2d24657852a065c38d42cb806e0b2a2fac3850cad0f4e2fa83d28f4b137c2b5478f88861e3a3d1c44b095e11b23d0c15f006603ba3cfc50308f1063e016818e8f3b00b40cb81ca8f37056c07447818eea1e0426d85e082b3136c26784570bf216b4190809f067500c6018815901dd1e662a786de8f2f08b41414795832a09623c8c1950b711e3e0c3845a8e5b050c07445d782ba10ba10fc5970e59000e00185d6839308c401b830d0392087c290478d805a00640e5478b86160efc21447838b9a06da2e1c4f50af50e8618f83b308060e8206bc5c301ad058e09f81410b0d00fe01f81628f031dd423082930bc11df626d85f28ef314242a885828eeb133c220845a8ee70c7c1d983388edb0a7c3c7476b89da15ea3b2c31d0e4d1d7629882588e4f0ddc05587268eb70a2422e4755851e117239fc5010a3d1cf615882c88d93154c36443db8aa20f6a39bc0670bd60ada392c40308121a7a391c03102be03ba390c0370956072a38fc32106711c3e26e871e8e0f0c2c34f462b899a148a311c0370e0d185601b83810e0d1816200842a881f181420746118b820ae2304c5570a221202303c51108a2132a2ffc24104be09f21acc25106b20b921b8c647070a18721b6c36d06e2187a1b6c36d070a188a2fbc38306fe187a1adc0f506b6156c15f45f1849609342d244e586060bfc1a5408589ca099a020c0410109172e26c86408a7715141a544898c56065431a4485890a14ec24444e58222002a0cfc59f0b4a172c2f984e5033d17761bf87208b5b17742d645d98bba17622dac5dd0b690b7630382dc8007181c00145e58c0e17922e7c6110b9d17ae30885ea8bc318542f840cb8c2a032a2dec6150bfd16ae30a85e08893182422442dd8bee0b72033c5bd00cd000e2d580028b5b16b400146e786e61c8a367c3670e491b1e2ab8764808b0e54022421189e2084235dc48f0dd11a36112868c8d23089c3ae46858a1210fc23d46838b32105c21b45ef8ab60aec240401d803a17bc2ae862d04e21a4232dc2bb0e79170e00186e70b8517be00e85ef06ea195414186138b3219322f7c5bf0c5907fe1e081fe8b7f0f3c3be45a3849a092c0c985a487d7161428f82310b06147c0a3823704ef16fc13b422b89621dd20f1c1bd0455032e2d18002803b0074006833304fa09840f180cb034e0684101800b020e09a21edc5090b09007600683db003907960f2820c87b70f6c1f581388ba70f042b5459d884a16722e4c3c10add0cc629a845a83c7078c1f58330819704e409a8025020e032a16dc3cf05b516e622d85af8a6a0962219c27104ad0cc61988139026a082c0858107098e032c172801b05f602120f1c20d0426078c1fec05f07f7002c36183f7820e099a1edc0b9017e002c36180d983c6099200ec0d9003a0fdc02f820307b50fde3c18134803b016c3aa820f017202fc00e43eb80be08141edc6c304c90cc609a86cf04150366109805b04260834387805f03be078c0f386c300de002c1728105017203641988096874b09c41d88756873709c42b7412786fa049a1afc04f01f90d660f38264860b15742b5423d8162095a0ffc73b0a5e15ac26f84d103fd049e0588734803b078c005400d8eda1914006801d076208f4323861d01621d5c138862d06b2049a11ec00d003a191c2b38333074a0ec411e862d05b709c405a8756847b08f4093c3eb03ce1de4093820b099a13bc0c1871f0c9d08f611e82450e7d07fe39a833903260614096c321063e1a1a093c3eb03ce1de4107400d8eda00343224125889e11c201fc12700cd003600e856706660fec1d8803f048204b413083330736091411e8241024a159c0378165020a0a04134800d0b3a07fc1008267025e150c29f854501321cdc19e84bd051e1dcc313864108420d6c068870c825b159c19983a5048a08f43c8403f803a049401f856706660fec096830502e2016c13e8781025e09841fb81070eb60c0c38781a7001500fe00e803f024b0de41ba865a807f159c19983fb025a0e94092878100b60fdc09782f9020e0ff401f83030016078c107416180ce0584093c5b90c26172200ec76d07620b0c2e9801d05b6186c1be80b1024e) (ReplayFast.packedGroup 6 0x15dc32284f110b50a4615c82c880a3014431d416f852214442c6405180a2055e36685990da21dfa028c5290a56014405882a302ae1ff4219863282af153c3268157054601440b783770c721b9c32f437786fa14a42cb857907621e220b7c051054605bc2a685290e4e18da0b7c16f00a10a8e3268051054602c4294837685470a8c2a7c05101621e543274489831a1f12151c1570ca6165c369857910de13b444c415780a202c42a581570f2a19d20abc0510a9619bc1be80b10a9e153415181570cc10a8e33b816f88960df415140518c9205bc02884a907031224327405182de0144326880f0c590146028864c83930a9c17240518a9a19440b7838308aa0394028877f0c8e0c9c1c041578392055c311405180a21dfa0b7c6cd0cc6194c29585ab02de18cc394866a82df16ac0b784a90c6202a43ca87170cb918c62cb85270ce618d422d84cd0da505be2d5854d02de19c4332863682df16ac318832707121ae425480d10b5618c41c1816f02b618b2318c54f0c62199c332c0a90f29198e366875b0ca619341c186630c5a02a438b86468cc7153c2a686690cda1994193888507ba198a334c54f0a9a152444686690c6e0c9c1c488850152056c1d8875e911b0a84295844b0dee12bc0c186d704b213b427980990fff1be4172475b8ca616ae2cb869c870300dc256854f0a9a149418681c90c460b3c15c82890bd216ac0ab8099015a0d2c14d83b105e215aa0abc7230702055c30844898a4e2232151c4af0ffd014619382a1095e0e2415d82d705a60a8c028416f864e149c0748099015205bc1a4863509121d6a331c2bb064e221425783ef063e0b92317c66307da18ba44cc3e105c903b60a180ec912b026414488949123060c448489785120b3a44ac3b1069919ce0ca84890d3a19ca3f9c5250a561fca449c25100152246266846c911f0c9c44246818a520f04340488d832a136422d42a989ee06b4154847291170a241a6470590561c12444c345004e0d1a360c08f0d81221e04c8258910b0e2433d47958a561e52441c3b10af5220624f845a90ff194c324887d87e618b243dc2a106990ba621582e908591ffe294852b01621c4412c82890ffd038e15980e28baf0c4c2eb45d98bb209d22d6c5ad0bd921e604e80ad0b5921de120801c8e3f0acc1a8411b89be0f442b841198236046421545cf8e3e09720dfc5cf036d05fe0bf81be905b063412e475984e220b2320c1bb0eb112ae107820b099a060c22d449d89561274320487389de21ca43ac4f909e20b92439c4f705c912ae24f84ab0cb921c626c846085470a8c062834890df15dc1818578810304cc09b808100c91c7e05985f082b302c43dd815904b102be0578656813f027c38f486d846e08c4392486b8aca100c2c18519085121a63b5857b09e60b923c1c0cb0f05154e18e84050aa60d422c3c5870442160a0f5c1eb04c9219e01b864690cb077c10547e1898e09923cfc3c50ae1064e0c981850b491d66127845303421d623ccc3c10ec1072625581c88dd31254374440b8aca102a3b6c2310fc1079627781e4874315941d0460988961db21b3c3670f310c7e228860883cb06940f242b5863e0c842d685ed0bf20ad43cf408383ce09aa028c08300a1218e150834890c313c42bb40e3861a124c164406980d2012407180fa85230f8c17240858522067422e400584a2002400280848fa7124c15987d306a9217e27a82128f6b101420187b48ddb0a8425a86ec90bb0aac238857b089a216e1ee83ef05c91f0e25887c290b313b42bb4857899a14720acc18b02b1209e2498509104d215622981bb09050c3e187842c90a70c3c1674851851a0a44343484f804e0ab2426c55d0b05212e26e819b0d75211637a82ab108a1134424c3f107be0b92423c349068e0bf415748458dea03142a0834a9087138437148418356076241fc55d07b520f61d88578907710242c3483989b20c12342c5510d0920de26c85d285a3120c168848a906b03041ca834c906702b401780ee80ab015407d483181ee006c07d425b8662096a417c0b501521882416c55d0e9520ae0d588298346002a413c2b30aa6101423c852d0b050e0601b838101dd20963b78644904702d436748218e7215aa40fc195049a027412c44e789ce09bc19dc19b09361fba0acc45702b20c7c19d43b7876e100c21547a7861a10a2220c4410f4d2076284847a90370f2413884d90ae1203e1e482710fef02a43ab47ed8aae203a1dec3bd0fed1b6e138825d04aa0284059853104961b6c2d2856d077a0f443f648198c1e205e298856c902b0edc20184288bbf092412a45af868a0d1c14480990b5e11722cfc59f0bbe0a5a409c2710dc5204613886db04a9203e289858e8e9b0f0c3a640f981fa052407c45cf8b9e019a406c21b042e11ea405c0a104ad202612a853508b9201e0c585a4900b0654230411d82e20594037410182020472401c07500ee148a400c07700e610b2301c53508f505ee0bd825489af157c26b856c80d701ac02944118c0610423f9c2570fe615ba3ffc18308dd1ff605883768ff714f41a447f9876a1fde2b0856e8feb15bc2b682f3076a17ca3f9c09907620d1a3f8c5bb00ce032c2f8809d04ad1fbe19882548dd313640ca86e88fdb13542f947eb893e06540e3440b8816154c28485828fc312543f047e989a2))) (q (q (ReplayFast.packedGroup 6 0x1e561de87e9100d0ff61fe8731020a1e52403c11b014e17ca166c26f108501ce03982cc8f930c4c11b852287fb1ee41fe4751833616e2379c16d04be013c1c780fc8da70f0426c875107821f221e3c0670da61a7a0abc30d102a14ac20283c7085a055c0aa87e70de6148216bc39505ad1ff63bf8081821602020ffc37503fd1fce027825f03b11b4e36987748fdb1f9c379851e8ec70f043b147db8462033a3e9c26d10591f4612f827e894312843f7404380862102393c11d0e4e077c090820e8f9b0c9c1c583468d1702b434545db85420e542ed47c989b220823e3c561076a15aa0c7c233031d1ece1e7883884e709cc37147958e4e04d23c4c4cd0dc51e1e15083f310691dfe3b582ab0ffd0fee0608138824b21cc092435386a60d4406983fa8eef0fc414e88348e2709bc0c687128b6b02742da471389c220621e5c44b0e250ee626b83cb077217ca219c4b508651d7e19780db06b91d6e1e4872880ab20c402a40f181e2022c3d947558cee12d437a88288d130a8434484708bcb130c17245d1852e17942e8473b8a1606cc23e41c7831a071a396c23704621a7a394c4e104e615c226ac55f09aa15aa2fdc5e30bf5186e3dc861a8d07135c2b883c50be5140e28186828e4f1e1c08e471d893621c20f6c1ed04c9023e046808f01051bce2c1858904321f52076c13f01d9022604485388c4713bc31146eb8a7a0d2a373c5f30ac21fd2369c19d100d06e61df83b3066a06e2368c7df08b5189629688808a2b0efc31244c98992089c28a46a3827e1cb22fec3ab0d450f2e1e584e90ae10ee62b083b88373110422e418183720602180c3010bf91b363e4846c8d971ee432246c78b4a1af605b868b833209722d2c5a50be2062430745278a4e224c2a3468983060972341c44508f1124e24984950c791a061a38889017a002a191c39f06460d4233bc2a1096a176e35a85db0f5d19d6284849308f119ce014800a8ce302f4062800a8cd721d42bd4211809e010c4234021842200842d6465b896219aa15ac31d0569154e1b285528a5312cc32d416f834a05ba15ac52905690dce2a883728b5b0b842d645cf8aa2173a337c5550fa5196e1c7865a8cdb0e543e645ff89621dda24ec4250bfd0abe161849c844b0c04157417f844a05fa335c44b0c6d19a605285b5849a095a01dc03b0b6a0c521dcc3b90add199e0c8871c8bfb008c15641fb87ea17f20edc1db03f5198e10e847a8bfb13cc2bd45b58b6a17f22eac5d504e918ce14a85f08c6313c40f3820c8c4b0a4c19e4623889a11b2303c4f90af50fde17783f68bff0e0c31286208bb7030c35245cf8a121f6a0d0c1a10376074a2a7c44d0a9d172619487d08b5b13c40f38211041a090c03145998c96209c32341a7834e0684005454984762192295c40506d21e9a293c4530a4b093c2a34433854a11ca1b9c50906e50e061288688832f065c1c04193816a1cd419c832103250a6e12b801705350abe01182ae87f716b415b43f785e611820bec487090205f439d431f80f20c7a1c0c29508b90dde423802906910dce23d852d0ef10b5e02782a1096a0b5a0a1c44d099502fe0a18352814f02fc053436785e2167a18fc07d08590c3e06585cd03690bde40081ca85b30f0c411416f89ea04920aec40506cd055e0ae830e814f064c05340bf849a202a053c5cf04a9014631180510a921b3405381570efe187431d8417071a02fc12f859902ee1a0c21c82f90f8e0c6a0abc5490d9a1dfc028861d014e18ec05f816f0c9e19340ab86530a4a0dcc26c856d07f618ca0b7c6cd00a21874053863b02ae194c258844b0d8e18e416c864d02de0e0432442d984de07f62ff864482df1b343bf80510c3a029c31d84b108961b1c31c825f02ae194c292838b064e108425280c1017618b400582710d2a1bba0abc5490d9a1dfc028861d014e18ec2cb87ed0bb607f42c840bf871e0aec02784b30cb60c7c16c82f705ca107437940a782ae1b3405f859900a215243bf861d0ca6105c1c681770d06003432480a702dd02fe0ab86630c9a194c05f838106ee19221c0c5250b910dde05f877f07160c9c3f940bf8efe09c4137862d0c8a1ee40b683f7001612a405f805f02720034324838b064e10841c041578a56055c1bb868b0c9d0dde3668597038614ac12a86a91049055e3bf86cd0b2e1fb40e185270a92198c332864f094606541bb86490f2a02d4316815708b6191c26682bb0afa18c4303817f08650dde1c586cb06ee18b2332c6a90aee15e427686450c6209b4316466380a21872210c2ab0dd507f6210806e80af138c02b81fc8cc30aac32ec1ad08e118e60ba816700dd0dce327864706e61922025c04b01f918de0d486bc8c6b0e2c36544a581ee03f406e804900dd0dce1b9868082af149c252875480a3055c028463384e218b22fac37d0be910ce2888451091501462a686510c9a10cc294864900a21ff432940518866014436686490b2e1fb43bf85290a92164421086b300de0a0c0b887270c5918c61f083f505c910ce21986238a9a19422a7c4ed08e110ce32680510a4a10cc407862d0a9e193c37f83fb84de0fec32280c50482069c02f820b03ce077c424811d0271153e258844b108a0fec292852b04aa22442b643fb84de191432083fa88671b3429586530b2e16ac31680a904ae0dde13682a38af2) (ReplayFast.packedGroup 6 0x211c28e419f8142067a25ec55f0ac217ca03ec51f00fa1472148c391070e12f414844118a3e147410c807d80fa08e21b7c59b0e750d9e1388794814f09c41de80a70fd217ca0bdc5b5061e092c0bd401984aa20243f7824b049a00641b343558966130218ac44f06290c8e228854681ab0dbc159832306aa1c7c2f080d50821179e1ee86f081cf06a4073885e8b03114426543ad875a0eba29cc54d092214241ed852d08f50cfe25a833e87730cac00542f585ea0ee2260c453037620021afc39706bd043e08782688893112415b87ab0bd2158c2f044498b0214e422484c08b7b185c30d8670898313042f582b6847f08fc31c4497889612c437a8485001511de1ca867a884b1094215431f889611b217bc40506d60c7c17b4449880a14cc1a8852d08ee1eaa212c07b08510c7e202831e881f16a420743d584a2099c086806e85df136436d818b033a126c138856d0a6214b42af856104ae11642b8882d01420bbc428859e862b12d435a42238446070200cc019002e097217ac6690d8d00ae11b802b03950bce24b85e685bf138428f427389c209ca16ec4e1095208cc3b342c787b20fa417242b9886e0be421c4191893613740c88233039611842918803002a0b1c18a4291857a12020bcc16902f201ba026c04d03a5022602885f30b4617c416e868708920222117c4250af1076e1d5842282170ca41eb867a811b0a8441a87fe801302640f880e50216045413680090026095c32a824904ce165c132808d0d2217f42c9410b8196159c199862d10fe03143b581fb05ca042c360826681cf01fc0e740cb83e2212433c864f0706039c06585b88313156c193879a81cf066c32740cb8ace039404c8333015218b443f85ab0caa032c0cd81890c9e21e40fd876b0bda1a6417284cd0df2172414482a10c8e0e64253830d0fca0d3c14840cb815218b4199856710fe0264065884b0c9e07ec3b582df05c9032e054862d0b56195402883330ace21fc04c81f101960d3c20280e70c8e2154327867910922194445846081cf039404c82c3094e0c343ee839901ce225c1a640cb815218b42d586550666159c43f809d015a026432583270e820d2c3238289094e0c3416482cf057200cc07385e90e5e1f742de80cb073e10241ea861105ea0bcc11781da90cb03941b186790c9e07c4424834f07320b0c4328653033602a4056845b0c5a16ac29984430caa10141a9486589ce193a3c9c793052d215622586f7054212bc304883505ca1be404c818304ba096413682490f63099c176c10b0c5901663d8803c801f003c17680589093191426e864e908f1404240484587861cd2421c4a70c7921062cd87fc8afb166c2be41f7861a14243f281f70a4120ee0e38233035e1c22063c115018d0ea61d48546875b0eb42a3450b8a1608bc2904829895e112c36b479b85761e6a3fec3e90af91cee1f2857885bf1cec3fe408185be020216bc39505ad1c7e2aa871e8e770fcc2e143fb82da0fea33ac4950e7519362a886748c5f0e3c414442587ca18ba1fcc42507f10e6621283988847109421144398872193221ac4350c9910de21b864c887710ec326417982f219320b4c1690c99104e209864c87b30f6432643d787ae19320bbc1770c990e1e1c3864c871b0e343264397872e193218cc3190c9910c6218864c88331064326441b8836193220ac4150c99105e20b864c87c70f8c32643e987d2193218bc3170c990f9e1f3864c87db0fb43264393872619321f2c3e50c9905ce0b9864c8b37166c32643918722193241ac4ed0dad182627986089003156c15d84868f0b06a41e546b780a2160a009c5b50706014432880a902b6095c077825d0a62092c00986a301ae101436488010b0e09da351c6a310751a9615083950d4900260048007018d18960ca86da8bf70ec43c2424389b218942b5423b848608ec03740df8ab60aec06f431585ce0a5c2fd83148cef09bc35b42d7854219dc16b81a303560b04005832701760d223d7c44f00151d4e12f8752867f0a843d7833f069520c62258546905b09c41e7857090530aec3af46b987121ae23fec3dd05be1ff2355c19b0d55209e27686ec8eab0e543aa433b89ba0cea0fcc0990df107ce0ca880511020a2429a88870df1071e11981c683d307e40f9851e8303093c0f48180904b0c9c2ad85468fc314ec3f04485837612120b1c40902c610aa3cdc38906ad1946054879a899308cc28f447588ea13221e5c3cb0ca1149e293865090432154328465b8cb61942115c22b0ca106860d0865082fb05f4328414b829619422ffc5ff0ca114a629486508e0b1c1432846418c821942168c2d10ca11f0e3e186508bdf17bc32846bf8d7e1942304c6090ca11e8e3d1865083c7078c32846ef8dde194237bc6f70ca11c2638486508d731ae432841bd837a19420ddc1bb0ca10aee15d86508a27144c32845118a221942229c4530ca111fe23f86508aaf155c328455b8ab61942258c4b10ca112ce2598650895f12bc328468d88ea1a320e0c4750381122e2458650890b1214328448389061942243c4870ca11206240865088a31144328444b88961942160c475058112e623a84b8896f11d425b42bf88ea0afa25dc475097520661418281048209822fec2670b5617f240ac22d0e411a863e386a09017126c29047bb815a1eea403c25f0501)) (q (ReplayFast.packedGroup 6 0x5ce0b9862c84771f9c18a414d85121cf423141118b6a1a2c0a6410d861a0dfc167405d84a20994133819f022204340378359047601741094321864e1ae20d4c24103510bd61aa862f0015015613c8054830b06141258254851f15fc2ce41c583d21802076c48f0a9a1424342831303c606cc40586d5046e071426784db0fae03b434f41d784b2201444a856a824b0694092409b81a6026c074414d829a135c2d282f50fe900fe09e803e838307040eb40a38642028c19c41b9852a0a3a096c77508c21c6c22e84db0372110c09645c3897a0b921f9c4ef08d906a60d4864483e30fcc32240e781ce1912004c1f1001102060f8808085530aa432245bb90be19122d6c8750c8916ae30386448acb1984322423b847619122b1c7850c8915262ff864483430684322453d8c821912297c8610c89149640c8644811f023c32244ff8cd6191227ec5490c8913e631186448107020c32244f78cb619120d3c1a70c8913d6318864482df05bc32244f18c6e1912277c8730c8907960f28644895712ac32244eb8e9e1912274c1f10f6d139637e864486b30d6432244d58e62191200ec01d0c89016e02d864483c307843224205840a1912101c2030c8907760ee8644841308243224207840e1912100c2010c89079e0f38644898f07c427f44bd89e2191225cc4ef0c8912de0f884fc80bf017c322424184821912032c1f100c907be0f881ee841f083c322406180c2191202ec05d0c8910e627b8644885713e4322420d841a1912109c2130c890be627a8644835b06b43224245848a191217ac4e90b4a12f2170c38d086d0abe13782f4841721dc32241df887210dc17c831a839f1aa4322416784be01b40b384a481ff0e2c07f419f83be191207fc3270d26222400540d9839e074402784b680430dac1c1837f06ea187432586490c8e0c9c336820b06fe191c1ba864906d6192c1c1861d01b218ec010865305ae193c07f84e7079209c436d84d50eae15c41de818b033a067a07fc0ff0c59008606c863b04160dd4324836b0c960c9c1bf8647070618741b186350c5a0abc42d88270c9e123c17086af00320a2413683490c8a02ec0d3802085c318ec0c1819b0b5a1912157c88f0fb2193c144848f087e1d1422c40d9870618741b5864b06ea19241bf864705c20abc329842b0c9e065431a820b064e0d8c31684b90692026405d82590fa6002c12480d90c8910ae23c888f106a216a157c20b06ea19241b5864b064e0dfc32383830c3a0d8c374864f08f2218c2ed82af0132060c3ae42e18386082c1ba864906d6192c193837f0c8e0e0c30e83630856002c05d82e089730a24150864f032a1aba215c3750c920dac325832706fe191c1c1861d06c610ac4318099018218b43e986ca8857070c25c820a874302ec3fd875e85c3218c25c420b86ea19241b5864b064e0dfc32383830c3a19b41c1861d06d6192c1ba864906fe191c2ad862f00160e641938524822f082c32240458ab618bc15d84b306aa011400540ff81821bca043c4030aca152c1d0816305c21dcc21585c5022e021c07f44958b42182c27540fb81f6022c07e447b8b3615da23cc5410cda1a92092c1250c8911de0da827688a708dc0b0443b816e195a12dc59b04b50c6618c843a84b715e41f683e5058e185c430882f0c8a09b42bb84cd09da189c24d819b04b511261c8867a888b170c32243fd8af2216442d437387ca15ea10dc523043614720d4c4b503521fca189c4950a120c34189830b03c60fec1b985890b0606cc296852f0ac61f5423c85e100f61ef21fdc4950a120c34189830b080a10242e084450e4a1ed433a43f3801a174c1fe84cd0e4e00721dac4c30aed06960d286448733114c0054365835219120e0c6c503810d1e433863a866f129c3b340bf880e04fc216407b880e02fa039c07b00e50c5620287ab03c61624298852f08920d42183c3b510d61f1a17fc3c50f490b862c384250b7506c622381b110390b4632e8644819f1cb406742a98a8a0cb419782650f72002c0f382a905c90ad61b28336855f11dc2fd86d6851f10fc1478293056908861c3869683c7100c3e7412d825a0cda0dac2210cc505ee10e81b4829b1a0c2b685a50a62066412a40cb87b611ec10e817a80130204323864906de032c3248645029a002434c84fd07e61a6426381e30a8a09920fdc2350dc9078e1a3839503c5002632280c100110536150814d0f0e00220d1c1a30629032e3248645019607ec14ec84b0c9d032e322836f0b560a743bb82e107e61824065834d069614ec2a0853d0d321b8413287b705a1032e04c8699099a0abc0658626855f126c3a8408181021922117c2330d61078e065861c823b0d2c30d834c810308bc33880810d3102460de81ce81030b0c1f9811d01221dac3bf814d010207220a6c3f30ed61ffa08ec3f305fe0c1c272834d07f6186a048c3f309fa1f8426184c705861a742d583f30512089409c813707f6047413d814d03d614fc2a287c101220c341b1839906c20ac415f81e3055e0b22338c0c1045e1914004c0090c3908be08a859b045d186e193839883db093c0f645fd84a60274368845b078a110211fc7d1047e201a2f6c1bd0ea5109e3f387ed084e14722b0c15b0bb9076e1938387068d042e1c8810a829b05340ed455f889e1492260c09106b5118e266846508c6) (ReplayFast.packedGroup 6 0x1fca0a9c1530546194a1bbc55708a2144424142a382ea165c151415382a6194a0dcc19502d5054e1bb84e70c92044c1e1849d02ea165c32781b90aae14942c881530c0906e61e1849d091e20bc39a81b90d4d139e1bb864f09ce044c0ca816b0c91139e0ba863b04be139a0dcc1b90671139e2cb84ea86ef0ddc32943898be21752143c241050d0dde0ba85970a5e0bbe437857904230f8417240fd8b2e0e22048c38b06ee08440b380fd0d66024431c40f9809e12cc07c80fc853b05942fa417582ea193c273865282eb0a742cb855705dd03e607c86b30b1901a60ba806888b3016422c455581820b941768123026e151602f86c2813f0f0c16c86510d4e049c04f8145052a062c06b4407828a101c36f453b8fde17f42dc41f3894607ca25bc51105d505ae1ba80b51089048e0b5812280971b2c060839500961514128866d0015012e0b5804b0085118623086d105120ec429d41b9831606e20b5c16b008511d613883be83df144c0f742df8c2611d42aa865682270b7c32781131096155a089c11305be184c177c58f076a15dc43784b685bf044c30985aa8227044c32941798482195a089c2ef0226193a0b4c61302d20a12089c6130226139c2754169845a0b7a089c5ed04be139c30981790a4a09940b4853f0caa044a2f6c49b0c26195c116824105bf1acc20d85930a020b7a23ac6130b2214fc23a41138c2605e4132826904a2044a034c25f00d1047e130811e85df194c31d87130c76194c309864f0bda0bbc32bc173050517b62518613045a135420d859309b21cfa1adc5570a22163a070c38707660d6c07084368b2b14042ca40438bda010c0374655882a164212dc25b0c51172610f873a824717b402185c90271047e0b98613050100a60b8816500de1b2c0cf804304d209440918121023e002c29d8029022d19161aa81730d960e64320c0bd018a002a31bc00d0c030074100c4d5020a08021ccc133073204e2262c5910506106c26a4039807204321dfc3750e990a661c180b10c02049c2c5824b049a0efc14c442b898a130c2f743f988560fe2102c2ed026a0814134414987b205dc0a4463587da15e223ac59304ca164423a855680c30fc403081388c67017c00546318922142416f462f84ce0414037461f8502185e0b284d504fd17d60b8806e8bdb041413345c980b601ba2aac41b0d65141e01b810c8917155c288817f0915088e2258557063e131c28884810aaa0af20eac5070fb5010e0cf8264800f001c0ea8223008516362f686388aff002c128810704cd0ea609c81330d960e6602f831c871321f42bc43218182172427f4189864e19b419081890c2e156c36183990751053e1c48045029d0d0e1a1884e8aab0ecc2ac858c84430ecc2ac822086f317d41bc861e83df155c2c7410f8712053a036c2e300da07bc0874321864215fc0c4428784be05b4143435b864e0e1c2ac83b30aaa0d6a2c5c58b04b1080609a820104d1004600b8011021918b606087cc8c4f03141dc462383ce099230dc4cd09c20d94236442387be1ab20a7c3270642062406f814f0b92108a1aec35d0aff053c211431d820e002a041c10701050ad618e82b4816f097412a80b704961a1a1fcc0610425045608a83f8819b04540664063822a018a089c1150225032608a80c8825f04bc3164135826a18b2098c1310c5904de09b862c87db0fb4316416582ca18b202dc05b0c5904ae095862c80bf017c31640c5818a18b208fc11f0c5904a6094862c82e305c4316416b82d618b205cc0b90c5902f605e862c80c3018431643f187e218b21fac3f50c59048e091862c820b04143164103820618b2090c1210c590426084862c820f041c31644238afe108a28bc57f0a2d16562ca86548b1b163432a45918b2219522c7c58f0ca9164e2c986548837106c32a46138c261952288c5110ca9107e20f8654883b107432a45138a2619522cbc5970ca9155e2ab86548ab3156432a455587121a6a0ebc19503ad03562aa80d48627154418943fb8aa20fea264c4a90991039e12080e685e71554179449f86ea1b4a086c4a70219015e1368056845f127c11741b18aa206c21f9c1a507e5016600a8058899715742c24385870a1c521d0c38b074101c622684ca801f01c400746178ab618ba219c1ab0865050e27681428b5715e42bb84bd058d0da623c8368882b105432a4581899a205a059c3ef0b55028605980a10d0d105e3b982590e3618cc2f942eb83ce1602173c2e705d611821d9c4170ca9020605480b1010218b20f8c55d0eb207c2043c3b3010d07c60f8862c827304e43164133826618b20f5c1eb07a9132e25c856482ff05fc26543e187c218b2260c55d0f550f7e1ef862c8827104c26083ae86e303941b842e187c61bea0bcc19f02f21492168c2a505a1052620982e081e30cc430040e1829203c40ed80e0890b2084242855b0579182e411864a8c0f097c36c45ff8b3615e22fdc7130c75176e193838910c50496150810b02491716294864a82db05b43164069809203ec03445b584820a1a2d2c1b5028e01f22cec3b107920d34060c0c10c59135e31683b90d01118e26f879e8677002419d43e782be200c077436985421d5405d832b0f7d0bd62ad82f4801309b4004862c86ab0f9c31640e386d2038a184c375016a1dca167c3090a41015e119818d00ad)))) (q (q (ReplayFast.packedGroup 6 0x171c2db85d7085e051401e800f00020402042c02b002e000c04287590c5102160158003101e194a016c02b0706005c2a5864f0006056c1db802d0062191c33f810f0c96101418a809b085a141422086870a321e4c0c3845e809721f42bd40038062192432780030096005443e808503e602cc2e1857a800700c43248085000502760158383002e152c0188647029e1014174832506a5000e327809f0096126c2b380150006060c31d82410241000e327801506621fbc2dc845b0f7609d404e844300050216025887d0e89012e32980170aba027c01583830a96193c24d84d90dfe021418382ff0096094c35183e7084d010e0b2817109aa01bc0cf8043041d027e04f80a50c3a21f400a816d018204e405782250df213fa057c87d072a0c82052c0310c91028e1ef834a813f193c00b80150062192430e8653018205b426c83050762048a018c0a30c9e00ac1ba80b1013e0054052864f014618ec120849b015e00c406b80f1030604861fc84f505ca0f84176857b007708140b2803a814b052405240a38c9e126c09681490056005c2a58375078602d439c8163067a0a2419c85330a2a0b6438c83090bae028c3f383c70b0a06d430e81210c8d052632781b9005504b605280150c760a0c30e40a58c9e00ac1ba849b032a10ec096824d014a0962096c02b06ea005c327849b010e1dd40188015025a0a4c2fc85d9016d02be32980318056005c2ae88370c9d00ae01580af002e193c01884d9060a128c40283350f2103ae2cd863481af0df4327801502b214dc388829508ae0e243804031815e00c40b98015041618ea057c031002a194c1f681730ca615f410285ac805700ac3244031805600c43244085802e20e43274031810a02bc12d864f0062035c057825b0ca600542ff863b07b20fa4093824105ca060c27a40d78ca60ec42ff40af810a193c05784a301ae005405a819504b2182c12485350ca6116c2cd84cd0292210431182e481af02bc1e683bb0c9e128c05a819504b214d4125824d032e116c2678686815f021400a81770c76194c12f819a815709041514085802e1ecc327403f8a62092c12683db043a0c3a018c49b01560df40578791032a207c26d84cf02b2049c12583bb0d0d00ae00a802b006200de0bb81e6806305d43278625032100ae01581750c9e128c00b855d032a152c0e183330486136431288710dd21dd41d883f711020a241e9843d0a6a0e7c12c81d70b06026428086eb052100ae12d801500621914161864f02ea005c40f81950946152c19980a904b214c429a824b1102117426d859f00561e74118851b0b0a160c0a382768063193c0ba819504b60054018817306aa0dc42ff865f07521c8401b8099046208dc077803f01d500c61b8864f02ea065440f80a904b200c429a824b010a0dbc32f4085832a128c390870d070a021411885a7027a035a0f3c35501820ea20bac1750c7506de365800a8337166c2da417582ea06460c883e50ca506462ff865282eb005c2ae864f0dfe09c426c8305076200540b981750a7a0e6432780170aba1bfc138864082eb193c00b854b093613642ae8015087e142441f85a50ef1054e1d1813586ba0d5a062c3f5042100ee0b8806f033e09a200ac017002a19dc3274015802a193c0cd870f09ba12840048652802b031433c864f09ba066c09a8233032203c411782e70e921aac4018015007504d609a864f0676194a09ac0c50c9e066c33c84dd0c76194c09a80f104b504d62cd823e818b031432780170cce08cc33c84dd099208bc286830b0fd61d243c786ab002a1e443c181b7014a1742062c647002e193c26e819b0d76031409a814f8c76194c324814f0c9504d632784dd002e066c35d86790a9610141b5870b0d6e1434364845b03f614cc1a8807b0e6d0316327819b0cf21dd409a8375018a187209ac64f0cf2066c26e801706ea1aac14486bb010e1e042f482b70aa604862e2863a822f097c294838f05ea009c07c4113844e145a082c5ef085620041148516818b02c428a80b1082d01061ef83ab0265005e0a98263002e193c0a981750226010433c80c5093e04140148648820b090431d40c5832a012a020c11302a6193c0ba8017008205940b8806f0096060c0728261015b13f40cf8043824209a2020c64f0226054c00b81750096060c072856704c20904365804300b6084c08b81e709f60c0c17d813500820c72025c4d90f8e126c2dc80ad0a75010e0ba864f0226054c36584d90f8e126c24f8043049209443dd853b0306012c037863309f9012e36581050016192402f80c5025d005e32781530096128c0898195093e136438e82430dd21dd422d87c7078a14d42f085f304b218342f18017052e0cdc18682310a1e1472025c1530226193c40d804a84c7044c40d864e8097054c0ba81130c9e1144131804b0c4218641208029805209f2025c4d902da099c141804b04fa18f41168336850705b40fe426783fa18fa131c15302ea114432786790506188430c82410b7a1b2c26c802900c2099c12884610016060c02f812f04c6045a133c26704ca0bb40f382e48507054c0ba864f04be05b431f80c100c2172c365828304f2120c091c1230a8a04e2241c3b107be1f7c172835903ce002c02f84aa85070a0c11682450a3e010c280853f0b1d11463278153022619e424f42a38966) (q (ReplayFast.packedGroup 6 0xa240c4806b0a96014c19980090c8e0204253830d021a095c3d0821b005e14c412586a30fe1014e13183730c3a098c0f982530c76191c3e5802990fa08aa00bc4ad059500562b38007002e00a400a861d0bf609bc0c1825d01520b7a00bc0150052001c14682610c760d9c309861e802b00a40038017002a17ea00bc053002e028e1b3863a802b184c0c481ab0029005e2ab819f035603c402f86c3002d014e30981890aae067c1aa861f01c2098415e81ab01e2014c24381bb001500a6003861d101e027c01481a5035a15fa04fc26f0ff20442014c1890c8e008430e880f0aae067c253830d013e098431d8507051202142668337045a00a204fc24d029a0892044c28d033e059c04d81210a2205fc1bb406b86c619f42fb832701be0a42028c08501de0b92003c0070ca500460d5819f034e03a426180ab098d001e0038011059a00dc1388367013e18ea008c007051e1d64060816d059a018400881ad036e041c1288133010601061ef82e48023062432384a700421d640b680c100a20c1c2ae828700c218ec020801100d6192c29584c1080a1c0c2b4850d0fba04fc3e4827680d703041c5842300d5004617f87e9030a1fd404480110b4501060cf805f07be010204fc19f03560a6c371406b864e0e2c2ad8135069211fc17280d905d5017e07481570241001e003865280b7069c0a680e880830ca41768041075d001e166865300b6060c00382711026137c268825504ba0ef412580a0800f016c0d281ad07720a34130800700d6027c0b2828f06aa19041a54007834a06b41dc8007099a029418283b1069602f402f406b80b60a3413081a5033e026c33980bd02e20d540b98139040e09f202dc00700d6028c365805a814f12a442140a384e21d841e880a70c7502763c4808480b7001c03582610146047404e80d9001602f40b8835502e604cc09c81090206016c09084d500de0784106417184c20a3c0b2c04305010476003855d033e0214266856b0762017c19580bd0695017e08e81730c82002c02f8138823b190408e40a3833e055c0e480e90242027400583df021202f4099813702e60824051406b833e06ac078824d0482055c266806b0016204c029406b835612140d0806b0a2d014e05e82250356055c0908241033e03c41ef8109026605940b8805300de06f40e9400783e6062406180ef034a06b400340a3851e09fa003c3b900620b94005810b0eb202f40514001800e000214dc61b00010a663d780008007000c14c429785c20002038c07100010a5616880008287050c000414d829a0002149c36900010a462ed8000824b049400041ad835a0002146c365000106a60d4800084eb11e4000426789ca0002131c2f90001094e27b8000839f073c000424d8ac60002121c565000108de001849484630fcc00041a5834a0002117c449000108ae22280008453218c000422787fa0002112c5490001039e07380008447157c0004211855200020d1c1a30001083e2dd8000840b20c400041f3905200020f3c8590001042e085800083cb125c0004089800602220ebc33f00010236046800083930c7c00041b985ae00020dac609000106ae25880008297052c00041a7879600020cfc44b0001067635f800083371bbc00041978f4600020cac003053506463e18000831712bc00041898dee00020c3c87b000105d6115800082df10cc000416789de00020acc6890001055e27c800082a71b34000414f905600020a4c54f000105160b78000825b1084000412389e20002090c1c9000104663328000821f223c00041018dda000207fc869000103e60f2800081ef217400040f18dea0002077c4b9000103b6276800081d311bc00040d988ca000206bc1ab0001033e1528000818710e400040af89e60002055c2a7000102962348000813f119c000409d8556000204dc46b000102462368000810b11c4000405988e60002022c44f000100f6226800080670a7c000403185420002016c4b5000100ae000844b08e2122c0e4401980020e2c12f80c102da059c07b84a50d66036c0de8704802f10541eb832907590056000844b08de0a9c111400388aa00060188649000200ac00b864f000600b425181950db6008432987750032192c193838b002a16bc28486bb06260ec440584db10da10a200cc0170a9600ac3278003032a128c018840502ae0bdc00c811904b214c429b86dd0b0e01ec13b4015802a193c0ca802b002e0c9c1c5855b031216bc0a986470762216c15887a7061a12f417582c908061024280828d019d00b6000802b002e193c00a802d0c76090412f80330d0a12340d782b101b2060c0d386af01760cac14487bf07421662019c02b002e152c01080150cf2000c01e864702ae00cc325403d84be0e5405580f90176069a019c0150a7a097c193855b008a03fc048885b01861b04191402d800600ac00b800f8eb2194a000c0310c92187404280030056005c32783830152000438b80ed00590006001802b0cf20e0c0ad80a901de03a432780310cfe00cc000800f07ce10fc22c40338056000c0ad8017070619fc1db830d0fba1774019840907621f9c42b857a801f00ac001815b070619fc33c80a901de03a42b3864f006200041f385b900b2062c0ce87a9013900060158017000619fc1db864f002a1334267877d0af616a42d085b30762) (ReplayFast.packedGroup 6 0x460068010807718dc31f4011802218ec13784e10dc60b7a008c1730c6e007c008863e803f00c41c88355024a0d3431383448023001c248854d00921574284883f0b06051c00884cd08210046146802d00b200c4324400d801a004400f87630ca5007e006865302da18dc008c65300221c4c0b680070922138400f802d04be013c30381c1045a1acc09d80b8803f138431f8031072a09bc2ce8570802305b43248031072a030413a822900c2108c195826700a1000e00384990005003600680710ca60ccc0344005800a053c176800505c600b4008806d00161acc02381d309d209a2008c2ed05c600b40228181049e18bc123804d09d209aa006c65300e2007c130800d0c6e00440b38042802300ec0218010803f0a34013802d003e150c3d880aa81731a84003407180e2192204fc7970a41009e146802d0186009a041c58104ad01c63298071013e1872038c6cb0c8200c405383f107be0b94038800b077202e429f8082817302ac1288546815700f417240a78696150419483b9048601c406182e4814b068c01881d70696035c1dc409585ca0f7c01d4003831e06340014093819e06b402c40918c261952008c20104f9001e0088089000d023605787fc810f087c04340898b36021e2bc81e7058d01fe07d80cc806b166c0e74007806a194c003806f85b61922035c2db00bf0d9c31f4035800e00d402f4055871a106406e805503bd017e008865302e618dc0464053859a194a024c61302f100d632482af0ca5007e0748091051213341ba83c10ed2174a008c01f000e0044019c5970c9204641df80238b2e079c1774011800e004432486530c760f0400683ff05b607fc05880230c39009e0198058804705b43004011800e007c00886490ca6008415780228023155c2898010804716fc14e820a803f01bc0468375003e133405780ed04c6008c07282e501020e740b680350c9601ac32384a7061a148c119863b04be009a01ac3750a9610142a9815d0f1600d4253830d0fba07ec10d813d02c100d618a82b70a0a17aa013c3e10ab6045c1968647040a129c186805301ae053c05c8048804701bc00f826301da02bc046861d05ca02c404083e105da1ec412486c304b2060c3b78175004e008c09b401f8a9601bc04683750126017c31d8087003e192c202878b0af60ec42958407084a08ea00fc3750952021c003819f0ab601fc323830d003e060c0b5816d0af60ec41f083f50f4e1cd417281530802102404c8089038e08cc0d781cb0a461484384803505e21f9a044c55b04ce0cbc06d8088803f0c342ad84a906ea067c04282891076007a044c20506c2025423f812f0406050a00fc5770af6001c0cf808506020bf41568343041e007c13c827b0112135202fc06f012602341ba85670c3a02c4043805f0c96220c367405f8c760dd4058872309520d3c02f8647061a122430a850706f61844145821b03aa08da049c08d000e067c0d581a7033a060c14480930af60ec417e82b502a6045c325409386ea1874058858a811b001c324408981ba03ca03fc11700bd01be003807f00de194a040c26d077d01be137806e80ff001c324807b83e2194a037c7990c9100ee176803a80d7067c0c5810480d30abc04f862080cb027c329405f8ab6067c0c582bb02fa065a024c095012604c4079807f00c9005643e862c800f001c00a85570057165c2c78579076a216a00cc597047d00562a5800700560ccc1b780190012005431d8049099a12a434785310a6e092c325802107d6071c0fd86c900f614340df4049800e0dbc00c81f30af60ec4323852b0c9500560038019002a0a4c11f82bd009203b42b980ff033e06ac07880050d86079408982648093067c0d580f1002a066c2bd809b07ba0d04005812100d209440f54019802a0e2c193812d003100ae003822b07de0f74131819f04861b2c1ac800a8033067c2ad8526802306f40a540078022001c0cf80150aae0e4c024861302ee0d6c2c881ef08360b9403783e306310046329802b000e155c2fd875b0356005412f8293033e05b400c827d057a064424081cd002100ae3298007005501261948381044604b4005402b8aae005401581770c261312015c02b04e20054060816d00c20124020c0ef0081012600a84b7008301042aa402b80be00540cf86cb005601ac15e824311262092015c0490aae00540cf86cb00d6090c01583b90306177c2a3406b899a030c077857107620f242aa402b8aae067c121802b0702002a02fc015072a062c0c48089034a06b4194800b017608a2024c557002a067c12f81ab01e20a34120805f03b207441948049037a06ec2a3806f0c72002c04a8093083e0542017c4890cbd005601780150b921874035833300b60024040808d0ee1020619980090aae0204046825d0c8e060c18684a700a5023605480fc8103067c0d580f10312068c0c183b904aa0924102405b8b2e073a00ac0150ca5014e0d5819f00b500be003836f000e00bc04080a50306014c046861c814b07cc07681b50062060c02982e503f20ccc004825c810318740178189000e029c029819f0c76191c186850704660a24040408d8c761f1432340818c560212017c00700a600bc046861d03060ccc323800901020972046c61d036a06ac199819f029e00240468013017900be30e800702ea06ac0cf8091099a))) (q (q (ReplayFast.packedGroup 6 0xc2cb80010046191c30e815b107a1772001c007000a000400180e5001e12ec00486530146005416e8012802b001c0b68001057e1b2c31b86490182018402080150c96038c14480a701360f7c05540158ab208441c5812d0ebe06da007c009001e0a0c00481c301ca194c009c007092209bc270876308c61fa43fc81fb0ada178437385310b62178c3078195033200e2007c00706fe153418684910ca609c41e484630fd21fe43a585d7085e14b40aa869f101a1f8a001c007000a00042fb800304c212ec004861d001e0194009400f8f96003a009c0030012001c18680010c760d1c283872b0512192c00385590922005426680c301de147400982e4802b01640218183102a09f2001c0150006019430e4015808a194a001c0030ca5004e20e85948007000c31b80130c92030c077809480271b2c120828d04260174319400f8c86203c30c400b82a60bf404d4005800e002c00283750922003c0098009000e154428481e3061a1f94290850b09c6134c11a87d70d3e1c9409f87dc8027039411583b10012001c1ba84910a120c343d38521085e102403c8013047205840c980668027001c10b82190a71003e0028001001e001c2a8850903c61244323830d0fca07dc29084e309a619a40fa80b6801f002c11583b1000a0dd400485dd0c3a056c023400b800a014c03d40098002191a002c649000e0024005800f000212ec00380010926004c01080048027098c11580b307ba216c01e81570462026c1ac8672801f1924003825f0aa200042848491002600543238021061a078c0074015800e000400a85988027001c131802901660904146820f01ee0834031868d01cd003e3f285210a16138c26982350e4a1a7c0aa87dc8017002400580070002191c30e85610e8e1f92005c0090c92001c000804b099a1f943234009801e002c0048653000e0004249816d0aba14243bc828f013e001c18683fb0c79002e004800b00021d6432f86290f96190a005c28f04c2014c30b8524801319240078009051e05b44034009801e0a3c0298653000e0a3412085510a12078c24880010bee070c2ae884d05fe1024292829d042a01f426684d1041a084c383872503ba04ac0948521014e01d414488530c8d000e14680ad053900060018001010e001c000800301d6153401a84910a1209b400480b50d7a095c3e9801a8013000c00486488007000c00080250066002c00980268017001c0138491001619241ba80058c76001c28480048017001c12f804f005a05b400086d90382091c11685090922147c266857b02de03140f683d50015009e00384910a9a039400081a9045619241d88375004e02d42eb873906720f6c0b1853308ed009e003850909220ec431d83130eda10bc21485210282114a012c003000200c41ca82750bce0094013805b005602641368159015e03b4172402b800200c41ca87fb0055009e0038001000600c41ca80250372153428481e3004e00fc3e9863a807f001c248803101320d3431d885b0362015c25f80a0804f09d4018800104c6051414a800b077202ec3df4025818221f41a640038002000c044400986de0002001c0010006008c004805b0027020432440098002000c2cb82268007004c00480030c3a1d943244013800e004c00480030a1210143bc861d004a19242488531007e071411e4013869e000a002c31304661482001c009000e14242a882c3093a124400180c9105e001432483c30e720ce42eb81630a66170431d4005893a187401680010026194413680d104c6048c1158027012615042a18299022a0e9c04b4003893a0014324861d00020b0c02380030c75011e058826304560ec41f083f5024e0cf40c1828901560212002c49d0c3a001c01f80010922142432480b1000a03fc1d8812703d21cca01fc02d0002048c115802707c202aa004c03f0012009600385090c7619f430e864b080a0c4c2c4842d0eda02fc0af8276801300040878291013221f4018833310b600f4076814902b20094004808f018d00fe000802d0666187401f8013001208ac059812307ba02aa01fc1a310fa1904052401b807e180a000c0010ca5003612b825d0a6214d40cc80ca8003006c026805100d20034000805f079e182a000c007008e05dc1cb800d005a097c0004069808e184c0bb8397001a0ecc2ac8437057202443bd4051801a0d9c034404d8036003402680508003013c1af800100fd014613981a900d5013613a8031008e0034139812504e202743b081ad07620ee4117401b803601bc0064049879e192200dc00700920b040238391021600c4006806d009a006c1d883e304e21c4c3ab88110132060c3d680508037011c3098391021600c4006822f0e86061c2a0832b018e006c01282d5010a0c5c2f2858e80db001c02482c1008e0034026806d076209c403887f70c3101c602383e30c260e440858031005a0b4c218859305ca130c080406d872200c411781870a820cac04c80c7004a02141388082809b011c006855d009a0ec41cd404d8aba0e44018822f030e150419580c7004a02141388694809300341488099074a043a023c653001a0d9c023800d00d201340068049008d01a600381b90c75013623a863e80930f2439481a8808f194c0068045901e187200fc2330c61004631b8648801b194c00680110e2605cc31b801f0c91) (ReplayFast.packedGroup 4 0x5cc0038001069e0db40e184990a9a0984323861d04fa0acc188866f045a005c33a878d0b4d002600380050aba000c3bc8401059a192c1b3817300120042002c003000a0034009863b000e097c248850902ee153400086530b36191c159840b0c9a173c281847d088e05ec14285cd045a0b3c2f0401380060034166817703fa18ea006c003001e00140038001069e0db42ae8779081a14242a684910996187432382b30cde0bcc23e80d3088e0874187827700e620ca002c003001a192c00282cd001f02243294005806a194c0078271000e1574284854d09961de41de87e902360012007c0350ca600dc0bb800103fa18fc00e824500aa1352006c64b000e1244284854d0006003c009826d04e6096c054800c802703ac029400f801e000c01a80130ca6157400a401986e20de4310401584e201242b74013801e000c01a8653000e000c00082bf04e2001c2ae8327070e142435b856f08020ec407a81db1112022c063400f800e000c01a850902e6003c321855d0d6e100401d800982e600041c3832706aa002414b8435048a0c6a007c035000209040048653048205cc00e864880130e1c1938355052e222426b80f908260b92002c147081d000e0038491000a0004001859700b60024323830d0c7608cc32c8522801300140018019000a)) (q (ReplayFast.packedGroup 3 0x1244006400f84be05dc30985b4801b05dc0b44001800600040074009810e194a000c0070002000c0028009057e003413885bf02361fa432482210c8e187400382710152192c12b87570a6e0352006c00500060b7c08f4009800e0afc1b68221003100160038003000a12640048509001a08cc0c681c70396148428f81b300ee133400882c50b9e193413b852d028e1de2008c00108f6197a004c00700120014001801f00170d9c0bb80370021002600380050932070c00180010012096c28484bb001a08cc28f84cd005e166c1b98575001602341ec80aa801b00d43294009800a0d9c00380050932002428481b10006) (ReplayFast.packedGroup 0 0x180050012000c0008005000e17ec003800b0c75001e007800704be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425571 : (runProg 6 (evenMask 217) (s2425571,get4 s2425571 0) p2425571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h27 h28 h32 h56 h58 h60 h64 h91 h93 h94 h95 h96 h122 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2425571 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1105,Z2382,Z3746⟩,⟨(R u71 Z362 71),(R u96 (R (R Z1655 u94 94) u95 95) 96),Z2641,(R u71 Z362 71)⟩,⟨(R (R Z625 u5 5) u29 29),(R u101 Z1938 101),Z2806,(R (R Z625 u5 5) u29 29)⟩,⟨Z859,Z2241,Z3226,Z859⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1149 7),Z2427,Z3951⟩,⟨(R u26 Z446 26),Z1752,(R u60 Z2661 60),(R u26 Z446 26)⟩,⟨Z680,(R u57 Z2074 57),(R (R (R u56 Z2884 56) u64 64) u184 184),Z680⟩,⟨Z891,(R Z2299 u173 173),Z3318,Z891⟩⟩,⟨⟨Z179,(R u96 Z1219 96),(R u57 Z2493 57),Z3993⟩,⟨Z479,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u37 Z2712 37),Z479⟩,⟨(R u7 Z714 7),Z2154,(R u121 Z2942 121),(R u7 Z714 7)⟩,⟨(R (R Z969 u67 67) u91 91),Z2341,Z3390,(R (R Z969 u67 67) u91 91)⟩⟩,⟨⟨Z293,(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R Z2567 u58 58) u178 178),Z4113⟩,⟨(R (R Z544 u67 67) u91 91),(R u101 Z1892 101),(R u56 Z2768 56),(R (R Z544 u67 67) u91 91)⟩,⟨(R Z779 u32 32),Z2222,(R u57 Z3111 57),(R Z779 u32 32)⟩,⟨Z1053,Z2365,Z3633,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1118,Z2392,Z3773⟩,⟨(R u1 Z396 1),Z1712,Z2645,(R u1 Z396 1)⟩,⟨Z632,(R u56 Z2023 56),(R u56 Z2811 56),Z632⟩,⟨(R u26 Z869 26),Z2251,(R (R Z3235 u64 64) u191 191),(R u26 Z869 26)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1174 71),(R (R Z2456 u64 64) u176 176),Z3958⟩,⟨(R u26 Z452 26),Z1757,(R u60 (R u56 Z2665 56) 60),(R u26 Z452 26)⟩,⟨Z689,(R u121 Z2096 121),(R u57 Z2921 57),Z689⟩,⟨Z903,(R u101 Z2313 101),Z3324,Z903⟩⟩,⟨⟨Z184,Z1235,(R Z2511 u33 33),(R (R Z4041 u27 27) u91 91)⟩,⟨(R Z489 u90 90),(R Z1839 u164 164),(R u101 Z2742 101),(R Z489 u90 90)⟩,⟨(R u71 Z736 71),(R Z2167 u122 122),Z2999,(R u71 Z736 71)⟩,⟨(R (R Z995 u28 28) u148 148),Z2345,Z3469,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2586,Z4142⟩,⟨(R (R Z569 u28 28) u140 140),(R u37 Z1907 37),Z2773,(R (R Z569 u28 28) u140 140)⟩,⟨(R u96 Z794 96),Z2228,Z3178,(R u96 Z794 96)⟩,⟨(R u93 Z1060 93),Z2369,Z3644,(R u93 Z1060 93)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1127 u94 94),(R Z2406 u39 39),Z3854⟩,⟨(R u65 Z424 65),Z1728,(R u60 (R u56 Z2652 56) 60),(R u65 Z424 65)⟩,⟨(R u93 Z644 93),(R u56 Z2030 56),Z2843,(R u93 Z644 93)⟩,⟨Z877,Z2260,(R (R Z3260 u95 95) u125 125),Z877⟩⟩,⟨⟨Z158,(R u56 Z1189 56),Z2463,Z3972⟩,⟨(R u26 Z456 26),Z1765,Z2677,(R u26 Z456 26)⟩,⟨Z700,(R u121 Z2109 121),(R u57 Z2925 57),Z700⟩,⟨Z921,Z2329,Z3352,Z921⟩⟩,⟨⟨(R Z188 u67 67),(R u121 (R u93 Z1280 93) 121),(R u121 Z2525 121),(R (R Z4045 u27 27) u91 91)⟩,⟨Z493,Z1852,(R u56 Z2755 56),Z493⟩,⟨(R Z754 u95 95),(R Z2191 u171 171),(R u57 Z3010 57),(R Z754 u95 95)⟩,⟨Z1018,Z2349,Z3505,Z1018⟩⟩,⟨⟨(R u7 Z335 7),(R u26 Z1519 26),(R Z2592 u122 122),Z4153⟩,⟨Z573,(R u37 Z1911 37),Z2788,Z573⟩,⟨(R u96 Z798 96),(R u60 Z2233 60),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u96 Z798 96)⟩,⟨Z1076,Z2373,Z3663,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1137 7),Z2415,Z3940⟩,⟨Z440,(R Z1735 u33 33),(R u60 Z2656 60),Z440⟩,⟨Z664,Z2052,(R u56 Z2862 56),Z664⟩,⟨(R u26 Z881 26),(R Z2274 u124 124),(R u96 Z3300 96),(R u26 Z881 26)⟩⟩,⟨⟨(R Z162 u3 3),(R Z1203 u32 32),Z2486,Z3978⟩,⟨Z467,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z2695 u120 120) u124 124),Z467⟩,⟨(R Z704 u94 94),(R (R Z2140 u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z704 u94 94)⟩,⟨Z944,Z2335,Z3382,Z944⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R Z2562 u58 58) u178 178),Z4106⟩,⟨Z520,Z1869,(R u56 Z2764 56),Z520⟩,⟨Z769,Z2218,(R u121 Z3037 121),Z769⟩,⟨Z1022,Z2358,Z3604,Z1022⟩⟩,⟨⟨(R u7 Z342 7),(R u96 Z1650 96),(R Z2615 u179 179),(R u7 Z342 7)⟩,⟨Z596,(R u101 Z1933 101),Z2799,Z596⟩,⟨(R u96 Z804 96),(R u60 Z2237 60),(R (R (R Z3207 u94 94) u122 122) u125 125),(R u96 Z804 96)⟩,⟨Z1094,Z2377,Z3670,Z1094⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1108,Z2385,Z3752⟩,⟨(R u71 Z367 71),(R u96 (R (R Z1656 u94 94) u95 95) 96),Z2642,(R u71 Z367 71)⟩,⟨Z626,(R u101 Z1939 101),(R u56 Z2807 56),Z626⟩,⟨Z864,(R u60 Z2242 60),(R (R Z3232 u64 64) u191 191),Z864⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1161 71),(R Z2432 u103 103),Z3952⟩,⟨Z447,Z1753,(R u60 Z2662 60),Z447⟩,⟨Z682,(R u57 Z2076 57),(R (R (R u56 Z2885 56) u64 64) u184 184),Z682⟩,⟨Z894,(R u101 Z2304 101),Z3319,Z894⟩⟩,⟨⟨Z181,Z1220,(R u57 Z2497 57),Z3997⟩,⟨Z481,Z1818,(R u101 Z2729 101),Z481⟩,⟨(R u7 Z722 7),Z2161,(R u121 Z2943 121),(R u7 Z722 7)⟩,⟨Z970,Z2342,Z3424,Z970⟩⟩,⟨⟨(R Z295 u69 69),(R u93 Z1490 93),Z2573,Z4133⟩,⟨(R (R Z545 u67 67) u91 91),(R u101 Z1901 101),(R u56 Z2769 56),(R (R Z545 u67 67) u91 91)⟩,⟨(R Z782 u32 32),Z2223,(R u57 Z3116 57),(R Z782 u32 32)⟩,⟨(R u93 Z1054 93),Z2366,Z3635,(R u93 Z1054 93)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1123 u94 94),Z2394,Z3810⟩,⟨(R u65 Z415 65),Z1723,Z2646,(R u65 Z415 65)⟩,⟨(R u93 Z635 93),(R u56 Z2025 56),(R u56 Z2813 56),(R u93 Z635 93)⟩,⟨(R u26 Z873 26),Z2253,(R (R Z3236 u64 64) u191 191),(R u26 Z873 26)⟩⟩,⟨⟨Z153,(R Z1177 u95 95),(R (R Z2458 u64 64) u176 176),Z3960⟩,⟨Z453,Z1758,(R u56 Z2666 56),Z453⟩,⟨Z693,(R u121 Z2100 121),(R u57 Z2922 57),Z693⟩,⟨Z906,(R u101 Z2317 101),Z3325,Z906⟩⟩,⟨⟨Z185,(R u57 (R u26 Z1244 26) 57),(R u121 Z2516 121),(R (R Z4042 u27 27) u91 91)⟩,⟨(R Z490 u90 90),(R Z1842 u164 164),(R Z2748 u125 125),(R Z490 u90 90)⟩,⟨(R u71 Z742 71),(R Z2168 u122 122),(R u60 (R u57 Z3000 57) 60),(R u71 Z742 71)⟩,⟨(R (R Z996 u28 28) u148 148),Z2346,Z3488,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z2588 u122 122),Z4147⟩,⟨(R (R Z570 u28 28) u140 140),(R u37 Z1908 37),Z2778,(R (R Z570 u28 28) u140 140)⟩,⟨Z795,(R u60 Z2229 60),(R (R (R Z3179 u58 58) u64 64) u190 190),Z795⟩,⟨(R u93 Z1064 93),Z2370,Z3645,(R u93 Z1064 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1128 u94 94),Z2409,Z3866⟩,⟨(R u65 Z427 65),Z1729,(R u56 Z2653 56),(R u65 Z427 65)⟩,⟨(R Z647 u69 69),(R u56 Z2031 56),Z2850,(R Z647 u69 69)⟩,⟨(R u26 Z878 26),Z2262,(R (R Z3261 u95 95) u125 125),(R u26 Z878 26)⟩⟩,⟨⟨Z159,(R u56 Z1195 56),Z2475,Z3973⟩,⟨(R u26 Z457 26),Z1773,Z2683,(R u26 Z457 26)⟩,⟨(R Z701 u94 94),Z2117,(R u57 Z2926 57),(R Z701 u94 94)⟩,⟨Z924,Z2330,Z3353,Z924⟩⟩,⟨⟨(R Z189 u67 67),(R u26 Z1305 26),(R u121 Z2529 121),(R (R Z4048 u27 27) u91 91)⟩,⟨Z497,Z1865,(R u56 Z2757 56),Z497⟩,⟨Z758,(R Z2193 u171 171),(R u57 Z3011 57),Z758⟩,⟨Z1019,Z2351,Z3545,Z1019⟩⟩,⟨⟨(R u7 Z339 7),Z1520,(R Z2593 u122 122),Z4156⟩,⟨Z593,(R u37 Z1913 37),Z2796,Z593⟩,⟨(R u96 Z800 96),Z2234,Z3198,(R u96 Z800 96)⟩,⟨Z1087,Z2374,Z3665,Z1087⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1139 7),Z2418,Z3941⟩,⟨Z441,(R Z1737 u33 33),(R u60 (R u56 Z2658 56) 60),Z441⟩,⟨Z671,(R (R Z2060 u103 103) u120 120),(R u56 Z2863 56),Z671⟩,⟨(R u26 Z882 26),(R Z2275 u124 124),(R u96 Z3306 96),(R u26 Z882 26)⟩⟩,⟨⟨(R Z163 u3 3),Z1209,Z2487,(R (R Z3982 u27 27) u91 91)⟩,⟨Z470,Z1799,(R (R Z2698 u120 120) u124 124),Z470⟩,⟨Z705,(R (R Z2141 u58 58) u170 170),(R u121 Z2936 121),Z705⟩,⟨Z947,Z2336,Z3384,Z947⟩⟩,⟨⟨Z287,(R (R (R u26 Z1313 26) u58 58) u154 154),(R (R Z2563 u58 58) u178 178),Z4107⟩,⟨Z523,Z1870,(R u56 Z2765 56),Z523⟩,⟨Z771,Z2219,(R u121 Z3039 121),Z771⟩,⟨Z1024,Z2359,Z3610,Z1024⟩⟩,⟨⟨(R u7 Z343 7),(R u96 Z1652 96),(R Z2616 u179 179),(R u7 Z343 7)⟩,⟨Z597,(R u101 Z1934 101),(R Z2800 u120 120),Z597⟩,⟨(R u1 Z814 1),Z2238,(R (R (R Z3209 u94 94) u122 122) u125 125),(R u1 Z814 1)⟩,⟨(R Z1099 u150 150),Z2378,Z3691,(R Z1099 u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1112,Z2388,Z3754⟩,⟨Z386,(R u96 (R Z1657 u95 95) 96),Z2643,Z386⟩,⟨(R u93 Z628 93),(R u101 Z1940 101),(R u56 Z2808 56),(R u93 Z628 93)⟩,⟨(R u26 Z866 26),(R u60 Z2243 60),(R (R Z3233 u64 64) u191 191),(R u26 Z866 26)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1167 71),Z2435,Z3953⟩,⟨(R u26 Z450 26),Z1754,Z2663,(R u26 Z450 26)⟩,⟨Z685,(R u57 Z2080 57),(R u57 Z2919 57),Z685⟩,⟨Z897,(R u101 Z2307 101),Z3321,Z897⟩⟩,⟨⟨Z182,(R u96 Z1222 96),(R u57 Z2499 57),(R (R Z4000 u27 27) u91 91)⟩,⟨Z484,Z1825,(R u101 Z2732 101),Z484⟩,⟨(R u7 Z723 7),(R Z2164 u122 122),(R u121 Z2944 121),(R u7 Z723 7)⟩,⟨Z976,Z2343,Z3443,Z976⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2579,Z4140⟩,⟨Z546,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2770,Z546⟩,⟨(R u96 Z787 96),Z2224,(R u57 Z3117 57),(R u96 Z787 96)⟩,⟨Z1056,Z2367,Z3639,Z1056⟩⟩⟩,⟨⟨⟨Z35,(R Z1124 u94 94),Z2401,Z3820⟩,⟨(R u65 Z418 65),Z1724,(R u56 Z2648 56),(R u65 Z418 65)⟩,⟨(R u93 Z637 93),(R u56 Z2028 56),(R u56 Z2815 56),(R u93 Z637 93)⟩,⟨(R u26 Z875 26),Z2256,(R Z3258 u125 125),(R u26 Z875 26)⟩⟩,⟨⟨Z155,Z1182,(R (R Z2460 u64 64) u176 176),(R (R Z3963 u27 27) u91 91)⟩,⟨(R u26 Z454 26),(R Z1760 u97 97),(R u60 Z2667 60),(R u26 Z454 26)⟩,⟨Z696,(R u121 Z2102 121),(R u57 Z2923 57),Z696⟩,⟨Z909,(R u101 Z2320 101),Z3327,Z909⟩⟩,⟨⟨Z186,(R u57 (R u26 Z1245 26) 57),(R u121 Z2519 121),(R (R Z4043 u27 27) u91 91)⟩,⟨(R Z491 u90 90),(R Z1843 u164 164),Z2753,(R Z491 u90 90)⟩,⟨(R u71 Z746 71),(R Z2169 u122 122),(R u60 (R u57 Z3001 57) 60),(R u71 Z746 71)⟩,⟨Z997,Z2347,Z3500,Z997⟩⟩,⟨⟨(R u71 Z330 71),(R u26 Z1517 26),(R Z2589 u122 122),Z4148⟩,⟨(R (R Z571 u28 28) u140 140),(R u37 Z1909 37),Z2784,(R (R Z571 u28 28) u140 140)⟩,⟨(R u96 Z796 96),(R u60 Z2231 60),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u96 Z796 96)⟩,⟨(R u93 Z1067 93),Z2371,Z3651,(R u93 Z1067 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1129,Z2411,Z3868⟩,⟨(R u65 Z430 65),Z1732,(R u56 Z2654 56),(R u65 Z430 65)⟩,⟨Z652,(R Z2033 u39 39),(R (R Z2855 u103 103) u120 120),Z652⟩,⟨(R u26 Z879 26),Z2264,(R (R Z3263 u95 95) u125 125),(R u26 Z879 26)⟩⟩,⟨⟨Z160,(R u56 Z1198 56),Z2483,Z3974⟩,⟨(R u26 Z459 26),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2689,(R u26 Z459 26)⟩,⟨(R Z702 u94 94),Z2135,(R u57 Z2927 57),(R Z702 u94 94)⟩,⟨(R (R Z938 u3 3) u27 27),Z2332,Z3359,(R (R Z938 u3 3) u27 27)⟩⟩,⟨⟨(R Z190 u67 67),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2541,(R (R Z4049 u27 27) u91 91)⟩,⟨Z500,Z1866,Z2758,Z500⟩,⟨Z762,(R Z2194 u171 171),(R u57 Z3013 57),Z762⟩,⟨Z1020,Z2354,Z3601,Z1020⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1524 u29 29) u32 32),Z2594,Z4157⟩,⟨Z594,(R u37 Z1914 37),Z2797,Z594⟩,⟨(R u96 Z801 96),(R u60 Z2235 60),(R (R Z3205 u122 122) u125 125),(R u96 Z801 96)⟩,⟨Z1089,Z2375,Z3666,Z1089⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1146 7),Z2420,(R (R Z3943 u27 27) u91 91)⟩,⟨(R u26 Z443 26),Z1749,(R u56 Z2659 56),(R u26 Z443 26)⟩,⟨(R Z674 u142 142),(R u57 Z2067 57),(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z674 u142 142)⟩,⟨(R u26 Z884 26),Z2276,(R (R Z3311 u120 120) u124 124),(R u26 Z884 26)⟩⟩,⟨⟨(R Z164 u3 3),(R u96 Z1210 96),Z2488,Z3987⟩,⟨Z473,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2699 u120 120) u124 124),Z473⟩,⟨(R u7 Z710 7),(R (R Z2143 u58 58) u170 170),(R u121 Z2937 121),(R u7 Z710 7)⟩,⟨Z950,Z2339,Z3385,Z950⟩⟩,⟨⟨Z289,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),Z4108⟩,⟨Z526,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u56 Z2766 56),Z526⟩,⟨Z773,Z2220,(R u57 Z3106 57),Z773⟩,⟨Z1050,Z2361,Z3613,Z1050⟩⟩,⟨⟨(R u7 Z344 7),(R u96 (R (R Z1653 u94 94) u95 95) 96),(R Z2619 u179 179),(R u7 Z344 7)⟩,⟨Z598,(R u101 Z1936 101),(R Z2802 u120 120),Z598⟩,⟨(R u65 Z840 65),(R u60 Z2239 60),(R (R Z3210 u94 94) u122 122),(R u65 Z840 65)⟩,⟨(R Z1102 u150 150),Z2380,Z3696,(R Z1102 u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1114,Z2389,Z3756⟩,⟨(R u1 Z392 1),(R u96 (R Z1658 u94 94) 96),Z2644,(R u1 Z392 1)⟩,⟨(R u93 Z631 93),(R u101 Z1941 101),(R u56 Z2810 56),(R u93 Z631 93)⟩,⟨Z868,Z2250,(R (R Z3234 u64 64) u191 191),Z868⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1171 71),Z2437,Z3954⟩,⟨Z451,Z1755,(R u60 (R u56 Z2664 56) 60),Z451⟩,⟨Z687,(R u121 Z2093 121),(R u57 Z2920 57),Z687⟩,⟨Z902,(R u101 Z2311 101),Z3322,Z902⟩⟩,⟨⟨Z183,(R u96 Z1225 96),(R u57 Z2503 57),(R (R Z4038 u27 27) u91 91)⟩,⟨(R Z487 u90 90),Z1831,(R u101 Z2736 101),(R Z487 u90 90)⟩,⟨(R u7 Z725 7),(R Z2166 u122 122),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 Z725 7)⟩,⟨(R (R Z992 u28 28) u148 148),Z2344,Z3446,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2583,Z4141⟩,⟨Z557,(R u37 Z1906 37),Z2771,Z557⟩,⟨(R u96 Z790 96),(R u60 Z2226 60),Z3158,(R u96 Z790 96)⟩,⟨(R u93 Z1058 93),Z2368,Z3641,(R u93 Z1058 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1126 u94 94),(R Z2404 u39 39),Z3823⟩,⟨(R u65 Z421 65),Z1726,(R u60 Z2649 60),(R u65 Z421 65)⟩,⟨(R u93 Z641 93),Z2029,(R Z2832 u39 39),(R u93 Z641 93)⟩,⟨Z876,Z2258,(R (R Z3259 u95 95) u125 125),Z876⟩⟩,⟨⟨Z156,(R u56 Z1186 56),(R (R Z2461 u64 64) u176 176),Z3971⟩,⟨Z455,(R Z1761 u97 97),Z2676,Z455⟩,⟨(R Z699 u94 94),(R u121 Z2106 121),(R u57 Z2924 57),(R Z699 u94 94)⟩,⟨Z917,(R Z2325 u125 125),Z3328,Z917⟩⟩,⟨⟨Z187,(R u121 (R u93 Z1279 93) 121),(R u121 Z2523 121),(R (R Z4044 u27 27) u91 91)⟩,⟨(R Z492 u90 90),(R Z1844 u164 164),(R u56 Z2754 56),(R Z492 u90 90)⟩,⟨(R u71 Z749 71),Z2170,(R u60 (R u57 Z3002 57) 60),(R u71 Z749 71)⟩,⟨Z1017,Z2348,Z3501,Z1017⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u26 Z1518 26),(R Z2591 u122 122),Z4152⟩,⟨(R (R Z572 u28 28) u140 140),(R u37 Z1910 37),Z2786,(R (R Z572 u28 28) u140 140)⟩,⟨Z797,Z2232,(R (R (R Z3181 u58 58) u64 64) u190 190),Z797⟩,⟨(R Z1072 u69 69),Z2372,Z3661,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1135 7),Z2414,Z3939⟩,⟨Z436,(R Z1734 u33 33),(R u60 Z2655 60),Z436⟩,⟨Z653,Z2048,(R (R Z2856 u103 103) u120 120),Z653⟩,⟨Z880,Z2267,(R u96 Z3294 96),Z880⟩⟩,⟨⟨Z161,(R u56 Z1201 56),Z2484,Z3975⟩,⟨(R u26 Z460 26),(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2694 u120 120) u124 124),(R u26 Z460 26)⟩,⟨(R Z703 u94 94),(R (R Z2138 u58 58) u170 170),(R u57 Z2928 57),(R Z703 u94 94)⟩,⟨(R (R Z943 u3 3) u27 27),Z2333,Z3372,(R (R Z943 u3 3) u27 27)⟩⟩,⟨⟨Z267,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z2560,Z4105⟩,⟨(R (R Z519 u3 3) u27 27),Z1868,Z2762,(R (R Z519 u3 3) u27 27)⟩,⟨Z765,Z2217,(R u121 Z3036 121),Z765⟩,⟨Z1021,Z2356,Z3603,Z1021⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1574 u27 27) u29 29) u32 32),Z2606,Z4161⟩,⟨Z595,(R u101 Z1932 101),Z2798,Z595⟩,⟨(R u96 Z803 96),Z2236,(R (R (R Z3206 u94 94) u122 122) u125 125),(R u96 Z803 96)⟩,⟨Z1091,Z2376,Z3668,Z1091⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1148 7),Z2424,Z3948⟩,⟨Z444,Z1750,(R u56 Z2660 56),Z444⟩,⟨Z679,(R u57 Z2070 57),(R (R (R u56 Z2881 56) u64 64) u184 184),Z679⟩,⟨Z887,(R u37 Z2278 37),Z3317,Z887⟩⟩,⟨⟨Z178,(R u96 Z1213 96),(R u57 Z2490 57),Z3990⟩,⟨Z477,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2700,Z477⟩,⟨(R u7 Z713 7),Z2145,(R u121 Z2938 121),(R u7 Z713 7)⟩,⟨(R (R Z964 u67 67) u91 91),Z2340,Z3386,(R (R Z964 u67 67) u91 91)⟩⟩,⟨⟨Z290,(R u96 Z1437 96),(R (R Z2566 u58 58) u178 178),Z4112⟩,⟨(R (R Z540 u67 67) u91 91),(R u101 Z1891 101),(R u56 Z2767 56),(R (R Z540 u67 67) u91 91)⟩,⟨Z776,Z2221,(R u57 Z3110 57),Z776⟩,⟨(R u93 Z1051 93),Z2362,Z3632,(R u93 Z1051 93)⟩⟩,⟨⟨(R u71 Z361 71),(R u96 (R (R Z1654 u94 94) u95 95) 96),Z2626,(R u71 Z361 71)⟩,⟨(R (R Z620 u5 5) u29 29),(R u101 Z1937 101),(R Z2803 u120 120),(R (R Z620 u5 5) u29 29)⟩,⟨(R u65 Z849 65),(R u60 Z2240 60),Z3211,(R u65 Z849 65)⟩,⟨Z1103,Z2381,Z3743,Z1103⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425571 ok2425571)
