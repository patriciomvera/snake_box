import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920724719606218145828) (lf 7986536471) (lf 1711436586065690716)) (node (node (lf 1695903) (lf 2031811) (lf 1695903) (lf 1695903)) (lf 106114751766673) (lf 8523603999) (lf 3522845)) (node (lf 3825475607) (lf 69823216705591) (lf 1071984270166769830) (lf 3490133)) (node (lf 2617548835) (lf 6241787981) (lf 7449976913) (lf 3383707))) (node (node (node (lf 2483200005) (lf 16644407340) (lf 2483200005) (lf 2483200005)) (lf 32438613270563) (lf 16846135515) (lf 140204511707326)) (node (node (lf 14026940553) (lf 16913129596) (lf 14026940553) (lf 14026940553)) (lf 837769598262853778) (lf 1013431976714764496) (lf 3309867)) (node (lf 120409073868947) (lf 140200551833775) (lf 15906726115) (lf 3473761)) (node (lf 6778298403) (lf 909391) (lf 1007715) (lf 1572871))) (node (node (node (lf 581639) (lf 13087752250) (lf 581639) (lf 581639)) (lf 11611185293) (lf 68725987057741) (lf 3350935)) (node (node (lf 1220629) (lf 139653278580836) (lf 1220629) (lf 1220629)) (lf 104465887019158) (lf 15504007331) (lf 3424567)) (node (lf 6375612447) (lf 6778691653) (lf 8389500973) (lf 3506535)) (node (lf 125905692598437) (lf 1728595) (lf 8523800631) (lf 2031623))) (node (node (node (lf 24740957921293) (lf 15302393956) (lf 24740957921293) (lf 24740957921293)) (lf 16040452267) (lf 139103322218701) (lf 3293455)) (node (lf 117108525670533) (lf 9224227823600260169882) (lf 128108474179749) (lf 3375433)) (node (lf 2214846493) (lf 1477224662940811272) (lf 1135037413930401964) (lf 3391859)) (node (lf 56628540203047) (lf 1531270608053633044) (lf 8523833403) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 139649252048936) (lf 1597573) (lf 1597573)) (lf 10920724719606218129416) (lf 1540295950055555094) (lf 139105000063196)) (node (node (lf 1140957193) (lf 17047249022) (lf 1140957193) (lf 1140957193)) (lf 450611) (lf 1008928926708908190) (lf 3457315)) (node (lf 3825377289) (lf 69823216672799) (lf 136904835915945) (lf 3424599)) (node (lf 12013838499) (lf 7315628109) (lf 8657936433) (lf 3506559))) (node (node (node (lf 9463472261) (lf 12886392886) (lf 9463472261) (lf 9463472261)) (lf 129204227498147) (lf 16846119067) (lf 8658083965)) (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (lf 169328549183508) (lf 1013430876934635680) (lf 3457325)) (node (lf 18143888236565) (lf 1597507) (lf 9224444023324234498218) (lf 3228003)) (node (lf 2751766533) (lf 1958095) (lf 811059) (lf 1597575))) (node (node (node (lf 1630343) (lf 123157785346106) (lf 1630343) (lf 1630343)) (lf 3288719403) (lf 51132995575837) (lf 3482023)) (node (node (lf 1946329107) (lf 16913465468) (lf 1946329107) (lf 1946329107)) (lf 3825655849) (lf 59930162520101) (lf 3359035)) (node (lf 6375596055) (lf 125908377247941) (lf 59930162339885) (lf 3457387)) (node (lf 1026915284316102818) (lf 745555) (lf 16712007896) (lf 17046683655))) (node (node (node (lf 9887797121270329483268) (lf 17047224446) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450033) (lf 121510330736797) (lf 3522835)) (node (lf 3691175955) (lf 12550774941) (lf 1044961022799544484) (lf 3490121)) (node (lf 6509830173) (lf 12175328519692063703106) (lf 8523735147) (lf 3252619)) (node (lf 100616656707747) (lf 119311307530437) (lf 16980599019) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 11543273516) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 16644833497) (lf 115457138711704186634747998)) (node (node (lf 3288473609) (lf 15034081376) (lf 3288473609) (lf 3288473609)) (lf 3959873587) (lf 12986944728738600452128) (lf 3309863)) (node (lf 1261038683465875464) (lf 106115691405495) (lf 136355080093864) (lf 3359067)) (node (lf 15235080355) (lf 14832738501) (lf 1657395038999380016) (lf 11274616839))) (node (node (node (lf 10000375941) (lf 123157516910646) (lf 10000375941) (lf 10000375941)) (lf 1053944579064422562) (lf 68725987057755) (lf 3162371)) (node (node (lf 5570224147) (lf 125359358771296) (lf 5570224147) (lf 5570224147)) (lf 1499191) (lf 6778806307) (lf 3375413)) (node (lf 51129505521677) (lf 811075) (lf 7315742765) (lf 3424613)) (node (lf 6778363941) (lf 6510223437) (lf 2056403) (lf 14227767303))) (node (node (node (lf 73733) (lf 138550948364346) (lf 73733) (lf 73733)) (lf 4228243499) (lf 123709890978005) (lf 3547567)) (node (lf 237589) (lf 1531963) (lf 1603336999258325028) (lf 3277119)) (node (lf 14966595743) (lf 1630279) (lf 139104127639725) (lf 3375473)) (node (lf 1368103) (lf 14295916691) (lf 16712007896) (lf 100066027552796))) (node (node (node (lf 9961593105864873607174) (lf 14228676692) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703017) (lf 1826911) (lf 3473689)) (node (lf 450583) (lf 16980123821) (lf 13208400242012121219142) (lf 3260747)) (node (lf 106113677910173) (lf 1925325) (lf 8523735087) (lf 3375485)) (node (lf 127005875298467) (lf 119311307415701) (lf 17114816731) (lf 102265856147496)))) (node (node (node (node (lf 872488965) (lf 116559775957036) (lf 872488965) (lf 872488965)) (lf 1044931881915957384) (lf 8255168603) (lf 115457138711701987074490430)) (node (node (lf 5436219409) (lf 15436734566) (lf 5436219409) (lf 5436219409)) (lf 12282388643) (lf 123710025212121) (lf 3424553)) (node (lf 32437673631771) (lf 140200686117047) (lf 7315742763) (lf 3342687)) (node (lf 2751766563) (lf 1695823) (lf 1007735) (lf 12214255623))) (node (node (node (lf 1105927) (lf 138550679928886) (lf 1105927) (lf 1105927)) (lf 11068262641749675245580) (lf 68725718605853) (lf 3252619)) (node (node (lf 10403111059) (lf 139653010145376) (lf 10403111059) (lf 10403111059)) (lf 93696104730989123407855638) (lf 15504023779) (lf 3506485)) (node (lf 14832378013) (lf 1859779) (lf 8389501029) (lf 3359079)) (node (lf 95119098552483) (lf 6510223377) (lf 1728691) (lf 15301640199))) (node (node (node (lf 2751602697) (lf 1572943) (lf 2751602697) (lf 2751602697)) (lf 7449600047) (lf 139103053766813) (lf 3162383)) (node (lf 1946329093) (lf 11585104751532957909018) (lf 128108474425541) (lf 3547567)) (node (lf 12819095703) (lf 4765294601) (lf 139104127393965) (lf 3482023)) (node (lf 30239724216359) (lf 51132995625029) (lf 8389615707) (lf 13087506460))) (node (node (node (lf 1695889) (lf 15302418532) (lf 1695889) (lf 1695889)) (lf 106114751783085) (lf 6510338079) (lf 3326235)) (node (lf 2214780949) (lf 138550948757660) (lf 131407277777063) (lf 3375445)) (node (lf 123708011454609) (lf 1925315) (lf 140203773452463) (lf 3473789)) (node (lf 1384489) (lf 990909030104334484) (lf 2072701) (lf 11274936360))))) (node (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 10920688686960707141640) (lf 1540295950055653446) (lf 1711438235534458972)) (node (node (lf 1695919) (lf 16912449603) (lf 1695919) (lf 1695919)) (lf 106114751733905) (lf 105785658228184424664121374) (lf 3440927)) (node (lf 3825393673) (lf 69823216705583) (lf 1071983720075411622) (lf 3539285)) (node (lf 2885984291) (lf 6241755205) (lf 7449976881) (lf 3408255))) (node (node (node (lf 4630683653) (lf 138550008840236) (lf 4630683653) (lf 4630683653)) (lf 58827831877675) (lf 14967070931) (lf 140204511576254)) (node (node (lf 14027202705) (lf 17046683727) (lf 14027202705) (lf 14027202705)) (lf 3825508373) (lf 1013431976714764448) (lf 3326251)) (node (lf 837756402579759250) (lf 140200551833759) (lf 16040943843) (lf 3490145)) (node (lf 3020234789) (lf 1712335) (lf 1007699) (lf 1572999))) (node (node (node (lf 1122439) (lf 12482895930) (lf 1122439) (lf 1122439)) (lf 15906218149) (lf 53332555702301) (lf 3416479)) (node (node (lf 1946329107) (lf 16644882534) (lf 1946329107) (lf 1946329107)) (lf 100617260679318) (lf 15772442787) (lf 3473719)) (node (lf 2080595991) (lf 5704818693) (lf 7315497005) (lf 3539303)) (node (lf 125905424130181) (lf 696403) (lf 974951) (lf 2031751))) (node (node (node (lf 24740957888517) (lf 15436611686) (lf 24740957888517) (lf 24740957888517)) (lf 12819226791) (lf 123709890863261) (lf 3326223)) (node (lf 85771907383428) (lf 12953542829) (lf 1062977070778040516) (lf 3408201)) (node (lf 53328528793629) (lf 180324605132808) (lf 1135037413527748780) (lf 3424627)) (node (lf 88858040197222780681601030) (lf 12544200348022960848916) (lf 8255266875) (lf 125354795368476)))) (node (node (node (node (lf 1204359) (lf 100067101294636) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 136904298930389) (lf 2089087)) (node (node (lf 2214731789) (lf 14227767375) (lf 2214731789) (lf 2214731789)) (lf 483379) (lf 1843297) (lf 3195173)) (node (lf 3825475593) (lf 11732412989545260630046) (lf 136904835899561) (lf 3473751)) (node (lf 15235063971) (lf 6241755149) (lf 7315529777) (lf 3539327))) (node (node (node (lf 10000343173) (lf 12214362166) (lf 10000343173) (lf 10000343173)) (lf 129205167038635) (lf 9224371956933029675162) (lf 70927023841377)) (node (node (lf 1812111379) (lf 16644735060) (lf 1812111379) (lf 1812111379)) (lf 1387139474911428628) (lf 1859683) (lf 3522861)) (node (lf 51129505521691) (lf 565315) (lf 1941613) (lf 3309923)) (node (lf 6778331173) (lf 1712209) (lf 679987) (lf 1695751))) (node (node (node (lf 1122313) (lf 125356808634426) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 68725718556701) (lf 3490053)) (node (node (lf 46731190509587) (lf 17047683198) (lf 46731190509587) (lf 46731190509587)) (lf 466999) (lf 59930162274341) (lf 3391803)) (node (lf 6375858207) (lf 125908377182341) (lf 68726792233005) (lf 3211631)) (node (lf 1026913085091496068) (lf 679955) (lf 2040040) (lf 17046757502))) (node (node (node (lf 95117487743109) (lf 1695811) (lf 95117487743109) (lf 95117487743109)) (lf 3288719405) (lf 139103053717661) (lf 3375385)) (node (lf 188435) (lf 16980074669) (lf 1062975421309026468) (lf 3539273)) (node (lf 53328528777233) (lf 1695949) (lf 7449960495) (lf 3449251)) (node (lf 127004935774371) (lf 119311307530389) (lf 16980599003) (lf 139648446742556)))) (node (node (node (node (lf 1597603) (lf 13087637548) (lf 1597603) (lf 1597603)) (lf 792726454291169416) (lf 1794139) (lf 115457138711704186634747966)) (node (node (lf 5435957257) (lf 15301640271) (lf 5435957257) (lf 5435957257)) (lf 3959840803) (lf 12987084341976450695200) (lf 3326247)) (node (lf 1261038684136980488) (lf 140200686117051) (lf 136355080077480) (lf 3277149)) (node (lf 8338730055520019054755) (lf 15906480325) (lf 1657385143260282928) (lf 11275395112))) (node (node (node (lf 11074183301) (lf 125356540198966) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 53332555816989) (lf 3195139)) (node (node (lf 82814444134824463330082835) (lf 126458870415456) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 34638441930791) (lf 7181492323) (lf 3391797)) (node (lf 10478164982626875818004) (lf 1614019) (lf 68726792478821) (lf 3457381)) (node (lf 55528357404677) (lf 794705) (lf 2056371) (lf 14228185172))) (node (node (node (lf 2751537157) (lf 139650460008506) (lf 2751537157) (lf 2751537157)) (lf 7449468971) (lf 139103322218715) (lf 3383707)) (node (lf 5704491029) (lf 34638576050203) (lf 13134568224772871192612) (lf 3309887)) (node (lf 10671579287) (lf 843847) (lf 139104127590605) (lf 3408241)) (node (lf 25841275035683) (lf 14698569875) (lf 2056315) (lf 102265050841116))) (node (node (node (lf 1187975) (lf 15033172035) (lf 1187975) (lf 1187975)) (lf 3288702993) (lf 6510338139) (lf 3490073)) (node (lf 3691175955) (lf 16980123805) (lf 13208400242012121219110) (lf 3293515)) (node (lf 123708011454623) (lf 1794255) (lf 69826438291503) (lf 3391869)) (node (lf 127005875364007) (lf 990910679573217476) (lf 17114816699) (lf 12886278184)))) (node (node (node (node (lf 4630585349) (lf 123156845821996) (lf 4630585349) (lf 4630585349)) (lf 1044931881915941000) (lf 6107586587) (lf 115457101795695841518534718)) (node (node (lf 9731940489) (lf 2031695) (lf 9731940489) (lf 9731940489)) (lf 12282388627) (lf 123710025179345) (lf 3457321)) (node (lf 32437539397651) (lf 140200686117039) (lf 7449960491) (lf 3375457)) (node (lf 55528088969251) (lf 663631) (lf 974947) (lf 12214919222))) (node (node (node (lf 73735) (lf 139650191573046) (lf 73735) (lf 73735)) (lf 11068532859376786292772) (lf 53332555767885) (lf 3285391)) (node (node (lf 14161207443) (lf 126459138850916) (lf 14161207443) (lf 14161207443)) (lf 93696104703966975552176150) (lf 15772459235) (lf 3522869)) (node (lf 8117288054694580748428) (lf 1613893) (lf 7315693645) (lf 3408231)) (node (lf 125905424130211) (lf 123709085556881) (lf 137454121795762) (lf 15301927012))) (node (node (node (lf 335881) (lf 1695936) (lf 335881) (lf 335881)) (lf 11879702695) (lf 123709890928845) (lf 3211535)) (node (lf 5704491029) (lf 11585104751532957843482) (lf 130307497681061) (lf 3178821)) (node (lf 14966579351) (lf 5436399625) (lf 1135037413930598604) (lf 3506545)) (node (lf 56628003282983) (lf 51132995624981) (lf 8389615675) (lf 10469629980))) (node (node (node (lf 1302663) (lf 15435874371) (lf 1302663) (lf 1302663)) (lf 106114751783081) (lf 69825498701855) (lf 3375389)) (node (lf 1543675913) (lf 1564735) (lf 1071984270166999238) (lf 3391829)) (node (lf 1008894837821505680) (lf 1925339) (lf 1076488969238724782) (lf 3506557)) (node (lf 22542605918217) (lf 990910679573102740) (lf 14020102025499227553884) (lf 13892911144))))) (node (node (node (node (node (lf 1204357) (lf 16644374568) (lf 1204357) (lf 1204357)) (lf 10920724715757726105608) (lf 1540295950055653398) (lf 16980599021)) (node (node (lf 927837191354318982) (lf 16913031292) (lf 927837191354318982) (lf 927837191354318982)) (lf 797232803100295312) (lf 140202833862875) (lf 3178785)) (node (lf 2214764553) (lf 69823216705567) (lf 136904835916005) (lf 3359063)) (node (lf 87650737709102135901454371) (lf 7315497029) (lf 8657952817) (lf 3441023))) (node (node (node (lf 4630814725) (lf 139649520484396) (lf 4630814725) (lf 4630814725)) (lf 58827831894059) (lf 14967070875) (lf 140203706269886)) (node (node (lf 7674638256168252833928) (lf 17047347326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387139474911428628) (lf 1013431976714698912) (lf 3391789)) (node (lf 981886983952621714) (lf 12953575585) (lf 16846282987) (lf 3514795)) (node (lf 24741763391493) (lf 1695943) (lf 1007667) (lf 1597447))) (node (node (node (lf 1237127) (lf 13893058618) (lf 1237127) (lf 1237127)) (lf 8707655931444491223180) (lf 68725987057693) (lf 3449251)) (node (node (lf 172051) (lf 138553901154406) (lf 172051) (lf 172051)) (lf 104465886920854) (lf 8634112179769926238370) (lf 3506487)) (node (lf 6375596059) (lf 6778560517) (lf 68726792429645) (lf 3391851)) (node (lf 125905692565637) (lf 6107603027) (lf 7986798647) (lf 16912449543))) (node (node (node (lf 42334217805837) (lf 2031808) (lf 42334217805837) (lf 42334217805837)) (lf 16040452263) (lf 139103322218653) (lf 3358995)) (node (lf 1237015) (lf 12953542813) (lf 1062977070778040484) (lf 3424585)) (node (lf 6509830175) (lf 180325276237832) (lf 1957999) (lf 3473779)) (node (lf 88859811084653856798556166) (lf 1531274456545656852) (lf 8255135803) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 102266124582956) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 15034163412) (lf 70927023595583)) (node (node (lf 5435957261) (lf 14228774996) (lf 5435957261) (lf 5435957261)) (lf 417827) (lf 53332690051105) (lf 3211559)) (node (lf 10330428900450144256008) (lf 11732696719070832476190) (lf 136355080093924) (lf 3490135)) (node (lf 11476983971) (lf 100344827939109294114897932) (lf 8657707057) (lf 10469212167))) (node (node (node (lf 11074084997) (lf 13893025846) (lf 11074084997) (lf 11074084997)) (lf 837765199746654370) (lf 1810525) (lf 8658083937)) (node (node (lf 5570207763) (lf 138552693194836) (lf 5570207763) (lf 5570207763)) (lf 169328146415636) (lf 6913040483) (lf 3178801)) (node (lf 51129237069845) (lf 581699) (lf 7315742821) (lf 3375461)) (node (lf 55528088969221) (lf 6510223437) (lf 13651140118577370775602) (lf 1105999))) (node (node (node (lf 1140924421) (lf 126456320278586) (lf 1140924421) (lf 1140924421)) (lf 4228259887) (lf 68725718491165) (lf 3514795)) (node (node (lf 5704425491) (lf 139654889193596) (lf 5704425491) (lf 5704425491)) (lf 3825655849) (lf 1603340847750594628) (lf 3440955)) (node (lf 86441664369572614550798358) (lf 954875284410613892) (lf 139104127639781) (lf 3285391)) (node (lf 1026915284114751620) (lf 6107586579) (lf 2040024) (lf 92369446043676))) (node (node (node (lf 112710479126669) (lf 1597519) (lf 112710479126669) (lf 112710479126669)) (lf 3288719401) (lf 139103053652125) (lf 3408153)) (node (lf 3691241495) (lf 16980074653) (lf 1062977070777794724) (lf 3195211)) (node (lf 6509830161) (lf 1679555) (lf 8523735143) (lf 3187075)) (node (lf 100617059377319) (lf 121510330785941) (lf 16980598971) (lf 94569274638376)))) (node (node (node (node (lf 873787397950718084) (lf 11543371820) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957412) (lf 6376104027) (lf 115457138711704186634616894)) (node (node (lf 3288604689) (lf 15302516836) (lf 3288604689) (lf 3288604689)) (lf 3959840787) (lf 12987084341976450596896) (lf 3375401)) (node (lf 1261038684136964104) (lf 106115691372719) (lf 1925227) (lf 3211615)) (node (lf 1351717) (lf 15906611405) (lf 1657395038999150640) (lf 11543085063))) (node (node (node (lf 13221666949) (lf 126456051843126) (lf 13221666949) (lf 13221666949)) (lf 26941055131685) (lf 68725718605909) (lf 3219847)) (node (node (lf 10134659219) (lf 16644833376) (lf 10134659219) (lf 10134659219)) (lf 34638307581975) (lf 6913024035) (lf 3424565)) (node (lf 10478164980977407000588) (lf 1630403) (lf 59930565189677) (lf 3506533)) (node (lf 6778298373) (lf 6510223377) (lf 1859795) (lf 15033171975))) (node (node (node (lf 2751602697) (lf 1572931) (lf 2751602697) (lf 2751602697)) (lf 4228243495) (lf 139103053766869) (lf 3178765)) (node (lf 172037) (lf 11584834533905444192282) (lf 1603340847750348836) (lf 3326271)) (node (lf 12819095707) (lf 113263053914246) (lf 139104127590573) (lf 3441009)) (node (lf 30239321546787) (lf 981901281160872082) (lf 8523849851) (lf 12886179868))) (node (node (node (lf 1302673) (lf 15033983072) (lf 1302673) (lf 1302673)) (lf 3288670225) (lf 69825498701915) (lf 3522841)) (node (lf 100615985488019) (lf 16979959965) (lf 13208400238163494748198) (lf 3342667)) (node (lf 106113677893777) (lf 1925327) (lf 110621361574202983892762670) (lf 3416479)) (node (lf 6715398561535624495238) (lf 990910679573217428) (lf 16846250171) (lf 11274838056)))) (node (node (node (node (lf 1409392645) (lf 125355869110316) (lf 1409392645) (lf 1409392645)) (lf 1400875) (lf 104576584825608357357961242) (lf 140204578824415)) (node (node (lf 10805715081) (lf 2031823) (lf 10805715081) (lf 10805715081)) (lf 12550824099) (lf 123710025179297) (lf 3506473)) (node (lf 50031738724379) (lf 140200686117023) (lf 109412288176133265261609002) (lf 3408225)) (node (lf 3020202019) (lf 647239) (lf 974931) (lf 12482723847))) (node (node (node (lf 188423) (lf 12886425658) (lf 188423) (lf 188423)) (lf 11068532859376786243596) (lf 68725987057749) (lf 3293443)) (node (node (lf 12013756563) (lf 16644866148) (lf 12013756563) (lf 12013756563)) (lf 105015642841255) (lf 15369789603) (lf 3359031)) (node (lf 2214846487) (lf 5704884293) (lf 7315693613) (lf 3424615)) (node (lf 125905692565667) (lf 123159329751244) (lf 8523800679) (lf 15435874311))) (node (node (node (lf 92918464454789) (lf 14228652116) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 139103322218709) (lf 3244303)) (node (lf 5704425477) (lf 11585104749883086422042) (lf 130307766132933) (lf 3227973)) (node (lf 14966841503) (lf 5436383241) (lf 1135037413930598572) (lf 3539313)) (node (lf 56628540153895) (lf 1531274456545771588) (lf 8523833451) (lf 13892812828))) (node (node (node (lf 1433735) (lf 15436636262) (lf 1433735) (lf 1433735)) (lf 106114751766697) (lf 8523604059) (lf 3440925)) (node (lf 3825393685) (lf 34638576148527) (lf 1071984270166999206) (lf 3424597)) (node (lf 1008911880453079196) (lf 1053962173398220994) (lf 1144045712696787118) (lf 3539325)) (node (lf 26940786663433) (lf 5570617367) (lf 1711438235534573676) (lf 116559507521576))))) (node (node (node (node (node (lf 1335429) (lf 138549740404776) (lf 1335429) (lf 1335429)) (lf 10920724719606218145800) (lf 1540295949250248726) (lf 16980484317)) (node (node (lf 1187857) (lf 17046683715) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 140202833862815) (lf 3359011)) (node (lf 3825475605) (lf 69823216672815) (lf 128108608659625) (lf 3408215)) (node (lf 11208532131) (lf 5167947789) (lf 8657936465) (lf 3473791))) (node (node (node (lf 78582687194285503361908741) (lf 102266795671606) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10994736874783114616866) (lf 14698569883) (lf 1148555359906676926)) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (lf 169328549183524) (lf 1013431976446263456) (lf 3440941)) (node (lf 1286173) (lf 106115624206496) (lf 16040943787) (lf 3539297)) (node (lf 55528357437477) (lf 1827023) (lf 811091) (lf 1105987))) (node (node (node (lf 1368199) (lf 116560715481146) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 68725718556749) (lf 3457285)) (node (node (lf 5704425491) (lf 139653412798566) (lf 5704425491) (lf 5704425491)) (lf 855784546461073558) (lf 1876069) (lf 3522871)) (node (lf 4228112407) (lf 97926681115943859833552900) (lf 68726792429613) (lf 3441003)) (node (lf 774711505958748292) (lf 5704933395) (lf 974903) (lf 16912539772))) (node (node (node (lf 9887797112474236461060) (lf 16913006716) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040583343) (lf 139103053717709) (lf 3490067)) (node (lf 2080563219) (lf 16980123835) (lf 8707908163813707907236) (lf 3457353)) (node (lf 2214830097) (lf 180325276221448) (lf 7449960551) (lf 3506547)) (node (lf 88859811120685952352403462) (lf 121510599237843) (lf 17114833147) (lf 16644276252)))) (node (node (node (node (lf 1335443) (lf 12886310956) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 16644776148) (lf 69826438225983)) (node (node (lf 2214731785) (lf 15033172047) (lf 2214731785) (lf 2214731785)) (lf 417811) (lf 12987084341976450695248) (lf 3227943)) (node (lf 1261038684136980500) (lf 11732696719070564040734) (lf 128108541542568) (lf 3539287)) (node (lf 12013854883) (lf 14027432133) (lf 1657395038999380048) (lf 10470088732))) (node (node (node (lf 13221568645) (lf 116560447045686) (lf 13221568645) (lf 13221568645)) (lf 1053937981860438178) (lf 53332555817045) (lf 8658067553)) (node (node (lf 1812127763) (lf 139652204838996) (lf 1812127763) (lf 1812127763)) (lf 169328549068820) (lf 7181475939) (lf 3211569)) (node (lf 51129505521685) (lf 680003) (lf 8389501035) (lf 3391845)) (node (lf 3020201989) (lf 663629) (lf 2056419) (lf 1695879))) (node (node (node (lf 2751537157) (lf 16644522042) (lf 2751537157) (lf 2751537157)) (lf 7449485359) (lf 105180088500219139439820828) (lf 3522821)) (node (lf 1946329093) (lf 466985) (lf 1603340847750594596) (lf 3522875)) (node (lf 10805829783) (lf 1026932878448541828) (lf 130307900350637) (lf 3309935)) (node (lf 1026915284316102788) (lf 14698586323) (lf 16712007896) (lf 94568469331996))) (node (node (node (lf 385055) (lf 14227767363) (lf 385055) (lf 385055)) (lf 26941055115281) (lf 8265136760400524181660) (lf 3424537)) (node (lf 253975) (lf 12953428125) (lf 1892455) (lf 3244363)) (node (lf 10625756950164884652048) (lf 1794253) (lf 7449927727) (lf 3219847)) (node (lf 127005875314855) (lf 121510599237781) (lf 17114816747) (lf 100066832859176)))) (node (node (node (node (lf 1089541) (lf 13892943916) (lf 1089541) (lf 1089541)) (lf 1044928033423917192) (lf 6241869851) (lf 115457138711704186097745982)) (node (node (lf 5436088337) (lf 15435874383) (lf 5436088337) (lf 5436088337)) (lf 12550856883) (lf 12987084341976316379168) (lf 3408169)) (node (lf 1269787) (lf 106115691372703) (lf 7449976939) (lf 3318163)) (node (lf 24741763391523) (lf 8707854109071898083468) (lf 1657395038864932912) (lf 11543830572))) (node (node (node (lf 13221798021) (lf 16644489270) (lf 13221798021) (lf 13221798021)) (lf 59926672416805) (lf 51133398294557) (lf 3227907)) (node (node (lf 12013707411) (lf 138553498501216) (lf 12013707411) (lf 12013707411)) (lf 93696104730989123407855654) (lf 106993846205060452603936802) (lf 3473717)) (node (lf 10478164982626875768844) (lf 1728707) (lf 68726792478765) (lf 3539301)) (node (lf 88255274378863047984037892) (lf 663569) (lf 1859763) (lf 15033491552))) (node (node (node (lf 139273) (lf 1597632) (lf 139273) (lf 139273)) (lf 7449468967) (lf 121510733455517) (lf 3244301)) (node (lf 696341) (lf 11585104751532957909034) (lf 130307766132963) (lf 3350935)) (node (lf 14966579355) (lf 5436399685) (lf 130307497500845) (lf 3457393)) (node (lf 56627600613411) (lf 1744981) (lf 8389615723) (lf 10469531676))) (node (node (node (lf 1433745) (lf 15301640259) (lf 1433745) (lf 1433745)) (lf 11215841098488869093392) (lf 8523620447) (lf 3277083)) (node (lf 86871553228934) (lf 105565599924380) (lf 13208400242012120989734) (lf 3440973)) (node (lf 123708011454621) (lf 1794243) (lf 140203773485287) (lf 3441021)) (node (lf 8486285992611741450374) (lf 972894631594852500) (lf 16846119099) (lf 13087604776)))) (node (node (node (node (lf 4630618117) (lf 126455380754476) (lf 4630618117) (lf 4630618117)) (lf 32438747504683) (lf 14967087323) (lf 140204511707358)) (node (node (lf 11879456905) (lf 16912449615) (lf 11879456905) (lf 11879456905)) (lf 12550824083) (lf 123709890961569) (lf 3522857)) (node (lf 10404368998033204142098) (lf 140200551866551) (lf 16040960235) (lf 3440993)) (node (lf 55528357404707) (lf 778319) (lf 974899) (lf 12483354682))) (node (node (node (lf 319495) (lf 12482797626) (lf 319495) (lf 319495)) (lf 15906250925) (lf 53332555767837) (lf 3326211)) (node (node (lf 7748434236364146507923) (lf 138553766936676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 104465887019174) (lf 15772475619) (lf 3408183)) (node (lf 4228128799) (lf 6778626117) (lf 8389501005) (lf 3457383)) (node (lf 95119098552453) (lf 114912791199888) (lf 1040503) (lf 15436144742))) (node (node (node (lf 79174032212100) (lf 15033958496) (lf 79174032212100) (lf 79174032212100)) (lf 11745452199) (lf 123709890928797) (lf 3260687)) (node (lf 117108525670547) (lf 12819325083) (lf 130307766132901) (lf 3342661)) (node (lf 1318945) (lf 180325276237892) (lf 1067481769849749676) (lf 3359091)) (node (lf 56628540137507) (lf 1531274456545771540) (lf 8523833435) (lf 116558702215196))) (node (node (node (lf 1433759) (lf 2031683) (lf 1433759) (lf 1433759)) (lf 97318390276241) (lf 6376087583) (lf 3490077)) (node (lf 2214780937) (lf 34638576148511) (lf 1044962122311188646) (lf 3473749)) (node (lf 1008911880453062800) (lf 1679437) (lf 8657952877) (lf 3359103)) (node (lf 89462576903014139050622984) (lf 6375923735) (lf 1711438235534573660) (lf 123156577386536))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27a625984b511b527962d183de93bf0a24153463780e2197432c87690eda18dc3428001018605ba4e7c0ed01d223a24ddc1ab136b0a2415549af83a20b0a4b7c341135d25562d583de928f1c1434dc9470d35237e300875f92fa0f7a376c50b0dd91ce62fe8733923e165a0f4c1e912491cbe07885c705711bb629c88c08d670d4c27a4281850209e404246ad84ee1ab403846758ca61332337c169092d194e4aa87328ca3102c2e646498a7217f2321c76b0cdd145e2f389b50bce145c45c864d13d222ba31ac6510ce9145e2f388cb137620244ef8509118e0ecc28b833b06a60d7c37186430e5e273c43445178bce2224452864d115e232c4dd880913be142c4608509118e17a42f6885312de0a2c4f288df06fe221c3e488a30ba616c41fc80c10a2e06c44dc451786a6170c25683b3055a1ac435986b70ca6190c32487390ebe1b8c38e873309e213d42d68365099e095c28b83c900ae15fc1b484950dda11e431a865b8cb601c24ddc6050bce279432688af111222944b785ed10a627dc1a488c113e6179c06889ba93ef179c44488a50c9a22bc46589e50bd2237c2f688530b6216bc1fc80c100b627cc460892309d6231c0ca835313420a2c16782a513eb234437149f380b60a2c0d582cf054a27c6486811493bf179c4ef49ef86a627b625684f093d7239415649e785f60c9a4f2c5e70bd22224452896f0c9a22bc46f89e71172057c4f289e98816232a4f3c169137527962d884a9071e0fca4f1c6490d3527860f782be93bf172c46546998ed61a624eec0d3137d276e1d984968ddf1bbc1b449d9822a275e34d87590ce127564a08696935f12b4266464d8bce17b4429828b1196193416780d7101221a42e5850b11820d044e787330c921adc15681b1135d273e28588c105e2273a4dac5cd119519362f38889114a25bc326852b0aa615644da88c1104a1adc0d886490e6627424e9c48d021d27461a084d48c9b179c3268868939f209429e899c939b12b429e84ce939713442d383e08c9b179c2f688530c9a230417987eb1393036c380c28b05521ae43928701138f0d0449d49c586820f92326c5e70c9a26ee3f589ad85e621a2326c5e70bda214c14589bb054e1ae432687010d66190c34b88cb01b621a41788825135a142c40489c384e226f24e0c3c307bd26fe0b489b6937b016c10449ad935a24ea4ddc5e7119616bc0ca84e50a1620240d189b9904a0bc443449b780b604524dac5ed0bce214c1458889114a25bc2a98559118223fc41249ad8b5e0cec1a089ac9367141c27249b181ae0f824d7c2f1104926b627188c09357154c27249a983d20afa4d3c34909d51c4e0d282088de31c4c31dc3690c761bc2339c7250ce5191635a86b70c8a19243bb8733134b18042d084ce93470a2c48049918972141c4c849a187660d924cfc5c503ba0ada4cec4cd09aa12b40d881ab103e14243f6499b807a00fc15d4999899e16842fe499783ba08024cac1dd04091d3622a89948e0b035c15741cf8f021c120e4c1c9000e073a32fc65f0e9a1b424cac3cf07f1264e0e1834b09d126460dd84e48eff1dfc3c086b0931f14942dd498d8ada11dc30b498b895a133a4c4c5d50bf9261e14582ad11f217f20bfc76b0eed05f60be807502fd26160fd818103c5186606b82a90b560f8230bc6190b32185a4c1c5e105ad26062cf85a50c2925fe0d588bc92fb1ddc37ec76b0df925ee2e08301057125e62d285fe92ef15b42c749758dda0da233fc64d0cfd25ce23b861492e30c7c160496f8bd217ac1be496d92361dc24b5c31b063a0212495c92b0e7125a618882c092cf12b44a8496592120f824b1c9090559258625c84e292bf0e4c1c8860892bb179c304495b8be60b824acc5d50a8e17f24abc5db0bfd251611e89450bf925563ac877892a70c64310495191ca13424a7c7330eb21bfa4a6c1ed12970c54162494984f607b410c49478c921ada340c6510d0125163bc86a98eb21aa24a1c27b01091d4e3a989418eea1cba49fc3cf07e924f6322871e92770f0c1f0493988961802352c7750d49248635a876b0d4d1bee49086fa926f0704109487190e2005249ac7b3111a021205fc3d1017d1cc63b58730908321043cf8014926714142e445d18a161742498c61112361c6a497c2bb125b23b434a492b8f021d42494c10f0d7b1af43c0866a924f01c41b4865b0ede1bb2492c2bf0586056407b45b58b6a0fa427449238a0a172a391c7250e451dce3b989218eea1c7248fc8f30ea5247648d87508e7b1dac39e46c78ca21b1a48dc7810efd24663c286c18ed61b0248bc785122b1dac3844913879e16ea488c2a90d77194435d490f8222243635987750cd9242e18c8622921323dc35c4907889617fa482c75f0b59198e21685fa8c8301c4320866292071114249490183460a9a47fc1b1054d23f60b98179010923ee0d582a691f3235c3bb48f78c9a1c0247ac28b055123ce3ba877291e31cb4477c7810e7123b63c086bc91d704dc099806302360464474c00100e218cc3b7865a8c73000431c863691cf133c472c6b711c71d6439948e185120aa246fc45508ce0df217bc319063e0bda46ec7750df5236e00083690c6e1da437748d988ba182246bc6450d6923562ed85fc91a71af415c48d18eea1aca356c6590eda1ab21bcc3790029233e0f0856f09e5) (q (ReplayFast.packedGroup 6 0x18c169822104461bd431c89cf079a1972542c3010a2e182417d82cd0522035c53c86b10d721adc0e7867311ee1aa454582f105e62a340d18a8483fb0b342e380f102620aec08881fd0479061611084b503092a160e7852b06020bec1668271047a2a14098c3c301e20f7c098810e950b2a143f54a8d950a2092545c869150b188c238876294ff2a1453f4a8984de018411e4a85859a0a4454282f11032068c54386bf0e5d2a1e46882a505e603443ef4a8585220b3453c8a838d622a06476872e8e2f002438b4a7f859a0a4442e8a7f0a2e18242958a790d621adc47688e3133e218c49188610356274253fc5c101ae0b3453ec0f10f5d29ee009801100121d1a475c69f0dd519fe35c867f0d621b2409981370232047403080650c8223ac37a82210bc60b5a53cc0d7055129de29e89d094eb1b9c3384a738a36277600086a1044d1c5e00880130e2d21e60b4843f10f22772538c01300222102532c01300221cfa501c05b134122260ec888893ff23b40e789878e5e1d8c17d84710c4525d600980110e91256e10f88e8911307544e7488582221af44bd48818d8a1c34203487d80b6044243cc3b310eb190c4ff487184e2165a436c5970d331a643aa419783aa065c10248578a3e15f2409c505097213a4272839306991fde03a82848fb3170415b47b38ff21fd447447118b620fd2194c3290e2223a23d7c2890ece0aa43d4c8d10d7d1e9625d85ba8f1f0a5c18f895a8f030a7c14e83768eeb0a3414786388edf0e541c983f8817f0a7c05f476d8a7220023b5c5b907f11da63e681ab0fc51d9e14482b88ecb176c4c347638b8e299200ac7b700291d5e3e387568e931f0c3a447478f461d1a3b0c7b310e11d163df87448e7f1e3c39f472b8f761caa394c7cb0e511c963c987248e2f1e5c38b47598bd6280a1bec7af06f91c463d687108daf00e436b433580920cd2194c7a706510d561d2835486fb1ea41be401380260df2004c00906f90046008837c802b21d400a4757910a00523a4c88100291d1e42b80148e8b21f400a473f8fb20052395c87900291ca644480148e4b1fdc00a471790260052388c86d00291b5e3d2801486ef0ddc00a4335866a0052194c32900290cde19b801486db0db400a43338666005219cc339002918fe36b863e8dab1b5c36a46a38dae1a8a349c6d70d2519e636b867886d31c5c1b440718e2e01c2000c717000119963b486648d1f1da434746d98ede25d2319c76f0c65193e3b6864e81671b6405940278db2009a34fc6d90d3d1aae36c86aa8d0f1dac34346e58ed61b92341c7750d05199e3ba86668d971dd436546598e4a196231ec7250c791c36392870c8dd31c9437446698eb219a2330c7590cc1191e3ac86468def1d643ab46f38eb21cfa373c7590dcd10763c0841c830b1e040c2465d8f0219722d6c7650b591a263b385ac8d0f1d8c2d646838ec216b228ec7470a3919a63a4851c8ccf1d1428e44b78e5612da332c729096d1076388841c871b1bdc1c643698de60da20c2c687030919863448184829b1a0c0a640b38cd202ca32ec6650165196633380b280e31984038464f8cb201c2325c65d00e1009e32780268c8f191c013463d8c96009a000c63d000118fe31f8000939f00f44e749e9866227a24c6c62d131929be14b82c0919f171446744e78a0e139a501c3cf1405261601d898492f70a444bd41e7807e079a0f1c03f03c5079601f81e4896f0cc425b4575874215d2241c39f09050d1e195834693fb010c4fe434d86660d3202fc04300bd0efe1d183be877b0e8c1de40f7808a03da0fbc04703ed15ee1d4857a83eb011c0fa43d5866e0f521a7c333069d15f61d4857c898b0ce42624489874e12221aac33506a928861308a2094db15b4535c4ad09e529a64f285fe94cf0c641934a65878603c42024a238896288a32fc28f051a06a431c430b8cbe0c2a319c6330001298e02e821294c31ddc2fe46cf8db21b3a52fc2d90d621b263c086c8920b16a426742298f0224120c9c229032529762d9862294b7108420f862292ab25541544a59808a011c1634a578b660afa52ac75f0bfd1ad642286b494a70c4c3124a51890211f4493468580e219643b68684949f07042764a4d8aee1882469c2fb0f02234a511c0db14451a2e3b7868a949709b413a830d861a197e32f8070949306ac40e4a47909211dc4294a458556290e34d820089cf070425c84e682ff17540bf4a4181ca101251fc0e5058928f618b8315010928ee1d483a7105a1fec44c862505f6267a51cc9fb0c8a0a9a51bc1b10346200251ac2891201250e14189429467189431183a90b66149415f81ef0af528c61908323010928be2ff85a307b928b6141808494570f0c2034a298766165a513c4b909f528962cf859d1429288e0bf82a88d6b1e7c042417f8d6a05fc2ff4a218a4e08ba50fc28b055928761e48473080518c63b6863100011b763b486dc943703c40884a1981ca101a49ec1cf0dc11c2649e8708942f23bc3b84a158552284e48483de942311ac20883fa941f176c506c4450bfd282e0688a088deb1bd41b4410d8552243408649d5835608224cbc4ad132e27542674a09822a281e48682a8940b0a2415d4a0388aa10aa500c3b506c927fe38f849693fb00bc02f49fb8b4a16a430089f98ca6133a4fbc3c306820f844f9c94f0999) (ReplayFast.packedGroup 6 0xf8421a80c685ff0bfc17e864a961f12bc55349078bb6241a09ec13d02212c3625784cc96030a440768b009617169c27a456b84da15aa576c6ef096218e211ac6d915da08d449346f182ca03b4089444f8de2113a584c3190581050e0a182d8960f14fc2fd499b93361e6256ec39b0742163a0cdc4b103351c4e55c8add124d013e0278712960b08240c082069607079c103456b8ad61642580c2ff0571031e06388da95ff1d2c2ba4afd878e031c1f04afb8bd217ac53d4af984de082257bc20515eb03944d74af380aa059c08a4af183a213ca577c28b14f12bb618483070cb52bae178870503462032574c7750ddd066e0cd84ce95cf18cc31c865b0ad61bba572c72309292b8e19b83390b750966136825504b20804265859095c309b42ca859704ae132c100443b809e009410443b1876210ec2474adf87be0e0c1f04abb878a047421b8abb08392b76197832b07c12b3e2f081410d0a043a55dc3c5082a0f7a342c5e102922b3a0a0c13f028218520b7c68502dd2a2e1978331045127fe2f08303046b15c430941318262201c11a880492cf1fec4b342358fe21ff411a87ef05222a2c16580d71012193415489ff0d612a2e18085c10ffa29f616580d714f92a1e2b284fc8f0f1e1c37984f0846b08d43f84a718a761bba11ac7fd046a1fca4b3c00900260044392467f8682259c156423585e21fb414580d70cfe1ffc1e18a711246200c2e18353151617842b68adf08e212941d58a8704d20c9c17d86130f161b3c35d8983046a0ab2543c3c314e2248c40183530b862aec5438add14f12b7e2e185e10ada2a3a56ec3530b861d4455581cf0206101a55dc6b10d6e073c37b840315062a1a538c0d7100228dc1a08abb055919fe14582f10fda035c3fa87910ff20ecc538826904d60c9c17982fb06321f34404843f02d2125c33f871b055a1b2411a898294e30a2c17887ed0766035c543875d0d760ab451b8923100629c4545ca8b101129c62b68a7115830bcc3e64a878b2e1654295853d0c12200428b89230ada200a098c131150e2b044644adb81ae07f60d581fc94e305a421f83b314e12b0641c8851115a219c06b82cf15b21ae435b867313c62b044668319064e09a402d8207147e0442560cad90d62246c56d8269064e0bec54988c512462b0256dcad90d6e278c35d889f0f8a2b6c45f8923118a016c5544adb859e06ac4de4ad985160b3c53c4ac1917e0a2c06b82cf15812b4e34781e6950f2a1c569884e95ab103c2544ad390ca22ac569828b01ae0b3c17882a915aa208256bc56d0b7a184256ac1a30cb12b4e138865c95a314b425784ce885f0f1421783de959f0c1430a4abd8dea03bc3204a87957a211c145885d05e2206413881a3059e26f45438696957b04c455e4acb89a21cdc39a86bb11ee0aac2d589b09593068c16787050d6e1aa435c8a89047a08ec032806301cd2af606b82cf157a2b2c52482af0d721adc47b88e3159209c40fe881c95930b3c06b8abd159629245644acd901620cc4e6883495972af42e582cf0a0a2b2c1348271101e2034405881f051629e419386b105f60c6448d8acc9597172c28280d7059e2b2c0d1880f101a202c40f828b00b629e435886b90d6e246c33989e30222081c07281d1058a0bec18c8acd95262092565c0d7059e2b264de8ac78d2e23441574ac5859e0a2c32c8a7895871c1432cc6b713c626f2073c0d70516088410f82230dde1bd431c8641078e046c073865894f7216c53d4abd81ae0b3c2e58abd05e220f4430828b158306ac53c86b90d6e23dc47181fc957f140c44c4abd859e14142aa860905e2145c3d08859107a218c145805b14f21aec5544a6580122992524c1a314912aee35c88f713612ae601e803b02212ade34d8208956b068c4de4a3f83a228fa4ecc2cf13b22752559c36309a22ac64a086e2955f1cdc2684aad91c6133a555c3530b861d443aa81cf0dca100c5418364955315b41a985c307861bac387874306ca0d8c201840709e20ebc1a1847d01d627a2553c1a7099d2a9628f857a95470afc1618159016a03da550c405153f073c3354a9d8ea61642538ca710b292a6e069843f07bd2a66138880e952f17844b94a95897214142724a938bc2274a548c4fb09fe09942be4a8f8c222a3648b84029517193418c86090c420c9c2a68a8584ba15ea541c47107561292538c75b0e46125a4b9c5bf12e5274e2de856d0c2504c609888ad10a20b3414880d714f203c4166887d8d7219cc43e41ff81e20f0c35886b9039e19cc47b81fe93971b943aa4763895a13d20ffc76313a60f7a0fec341139504c6098883d108e0b34178880d0512035c0d182ab0d721adc33989e303fa0bc40ff880c854b002453841ff859a09c443e82cd056a016c0ff41fd85e220340d18289059a035c54182aa82630a44152886510fe22ac3e0889b059a2a1417d82ff05fa0bc441082f30fce035c0d189a3064e1ac435c86b711da19cc47b86a9078603c409881fd13620f7c087843702ce190413482390a320e1437a4a85859a219414882f110422a0c4d14975801225d253fc2f30fcd19761788820879b11d423d892685a701540b68114854b0a441668a7f0602145c304852b150a1ec4437888b10ba0bc440c82f303461f7c06882a50d621adc3548a8904e20bfc17e86410c960a4411e823b00ca))) (q (ReplayFast.packedGroup 6 0x27b62de856d13d927be2df856d13dd2d4629c884a969f2754103884b03ba14144264a5d94ba0b025a6ca9b08110d3625e84e909ca154c1a64b4b8766125211bc237107924a649487669673274c2d084f08d831b14360870d0f0a2ce259bc1a304111bee1a984f689271bec24949af952a195659b84e28c9f193c32a80668bbf0a1c4d745dd8bba177a5a4c35f09e223bc3704a718a5a29c22efc5df124d2d1e0ca804b168b09a41094b4388062d062d384f0967f03c439785ab080921d643a89be967b03444df4b3b8356262a59cc4050b4625ca59bc03706992bae1a984f0948f14242e54a3f88e2187a47dc53d0b211c8614488fa8d7b24ac278423795d6212417987d302d20344178880d0b961af442683b3046d1af6282850910961fc4138805b13b108de575884905e61f4c0b480d105e2203411b85e70d7908de2e1884910a6291c316856d092a1c6c393872112361aec37b861112ee16542d2823705591af62e182f30fa60344178880d0b961af43f8850b109606c429e84ad06a6133c396873711de1aec27882af0aca0b2c4a988268d7b2bac42482f30fa605a406882f1101a0b3c0d182710d7a0abc41386b90d6e0c6433989e3021e28fc100499f863615ea4cac4f10e821cf438687850806168c59149778c5a25da35ecaeb1092172c59b884d051220fc42182a9051207742e2805b0d7a1ac435c86b711da19cc4f1899f05a626541038199035209344e74b37907e210c282884b137606ac1d9805b0d721adc33986e913c604441698367040a0d1444446bd85761af40884b35887e2cae1e183df1656100a599c35308052cae46e8706964f1c3435c4aeb8ca2211c41e82f30fa6036c2e58b270fe20b3c5754b278a161424425858110992bae3288847107a0bc440681a300b62bac587c6b713c609c41044ac383462b0a4fbc3530b860f0c256834113ee13343968735039e1ba420380fb06c52b9e11486b095b319444244acb8bce16ea555c169021d2a6e38687409507142c2e549d780b608244eb8112938b1b9c3904969964e187a483c4b909fd21e64248a4709251d7e069844b0ebe241a131c2630c330994310422f84be0634117411581a6045440385090a16231445f8581868212b42e1835313ee24ec37c86ff11de1b9c278858106bd161646888dd0c31045608a8585117e141446288790ce61ba447b870d00b6034c16789b702be25962e183c306a627041b28403085a2a0a43cc585117e016c28288c501a61ae4167886710f2044407280f110722b6442888cf852e25a243cc89f11061f1433688dd0cd6073c31a80d30b860f0c1a989c112762b7c5158437068603ac4f48ae68b0b034c1a082cf035616142d485a712ca0aaa2c2c1ab1595045645b88cf10721614403850b117e0b2c08a458581a60b3408a88bf0a0a23142e281dd10f2016c4df866b0cda19c447788dd13c6081c2c284f30b4e2a6a08ac43f01a604544e248cf916e10fc0b480d3119e201c16789971555233e28588bf0766271437d88ce95570ecc46749978e4e18d44db48cf8922125c238862d10ce233418c86230c4a16cc29282bf09f209942bd41158e0618d40b48115021e1bf438f86ff11c61be4477843f113e220c4df834100ae01444038509118a0ecc25685c5092e133446784d10afe273c0c084f292631bcc361488187e60fd401ac035069d14d629a8b0e89030f241e588da885f101c20483cb0c7210ba23fc29905360cca217c6ef08fe192a13cc0ef01d623a20cbc1a704e214f44cb40c7908e210c41f879d00b6065c42985d5018e14e429f852f10961414426856d0b7a0b3c06b83c315520d4c547848108fa1b6437a8b2b04da09d432d40c78baa016c063884b0a0a21342b685bd04f221242de856d07860d4c5558a8f1506163a13cc5d5087a0ecc23b8930818f17540634197908e20f402d8843107e1e74598884907862cd44258505109a170c5558279101a1504138842f0b2216942e985a10bb215942b78ae712a61b1c34f8827059a065a13cc84d108a1e7c13c8827059a07741448880885f21241e18843107e1e7406b88df085e112c599880c966b14e406385a101ae27da599c2ef0fa52cc62458b14923b184448e858e965f06ac267491f9312247c2c84b2d8786035c36c86f50e2a2cac3878a2b080603bc2414b2b80b61a7c31a89bd160a04440d480eb0c7d2b9e1a9805b0dd61c3c3a1836306ca28ac27a84f106860cf41db80eb01de075c5734b298c861c7a593c56509e12c9658d85470503238c3bc85fc84f30c64533828104f2121c31286230bde15ea591c5bf08ee1842590c5fd123e163a589c53903562af62fe88f9054d10be2e183530a822b742fe8b1307560ebc1db87710b4e0f2425281cf11de13d4278847103b6159c55e840884df0b340d641a587ca10bc19e8926832f016c2e281dd132a065c15d8207034a09bc4e74b1f95b22c7647c89569637151c5534b1989fe13ec58bc26503e902be16c80af0a330b5c16c8519023e19e437a4b15881a1732589c54115ba17f41d58771094a073c588c47108052b762a082710e7122062e283c306a603c444082ba926324c4247491990360bbc3f041ad86020a4454b89190e5d031e02d8539068217f43bb87790dca1bf439886f706c60d9c0cd84d5161a133456e8041065a0ebc0d685a707ba) (q (ReplayFast.packedGroup 6 0x2a8408941d9818e209c2e380ed00de1fc447681cf0e5e052c523884d06a61022037c0c7104e0b345bf884d1702172c282884b00b60964424806f06ae1bac0ec8235085e16345c6423581e21a5434e88ed0ce62e3a0ecc23710a2172c037862900b62e040638827059a1e7442181d90cd619c447689e3046907665bf884d0b961414425823710a214e41ab873703361d74387806f0c52214c12c805b018e209c07885c717020b343ce883f108604440898b2f0b4e101423881d90d86278c217827504da18da217c5cb00b6031c41382cd169d076607885c7059a1cbc15d82fb14960764312830d0aca025c2c94357846e21442e5806f0c52016c063882717020b343ce88430d8e1a7c5c882358e5e292c5a7406f84b2016c063882701e2171c5c082cd0f3a20fc4218b89076e01bc31a86c717222e1a037cb7f109a172c5c483b7075e096411b88510a0a212c29c80c7104e03c42e3879d107e210c38787370eba1df43c5819b00de08d41a28357085e101c2b58480846b14e42e384cd161a16842d385fb080a105436c82350cc71c54241406f8e6e08dc4288b7f109a172c282884b0a7201bc21785d783561352217cb7f109a172c282884b046e214429c873703361df43878b89076e0ebc1d582591092031c41380f10b8e1e7441f8843068a0d5c1a08409085e211c23885d70816198c2504b8984b221245bf884d0b961414425805b018e209c5c082cd171609d45c48b910dd62e325c8c0f10c6a1b1c5c7c113027e1cba5c5c259109208dc4288b7f109a172c282884b0a72016c5c589ca971309644248b7f109a172c282884b00b6031c41380f10b8e2e043ce883f10862e243738b8d86ce2e2e1a08651108d2e2616686c30ce22e1e15d8111022607640ea86378c6e033c0b74259846e21445bf884d0b961414425853900b6031c41380f10b8e2e04166879d107e210c31783b3170a09640b28b870d861de439782bb03b2196c18685d508ee24742fd85690862110436c4b8790861e7406388271702172c5bf884d0a0a212c11b88510a7218bc12c8165059a03c402d83b3170a20fc4f186e711c61bdc1b3819b0b2e0d14570865b0c660f2c5c3866b018a04425c3c0f10b8e0b3447681cf0e5e101423b8a4a84b30b34078805b07662e14089866b0ce2190c47689e30dce1bdc38f872f06ce163c5a582590c1e11e41864b8582da09d4089859717071bdc33848e983b207544744b299652044a5c0c0c70512209a5bfc0c7104e2df616681dd16f12dee1a183e096f31714078835316f2101c2d585a7057624c427a4b798b8a1c3c38586c70de60aec2d484f496ef0aec5bac5ab080d2dce2e280f106a628aa4e5c59713960d9a5b8c8f30d2d2dbe0e78a2a95631334558835e9227176450e89130bfd19d630185a70ce92d4611b88510a162d425a9c5090ada2132596c43113ef17642ff49698bfe17f41c484310ddd24f649e8408922723cc383487996a6123a239c47908e6249a43ac6f30dfd1e7e23889688e670ecc222873289b3196c32586330eea0314154447f8a7206ac4ea869711a2250409cc905054d03e629c8b3a818f20f40638847046e21442e6840b109204e407c880d05de1f4c22280d102d221e418c832704fa1fc431783b3059e21d207cc139018e211c2e6840b109208dc428847f10a60c6419382690c5e0ecc2a085970e721d443ae875b0b4a16642e985a3039e1aec391862308e22d2c202810101f20aa209cc4d9101a11fc4298319027111fe06388470b9a102c42485cb046e214431585d5076611fc56e87f0898b254c31285f1091104e64b284d9018e211c2e6840b046e21143cf82f902ea04e404284c50b6617c415f848904ca1892262c5cd0816172c4a9862304c6122426282c489b3057c06388470b9a102c42485cb046e214419282ef0fa6111443c896502f601dc52e89530c4612241bd841f098a27dc16244c5879e0dec07b800f053602d415f891307f213e426c84c494bb16cc2f785f1057e122431289f789f215ea4b2c14f02a2297243cc40b109208dc42888530c5621e2063c9f710962a0c3f882cf00b6035c1e1823710a2248c4268b2d018e0ebc4b28ade965b035c1e185d9086a237c4e08a130b0e259637f86e716ad031e11b885113ee212c54187f116de035c02d8843107e20f4491884d12ca0d4c2e182cf09161b6438a80c71382284c59586f90c52120c0e780ef1455031e11b885113ee212c54187f116de035c02d8843107e1e7441e8923109a25941a985c30b960b3c24583d7085a112c3e98177018e18a44298b2d04d2299a4b2c3530b860f0c29785d70ace12cc46f84f108961cec3a087d311ba1ba4386817712c92dbe2e683d708191cce399860296db150430149f7846e214429c8adb0fe2291c4fb4a1381ae284c3be87770d761bf44aa4a1381ae25e42ff8a790b46284a56dc2cf03561c1435c86b711ee238c56d4af18aca2bc25b5c629131127de4fb884c88ff08dc42885090a16213450b884a87d30fa423f85ba96d30cec1fc4b678a5e175c2fe4b658ae215a4493465f855e197c1544879846e214442985d510f21dcc2ff4b63805e00dc10b4b618a16070410a4b5f876625da5aec5090a012d6e29c873896b301641db8b571396165250bc53913de285c4c44b5786a60d925aac5fb0ee6123a5a9c7090805) (ReplayFast.packedGroup 6 0xbdc205851d0a72291c5cb886310be12b42e1835307662d1c5d885fd0aca174c2d1861f02fa0294588451d8c5e217a17bca47047e01ac29c885d0a3a218a11fc06b0b9a291c516823f0a720bdc2058b9f0a3a148e16588348a3b25bc2e1858106a61cb407e8b6e85ef08fc17b8b9c87df101c1e0c70d0d110ef62b382230a390bde29c8a4715061dcc17b82cb0fa10bde317853905ca0bbc03785db0bfa1ddc39882cb101606c4566423f950608fa0bdc3c30896034c46f406b950601ac0bd8a2d047f0b2c419417b95062184035c17b178201ac5cb417d86a6170c07e8109147d01ae2f385cd148e218c25685c306a601ac2388bbf047e217c20680c107660fbc304852b014a1024201803d17860cbc37086e3156223bc4a0833f068a13c427a898b0742159c0c08480814b217c1d983530b8612b4158870f0e161aec37386f316ae0d7c27884f506560cfc2b283a10ace15bc0e88621176e0c7c244806f08260a2c15686d90d1a2612035ca4710c60d4c2e184ad175e179c5c985cd0c46187c1908a310aca15ec27883710a46147c39d87410c122374374870d078216ec14c829b06f201745e18a2b10ba102c23583bd05ee05f413f806b01492f0e08180fd16ae16041d9885d07cf102c42f43c1885a0f041f3840710ba03f41ef423f948e218c1a985c3095a179c2e68a8308e22efc42f83b3047e074427a87410dd21c345ab8103081108fe2f38bb7047d2efe23883530b86102c24c885d0c120f0c2958403177e25ba11fc40d047e12225dbc323176d08fe1b7837b08aa1d34304834f0abe08fc0df802f0425126e24e849b01492f060bd8866977f1c3439a417b945a05ec189806f169a291c17982f105962efa51fcb570dc2073c47784f10812159451f4bbf906a1f444058bbd851603444f5c53d036227ac4c546bd81a616020bdca2d0b9a1af413d8327169a179c1798623093a05ea5ddc11511591af630586bd0a2e2d3616588388d7b291c5dd86230c4211c42b2857b06f6147c35e88c5107212b44b5c5c506a603c45a684f08d7b2e4c52385cd0c120bc424c8b9d091201d44b58269059620d440583b3095a170c1a9853d0d7a164a5ddc2cb0f3528b618c8a2d14bb011402382c4945b0c645dd8a33074e172c52e85cd145a2eee03f894d17562ee614d80f6945b0c6451983a7093a121c5168a6682f701dc03f827b02f5297652e8283041e02145dbc15b0589297618c85cb064e259452e8319064e25945198a4712a615ec1bd84888ee70ecc3178772976b06c415642a386821bf439882a315412ece172806e85470a8c4e84bb18d7a163a0aec6210c3e05742444b478a7212b43b887770ef223bc37287310dee13d41b28b990b2e07445a34a2f91ba23cc5174baf8016000c0068746975b011402382c28ee705a422284970ee6180a5d5c1ed06420afa5d4c53905022e625d3c215005a08625d2c1c1101d07a614c81e893530a644d44b0b87a202d41fc41539616101a05cc0b902a52e8e29c891e9743034c2258a548b1b14e42c68b98972b0a645ca4b9f859620ba5cec2cb10612e6e18c82bf064e07b40494a4188e229025ccc539131511ee23d861494db16f45364b8f8b7a2e3a5cbc2cb10512e5614d874697270ea41d3861e92d702144b5832702a2188a0bdc17b064d2e464798958971f15b43b888ef14d52e36197832b07c5054e0a980f6971712142f88622971324141564b87859e1fca5c0c6b911ae23dc3bb8a6896ff112c4e04b5385320cd25a8c8b90c5222da5a7c005001e072a04fc215013e085a506c5d51419263e4c7857c965f234447982a70b4a1802532c7dd14c926561a985bf08ee26542d085a7151d2c3644e854d0aa625d2571c01315c52bb6008800901c52b8e008800906fa0a845714ad983560a3c06282aa95430f842d384cc94970ecc24744af895e2bb24fbc9f912b127b621c89f688eb10cc23a848e933f0c6452b8952908715e418d8620907f056c24447f187ea0fcc060833b12a20aba3cec68f0c9518de127824b09e50d6e06482a886af068431c409382ea024a12cc29b057d024e0b88084812302440498596846f107c52d899f0c3d076600d8346818f213c037c0c7104e0b2c0ec82590ee2172c11b88510baa01bc3f88b510c5217f212cc06f0fe2291c426823710a207642ea835711de172c2858b5116a6212c31489ed06b62c820eccaa100de1fc41ab80c7104e08dc428879d107e210c1448637108e2b642e585cd148e2d44205884d00ae01444248b79076607840ef8597149609640ec87508c6f031c413828914f21adc47185cb00de18dc3f84ad9846e21442e6840b0c5e2122550c06f0fe2172c285884b148e213425680c7104e17145a8826906ae012c0788b7906a607441098195099e1cb40e78b7511da0d5c04880c7104e1e7442181d90e5e09341864a4b818e209c144879d107e210c3b8877d03b21aec26c490f83020a9a38ac15f064d18de285884b00de1fc42848b5112de21322c6c65313110d5e1ab80c7104e1236078828901ae243c53c435786ae12322b5c0d5018a18ca246cad9108d0d5e11b88510c5e0d5a217ca7516ad0d5e063882701e2171c03787f1046e21442e58a4716a221341d9835316ae1b8437586e3039e18d447984090226123430142598bfa180c5b385d90882249a11ac16508f2)))) (q (q (ReplayFast.packedGroup 6 0x9c40b4881705de29923afcbe5152e294c45041319476216c55f86c303f2194444680d707862e4c422875f142a016c2168a0902be04c23afc37306ea0e8c1d3836b0ebe2fec58f4b9386e60dd41b582e71142175451182e514c92afe0fc808301020a1c1458289018e20b450883110ca20b0444680f7001e07dc5138adb112928ee361885b0c52228451d828b14a70b9c0634a3b86d60dcc1ba885b0d8618a445083a7074618b4448846514ca0344328888d0786016c50a8a09085a301a361c85b074e0ea4452862517fe2e4c17d882d157e0b2414486c30d7e171c15b46c3914a2e4c2f388a1181a18bc448885b14a621145ff882d05120b2455f85d3074e0ea431282fb03f20dcc1ba83a306d6234436588f30e42238416c8895144e28ec36189e318221804216812d17f130462c48c0f80b6081a606c85b114a294c4228b930bce22845ff882d05120b242e983a70752189417d81f910d61eac1cc8b13112a289c51d86bf11a21b2c47988e1054e0b642fe85ff16ce008405581990a7e105c46d4a278a0a289a505c1691415302e07284089813068c1574c0782be129255fc5af074a0ea40e881dd157d1f6614887d8980b2e344b44c03971a08225ffc3a707522ffa600c1ab059208125ffc3190c49289e1d283a9144d2ff60c082f6946b0b2451a4bfb885a2fe653281770949294e1d383a914a511960bb846509492fde0dd81b90abd2fd61d483a70c3e22920a3c147021d2a7654e898a97e71adc46b88e30eee26625f8c2c9106d2fbe486810e97db17e43178b5097d718a4434425d84ba15f25f4c56d09012f9e45e85391191269e0de8557134d2f962ea897297c70a243974be191ca0aba5efc53909a92f762cc85fc80b30164500456b97a604442b5865a8fb30c043ec497991a223cc4bc82a897b703643ba4bd9921a0aba5ebc0d707bd0f3613a826d07992a762b68a9c97ab151c0d3894497a705b402a811297a3176c50f88f90c012e8e22583c314a92e360d481990c712a1e0e88a86970b10fc06d83c314292d9628b8b5988aa18221dcc05507712cfe13a8b58876b015c1da417d8b8605f211bc5f1046d1c8616487208ac717cc2f785f1054915762ae83710ac506965c681a487730ee45c242f786560bda11bc37b046d2b661d08b6492530b2c4944473873e11ca474c03f11d12aee2e38b3e84f300f413c4a51873e294248fc629123d2a3e2f28aba8daf16fc54743298dae0ca21e6c39f07990d562e18354890318a45d1434d800e0d32197c32f09011ece3c887b293770b3c56c458d8c5216320f4c00d03d11236165848c92cb0c8c4b24933859226ea0c2c293030909fe13f8932979f0b3c4024717902e1c5a152c845054925d644e8974979b06340fb4a758d360a9a43ac87507c10ed61da816d06ca29d40894bcb8c5e180a555c0f115552f261d9835e978f2df44044bc5868a06d42684a07940e043a5a0c38f077d148e1a98355839e23bc5a08406854709dc29182cf100a0a8c1aa88bc96df0a6c3a443558f860d544ca88c314c707bc1f4484f8506298a151c4770c5a0a8c3c48723169605a43f3886505ca213c1458b6e977f03843a44b6f8f121c8c5a581690fce21941778b6f03622082151c8650c5a0a8c41082e3109e2efc17d8a96977f18b4171884f0bc22b5c46181ef057e16dc2df8bbe9787035c1a083e0977f18b42f08ad711861f0c308856506aa140a151c3b310ca1d4c46181ef0546213c508c311052e0afa151c53d036218b424582a3177e2d2a151c28b0a7a06c4393871d0e3e1aec4a088f305460ab426a895911560304068833b119228443f34bbf90ca05a408387e70eca0bcc4644b6f8f161e2435d8723055a041c5a54933837e298a1f4c507120d09de291848b0c160b3c13b879316de2654401850507d224ca5a3c3b30c5a175429c8b4696df0ecc3168bbf16de11dc2474bbf90022e1c31687270e3a1aec4798bbf100e2f0629c8988977f0b9c037828b05e60bc43e687ed01a228dc1564bb78a7a0bc43f64b6f90022e1c3fa87910ff20ecc31685bf08ee12540b2816d15ca05a45604ae58c5a175429c844108622d9448e4ac19582201a4a4c2f1103100b64a481ed04f62dbc016821484ef291c1678277132a218a13bc3b30c5a172c285899510f61ef444b88bb0b7e11dc5db8277103e06c457288c505e60b9c3f2806f02d203441458495055a1aec3934ae5876618b42ea8b5512b22474220843116b61dec139872316ca1abe0b28b4a84ef11dc2df889710f60ecc316823305e223142ea8b55123a110421885690ae21b643578b5b131209dc3bd816d15c92ede29c853d118a25de178881e8ea714f44e6875312ed24965d68924935f12e427d8a9106e2147c4d743e9897210341aa84fb1522149428f84e306960fa25c8c04906a92dbe03b805f1291027e04f805f042d2d1e23b8b54939b06c44e64b1184fa2d8202ec28300ba086a291c523159b0b2c41b45238b9628fc28489950a4528fe16582cf0fdd28c640082c9106526562b6862d132928b60ca8b9892db25b4549498597221e0a0f4c00f03d11bce1da84948d671c242044689895a1aca17bc33f068a236a0bec353068212b40be84f482b30b0c0ac82be82fb1cec3a088dd0e1a24ec07e8a2a80d72a0c11f806b10c102962f9831f0c4101ae035823f0b9a) (q (ReplayFast.packedGroup 6 0x112c60c87e30b660bbc51d83a6914322fc56d88ac907f2444450479d90ce217445288608cd30a942e58509124619443ff88b1116e016c55686688d8316fc15285cb0a12248c26285cd0b3a145c60c879d18221ae435b88f711c62f0c3fe86c110b91e765258651182e217a262c8b90ca23032152c5bf054a131438ac2cf180e01ac57b44c5854a1c5424585bf0b322e9451e8c07157e0c643ce8af715062b8c1d985390c5e2d6c59082690aca1314193479d854a2e9402d8a0b163e0bbc53a81a30f391c56152871516222a0c035883f0b36167c57182f114ea14f40d888e696230a9458882cf15ed2e4e14c826303ed2c4641f82a515ee016c5888a0b8b3e282a588c2f3163d20fe1528ba48e2b16fc1528c06891f25bc4a78bc2881b122c20642a59246172c284859b091e0a941678b87105a201c3b687730c5e1f345ee87770e620bbc51d84ce854b172c2848923091e122c2cf8bed107e0a94403876d0fe61dcc31787cd17ba1df435d82ef14760a9a152c59b0b3e06ac15386b711c6133c29c805b03560a94134886711420c6438a8b92907f21845888c19063216cc2f882c1057e13e441f8624891f16fc28b848f059e28fc5c38c171011123e2df85171826306424787f30b8e305c3f7448f8b36167c0d582a70d6e238c267852b12ba10b42cd81ab0b3e0a9c35b88e309a20cfc195805b054a278c102824b007e1ae439183b3155a09d45688473091d30664308b11182f0c644a9862309f2305616282bf02b62ee2609c5bf10d2202446082f100b606ac3ce882490b714242ce859b105a216c3fe4c0d9012303446044c592ca13125f6c9230b96142424585bf119a2fb4404866911812bb63288aec9823167c53c82a9054e229c06881b10fbe0bd440c4c0d95b622ba603c5c3118d2ffe0728bfb83a20bec1624bf9817a10aa5fac5e70c3d2f6e2e188a895a72b4c32b4b9b8b32167c4538b9b16252afe2e18abe974b170c4314b9b80b62ab62cd859f03560a9c15286b70b122ab25c9c05b0b3e28240688b93054e1ae433986e9022610045014b93835628ec3b482f5117d2c7e2e187e49623171c4194af78b86200a576c5c311652b8e2e188ba957f171c41a4a758b86207a525c40b0b8e20c251ec5c3118928ee51b8a490fd9289e2388b4a89bb0fec26e8608928714ac2a08ba5152900a6014894293e700a4576497d80522b8a499c0291735024e0148092801300a4004401180520042009c029002524b60148a3c91fb00a447e408580520212473c8e7054d116622c8a7a92231fbc419882f114b035c23248a18b8e20e244ec33b07f5226650880c6912b034453f489188aa119c4ba403587e60fd44af8034911b238c26640a38142028c10c486b8b3a166c3fe880710021db442dcbc3068227ca416c5090a0a200240bc3a30cb905fe0bf82a68fbb0bbc3f347ab8bd217ac4ba479d84e20a92361c1d10d6e278c10246c187462522334c5990b3e2c4a232c59b0b3e06ac29c88e70555106e07288ce874f0b3c2cf82ab0d721adc33989e315ee04421d1c59b0a7a2a9a1ccc82105e223221bac2e710c90dae17280c68567034448842a58b3e29d4104427791561f9c23588c8847f11ac22a846714c900a6014889c82fb11dc360402990b600a445086c3148e22640be83a3074e08fc44a8995112211943ee86bd0ca222320cfc941139905f601488a1114a179c5fa40b186a62f22041c5690cd1020606280d50c7d00a644e86c30052067a03cc43d142500a6361817d10b6020c452827717fe0bec41685cd0b8a00a43178891081629f444640298d86216c04188a517fe20b42e2827705f60a942ed828b06ea0dac2fc84c70ab614e40408079175217f405881950ee2205c47686c904fa0adc16b81d1043a084c122802900bd020e256853901061eac1cc85d50c5226242de856d0b1a2fa43b88b21036223bc48d80990c6e2b5c4e9814b0d59067e523889881630a442e284ad0bb614e43d583990bfa2ea43b88777033e23b436482290e620ae416c82d7099a02c420d822305ed08fe54186c282fb2a0c44a40818d86216c040823f11490206040879d11321b0c42d85d50c52274c0be878303a223cc2fe85390a82225458888168103020417d8277114a05f40e882b3105a1fee16283a997720afa13bc3a7075218920bec79d11321b0c13b88910ca22a0c446817d11290a9615288a48f3b291c361c0830ff5158e29f86028107020c44e43738a7e113430142a586ea0dcc1b582a5074e0ea42b183130c4d15ae2a085fc874b2f6c15743858f3a079a0fac5a315ad04c61a0853907ba25f42fd4083859e04c436185cd010620b40fa8891081622345be8adb1132289c44a41f5905a0c24183805b105a1704144886b0f560e941cc83a901e211dc5be8899144e22540d581f503a20754281856b095619ac33681cf1282101456884cf178a13441c2832e8107173409882fb0d8607e40418081125a0a1c14c829b01ee0b140e881f7144e22540d5805b14ea0812496c1f9010602041b582c1057e03dc0e88005001e07dc5138895069e06ac02d8adb040a223434e840b16161c8c448842d108b18b423b8a4a8ebf0444486893283eb0aec4968204831b06340fa41318d8604c444889951132289c44a805b08ee28ec42d837306ea0dac3af878b0f121a7c39189d51696) (ReplayFast.packedGroup 6 0x2f9645283f2962f15b42ea88ef0e7a1d443c285910b2a2b5c297853f076e294244ec0c111392a76020803f09e9033e2a284cc804f033c013403b84e22a7200cc03b003125560188954877b14c41de4027868a009a489c431122508d607782349537170c54d40898b7a2c5a00cc089003112be19884ae8a47170c29143bd8bc60ef2494c03112511ebe01887ae941b18ac5064a7d8b8e29f2588c4b916212e6e2e18b9a8d13170c34449a78c562f9225ec4bd134d1d9e0188766831b097c0c640cd819a2f7614782a894330f0c4e386f90bbf0d4c0e78a190bbd1dfe3bf8aee97b70a2453c468f8d1e078a38bc5530e2d29962f485eb14c92c0e5828b0295d323e41574aaf9426111c06b8585068623cc5b38ae88367040c1b1402780c606cc0288027155d2f360158212977f14e41a085fd0eee1bf43988aa0976f0ebc52845df91de12b43b185df04510a061a0853905022f7a5d3c32d066213c25cdc3c316652e4e21a85fe96df15b448f4a9b86a628ac54d84f6953b069c29e8a9c950f23b448d87d9150e184a4c0c291018d245e48b898096a728ac54f8110803300643274b3986620cac2698876966b156453d4af785da1f52236c50b15ed11662368458963f1a5c4de4ae991a225e4154843515d1085628481ef04292c6e41f871c897712ec2724aad851e2ab2571c775054d28962d885f70bea2892260c50909822b8a58bc56d11de246c59c495991fe23e44ac4b118a0e13a257bc4bb0a9a1392576c18103c92ab60668aac95c707ac27f4ad5853e16ea564c8830baa2a2a55fcb9110252ab61e38a1494bf07743ec4a5981b62382512c8a507f1204e2828812911b13fc27d8187162d168637f85a11119204e25c8b1909fe001c0c38812812b0254512471180b211ca0fac1f50809137638884dc91cf16942d088e691fb073c60588fc949b219c592880e874b26543f2435b874a0a3c1ad4a4b888a25e251ec8f51079289604c8494842f074410b49f9830213d24d7c9cd104921d61e1834110ea27ba4b8c50b13de22c24aac0db1669241e319868d03c523f648d81cf11de100c2d185a70c2a2fec27a4217832a085a0f9ca5d03e60b1241fc8d111ba255240bc25f179900f601e804108111e9621f80db13811bce0b586f2874b2e341d2474f807a010451543a5874a0a9a12ec4ff0a0212fc12e41438a0a26ba057c143015d0e0e26083828db715945904385807e0e12334c5ef149918c615686b711c629da2cfc54300ca08f22cec9f90bf9166e1a581c509d51666371835e898b070c0dd87488937155c2a7897488cb002400880130e5500062ba80010e9d118e2828906870707c427f42a58f4a2292092c2fb0aca11c43124031854a049401882a510ca16fc4658bcf07062b32200cb910a050fae06f8bbe877715dc25f850280630a940188124827716dc0f784ff174e04ea018c669098a00c415285c7106e0e0e0f78319057e0b142d9829b01ee056c31142df91ca134a159c38306bd07ce0f6808482770a6c5a94031854a2014334803105660a9445e897f054a119406887e7054a166c41f4031854a00c4092c5c3118501b613282be80630acc3348599098a00c406b806d0be6031c47a86b911ee17bc15285f112ea1f0c1eb85c7138220dc16f842d0fce05dc20785af094612a4243861d07762e440f9850280db0a9403683190b8e20da036c2a50f8600c406b83d71716188c31084870b86230c16f88430aee1f9c47e808512ea118c1dd8ad480630a94455887f1136171c41b8319171600c42d985b10be617bc0638975114a116c1fc80c111ea016c35c86b70ce61ba44f1811101ca1004163836503a20edc102820703520664136827880630a942e3883706322e2c2e188c3097222ac2cf89531086188c2bb848712ea229422d806d0fce034415486b90d6e19cc37489e30062127447e83f30b722962018c8ab08b60dfc2e388370b86230c3e0887f098e167402d811101ca10040758363024a0b1c360876b0006005c0158031010a0d1c24d86db04d22c1431841258972074427c897080db116c0bb859d00da16ec1fc80e10d8101b62dc83d107d62964042806d02760b94092459d88b612a41f983bb0b72296404242df8b3a167c50541f383e60212159c5990cd20b7c15288c9117a0a942cf82f3102e1f9c159873690d7118443542df854a16fc46588c905be22ac17987e701ae0a942df88cb0f8221fc44d8a25085a10dc4ae852b0aaa0b9c41080c704e22b22505c44b142925c627481950409244600481c691b32d9c60248a586960d241be801100260cca3a2c011002600243a2486b8aa6257241fc59f054e1adc4718b1b10b516661528669107e232415288b5076618bc02d859914162b743f3885b85de208241fc2a50cd2167c1788821034609c432c89008f3b0a5c4b8471597e60a9a16fc5e70b32167c46c8b0d0aaa2e2c242875910420bec08b82df1202297c06346c185322dba334c2a510c9131615285bf11950e9e5c3806b10d10a961d385bf0e2a16fc15283a7180e2e9455f8aed17b6035c18c859d0b3e29e435c867311ee2f0c5718a8315ee016c08880e505820b142d98b92874f0e9c15285cb0a12248c1678b87105a1ffc328886b176e216a1d3c5bf054a172c2848923098a1b04334886b0b8e016c3ce883f11422e6c06b8a2515b6))) (q (ReplayFast.packedGroup 6 0x2c1434d8c0492ef230c60589771006218c17987e501a205a4627862d118e145c626895c989f230c43182f3188f1f9406882e7109a0a2c6234c4d918e307441a895306322a945d5c07f175525de43188c300b6302c17987e514e6068c4bb4c4998920bc44ce4c4b85de1f92379c8ff120229dc45d447597022382126c3b308ea211423b8443092a1bcc0b18ad9049a1652624c53d12ed2bfe1a38023004a0ab252ac5fb16ce262430184410db22bfa2ecc5d914a9311e0b48c0b14123074154805b106a1ae440186730e46043c5a580e508e211dc4a688c7063228ca606c8c505e6218a605c2a3059e231c0358802883725e460e866d106a106c0874c0585160a9a484c909143d2f76177881e96db0a2c16e49f180b627c22fdc5d9086217ea027c271009d2d3e2a6874481db03b40b0810e94ef2a0c4014647809a191a30bc61714ed2cd6316817c964f10fc3374af78ca222a2576c5f10bde1d1229bc5ff0a6e17f24ccc8f31282069c4cc4aa78a721332546c4f90a1d293629e81f9170e068c1198a8d154e1cdc35d8aed0b4a2544433862f14992bb60fc8b870a7a2a34553873703461aec4a88aec951b14f40fc8b87034616a45468aed90ce18bc38a4a8d84e207e45c381a30cb207e45c381a312a129ce0b489f0934b250447989a4936703145ee4691897226ca041c5e10446020a0fdc0f101ae0a2401886f90e0623b40e786bb0c6a2f8c15d8a2b05560444087814704aa023c03883530d2207ea4eec03105161784114405d83860172490c1a304e20ab4490823c930b11143178b6c8a37146c30d85a71519256e2f082d91306046408d895a91e318ac4c289a68fb3269c3c188f31419033e1e583c9065e0bdc06747878d1223c44c5451b8f0e186a055c2530042260c16c86130a36060c05589dc8153094c010830112f61f644c18613015206045394ae7959a2b2e0788c048aa3154440743878a9208f41c384d483f707ec57641f58b7e073c48d81f48b3b1c5447385a90b39076e2b781db09ed2ad60d18200947b0b3c51e4a6980ae05b40894a4f81a22aaa0a6c4790232102448a814c948716ac1534a2f852e24924dfc06b170d15462a88b3492a30a9c157828b01a22bdc41e412581e2073c5738355024a10224a7cb2716e518564a882ac8b9f17d46064599945e1662260c27504da249a1f6c8dd11e629a21f3c5f50b75090e0d182890592077452182a6828b0c1416c81450c29072e2b38c0a83930a2c47f41b98a16293a0c5c80f15322ad20c4c86503721fcc0608195031221845c382af0d721adc33989e318921f544df8c46831306e401984c7039606240c581c904862d3c3f9819507ce21a41f68867170e038c174853911ce253a1f6c51715960fb430443e78c1603045c380e3055e0bd446b88670eee2fac5e041b990ca0f9c0dc80c1032a003c0c381890b9e0abc35b88e3101e06ec4308b910982273443145cf924a2e5a1f3c0330e8e02d405b8c4b172e219403582c310d2083415183e70b9d312e43280330e8e172c0608195055e1ae433980df0faa02dc10685cd08162a8c42f8aab1051094e18182d704a6184a2a7c5570a9e0042624c033032a037c3a389bd037a2a624a7c83d0516219c4a78b12988f194442f4c4586de0dec2af494f8a3a19444324617929e271a212c271084909363088617049a1772621c0e101be1d1a4ccc547133131060a780f6829305243b340ad815a08a2034c38700d130fe387874316852fb635880e511de2fb41624c3d8a1230ee0f789e10b6e13fa61cc0f1140d12ee2a784ba986f14e44534bef97de238261ac4ad179130ce06888e0986314e43b94c2f92ae23e447a4395872a15825e4c6211852188a196c32d06562f22616c6ef0bb225a2615c1b1131530a6238896b8aca25aa60ecc1d11c10d5e0da8356984f0d0c31e492981e224a2612c6e106c5308e582820703b609e25bfc42d130d2dd60698b7e93a306c44e8482785120a2c4134ae78b8e2dd20c8c5f3052e0642520c5db15cd06463118a4103212a7e18f82be930f0a2c50a495f8362068c458852795061ffa211c95f0aa625821eacbdb0d62073c4768289130d06463118191058d098629382610af5064613181f7001e06442dd842307a910960d3820082af1e3c0ab842509111d3e3a78a9f15712ee624785a3177d2eae03b8bab177207ca0a3c13f028d308643f87c1113625d41bf8926983f035c5ed8c1d81e22fba24dc49b1041306e28f8527048908be293822e98332094410806b0fd9158e2238562972717645c94ae9852608844c146558caa1392573c28b15ce23d255dc1af055d273e31c8775033a0a9a15bc2b7057207840ef89ce89a716a4269417d81e211dc0be4917941a0344574417d82fa1cbc48b8aba926324c44f74be58b6217a42f58be4982f0a443974c118fa22df43f249f181a2152a384c7091695152e4f882ae8a6f10c42a585370de9295621a83c514a927de0d889f6853b141425c84fb111a2c6427284e90b6a0a7460845f78bee16ea609c83116fa22ca608c51f0b7630362fb88a4981712cc2784b7581e22dd2543c5c1150d2dd647681cf16e9301e5c680c50cbd301606887ae94db07445364b7596ea1cba4e2c495138a0d925b8cb7113112fee20a83c908052fb60e8868893ef151c4fb43338ada13c201bc0370665) (q (ReplayFast.packedGroup 6 0x1eb420b87bb0aba010c3df86b50f260b3402d86af0cda19c447989e30dce1bdc1b38ae114aa163a021c62f07661f0c022800d0006002c5be899506a61e4c394806b0085105e3e1804508c6039c5be841688c71f0c024804708c50f763e18045056201240fc8b7d10261efa098c3410c5e10f409885a107b915ae2e587c2825315ac1b7807b091204a43c987c3001a000c005801506e201f41d986db00d61ad4073857b06a6187c2f387c70c5e010e3e18a830f7614e435a80e7008a171c0238043024a1cb43a88b99032a2d142cb46db8f8601f402480470f9615f44ca8b5d0f7d1ad652387c28ad704a43c9850f8a1e19443e1450f8f8601143d68039001a000c005876102fb0b2c06b81fb138e2a0c3dd4129801a000c00587470a1e1eec0068003001615ac28787bb0a3205f41b787c3008a01f403d8073001a000c005840b002a122409482910d6a0ae618985f30c4504a61d9804501e2171c02d82cd050a1abc335867111da1bdc15c82fb0c4a188c2b285e70f8e18bc09446af801a000c005811302d20bbc39f4285808a03c42e3805b059a07e403e80730f2e0a140d3827113ae08240af869511a60c9a287c1f90f8601141588b7d0f7e2afc282834912c1064618981908a070b343af417d8a1e1f0c28187bf001a14143dd8003001605f4328856b95b61d820bec045001a0b343e585c100fa01ec03987a70f5a00e4001800b002a18b41d980f108ee09bc0be86b506120b9c3e38539168e0ee457245198b9a1f0a287c07d06e215f402480470a02039c281cb7d00890e2647f814391ca2732094c5390b1d01163cd800d0006002c5d785190f860e24281850f0bc22ebc14581430f36011c0068003008a002c3288015058a0bec23b89730f161e2435d86cf0e460b645a586af025215aa357c2a30551140e006800b00061d8428180d7059e1f0c3c98a471506039c2c087ba8ad70bcc39f45038f36011402381430a1e003400580030ec20b1417d82c30b6e1784018804915de1ac448d85028a331ca418c8a5c8287003400580030a321d84287879b0ad617843e1803101ae1abc3c982cf02851abe5238a8301ce28643dd4143801a002c00187610c1601243d6803915b6016c3dd814301ce2aa435d8aee8ad70034001800b0e521e6c02380450f460c6416245198f86146432887b68a330034001800b0e8e1e6c0238045058a0c6431687ca87131e6c3e387a30712011c02282c5063218a43e543898a1e1f1c3d180310bb61e6c0248047001a000c022800b0ad616dc16282fb06321f2c3e183890ec20f0c28c85038c2615942818a9301cd14663c587830d7623745778bc3059e1eec20bca830f250e263d1879b008a011c16283190f960bec287828b0062176c3d387ad001a000c0058651002a1f644b984770f161e0c3c486cf11e61c3439182d90bfa17fc20b8389015e10141e586af0a3115ae5d6879a8a1f1e6c03e807b00e6011c0068003008a002c35a8297058e0c443a343d5839629420c8c5f30c41039e07388c282bb176c2b54141889620fa095c54116d5039e36d80e7118a0504401815d0fca04ac454844b03221c0c37e86bb0eee29e42d28601150614e445d415d90c6057445982e5109a2bdc0a088030db6035c57786b911ee2a0c4e388ba8323035c4e0414182ba22cc57b805b0a1e218c02d83d503f2039c46286db02ba00c444b887b0f7a06442258435088e1f9438088c70baa18a4557866d0f0626dc088814101ca03ac467884d15de27fc35c88d702de23dc3bb827512762d9c1a18b048e03057445981770db60bbc53382e5103e09a442681a30de719644d1419187860f5c07388c50db600c4509883f130e18a4383884d118e0c440c8450f891a20d21eac0d7115204ae0ae86511165039e431815d11662bdc36d80e7118e193409583d5106904ae07388c702ba22cc2e685cb0de60c64236850f171612644358b4f12b9039e06b86db112e21ec3de86f31006016c173884d07860a2c2f0898715de282435886b905e61b2447b82f10fca24ec56f881f086e059c095834301ce2db2379c0d70db62a0c17388bb0e02213236dc15d1166218c16788c310061944541806b115222ec46380d706821bcc46285cb138e1b6c37f46f381ae18a42ea8bbe82bb057460588c28db7238c624446d8bce242a055c2a70bc202aa20dc8ff036214f44824237811e0d920aec15d1662230a0aec15d10c6230c316841b118e08dc31788c50db6119c3a282f1103e1bcc1578195034606c4401846d11751bce0ae862d0c5e231428b88630836231c23587e502d21b6c21686b90e460ecc24884710c460c6460e88348db7034406b86da82bb218c461815d118a311c0ae8c0c8db722a423587e482bb218c20d842d02ba1f94068816912f21c744ed415d80f222a446183b30916106c216887b0f7a11a422b82ef103e15045e5877d108a1aec4638aed0de605742d286da883725dc462841b109a18bc46c88bb0a72218c461828b181630c43f2871503622f7246cc8c314ee218c4bb88c5083621342ed88c30c5e302c44b887b0f7a0ecc56e881f11b219b459e8c4a91b3176c31788d111e626cc46c8c048837218c4618977118a18bc60582e50fca11140688169083521162ea862f0ee2246c591877b0e4611dc4228b4b088210c40b6816515b12c1637788db171a) (ReplayFast.packedGroup 6 0x1ffc2ed828b162622c41f186b10d721adc46b81cf0dd2278c3bb8b670bfa22d41a8817f0ffe050c29f8031082e223c43987b500b60d840d4819906a60cbc5ab84070b160edc611436182fe1ffc02d8351082e26f42c58b5686a305fc3ff852b082e12e42bd8505032a1b6c19d805b137a08142c581d106c20d4427f43e3882e23d406883e281bb197c5c680dd15c5118e171884886ef0ddc47a441b9212271a20bc17f059e1ffa1b6c9fb06d90f8e0a982331232217a0bfc17f02a6050c2fc88b500d61abc42f8b51117209f42b685d507c6285c45843e3828600c40a981c10a162d8410d81d100960d4c27b873b0e8223cc37485fd06c614ac19d81b8877712b40e5876309e21bbc12b868e86fb0d041f185a7154d05fe1be8849116a00c40a18a83116205fc3f0888f0f6a1abc06884ad06a623d452086b10d6e0f241e588ef11c61a240e58b9917fa2a9a1bec85f05c6054a0bfc15305de217a054c28b0bb600c44ab8c2f02fe1dc447686c9123602a219bc44b00290c260fb82be82af0a5c2f98a9f0c461d140ab421d852e2a7a0a9c81b02a622d441883bb12be050c2a083091162142c28287ff059e09c45b789bd11721a5c35288d10476268c10e884901731e3c05c879c8613050c2a0837d061230ac19b841a8613257c0a1854100621cb4398877716d622e418482a711ce072414385ab10922a7c2ef84f901490df60d881430a8217e435b8bf313c6238c5a88c2b0d5e0c241be43d586a615042ea8b6b0ada2dbc3b88b2104d609cc47788fd075e0f521ddc5cb1169067e06d8a0a82a70a240a1881b0a820b2c45a8153116206c447f86b713c6238c4c589c3033d054e165828902a60a9c35b89e315060df64e187fe86f312e42dd43778d7223dc4e0436d8c8a0ab20a1c14311690d3e574895a867309c455a41978592065a0a9c1a30a4d050e45b815310be0bc440d814315061ffc167805b03460bcc3f080d104e22adc60441439162217c19c87ff0d5e0bc440d82f302861f8219cc85f05e2206c173806f00b60b3c0e486b713c60ce219bc2cf033f1abc3ff414381a20cdc4588143059e172c3ff8971033e1cea0a1c1b102860aba19bc0d115061ffc194c2cf05990a1602d8b0e82a722dc0a982f110bd054e45c88b702a601bc28b881b10be0a14184c2cf00d61ffa142c2f30fc20344142828b061222c40d888ff0d6e278c471832917220cdc3ff805b067309c44ea4337939a1f62194c83113861ffc61a86ae86130bcc3f080d115061ffc166c1a304e21964604428585f60c644188b9d01e21eba0a9c2e710bd053607581108263178418185730a3504a602b8a00806f073c47781528007000c01b4029800600a2092c0031265024e001809281cf000c3c0408580060ce203ec00306ed01ee001837880e7000c19b404980060db2023c003125901160018084808712e428284e88073112c06d800d055a1ae446b88f70eee00564f28600801b16942d588de801710f431783410a7219d40984003801a002c0018073002a011c4ca856b0f860034005800300721d1c03980150766011c285872b095a01142e2872900d601240788b7906a6010c5e483b503c2077c092875705f60c4c33586e105e6031c5ab873f00a205a4555814d01860ca2024c1290bde17c41be404780721f0c284856a807301ec001800d00161c940398015025201140248047076601f43ab862f0e8e00e439482cd00b6105c5be80f10e560d3c1dd853906fa039c18980c7052209be2ed8b1281cf0f3c2f88a5b0c420fe42b280c10b1e2e0c0884039801a002c0018073002a01f43ab862f07661c9402285c70f4e1eb401c85d5132a11dc073853916aa247416680f1166a10c422085690ae20ee4184892680fb0114006800b00061c9403980150e8e01f4316826f14a501f6006800b00061d1c03d87250252011402480470e520bcc20b8b7d069e0eec1be80e30e9901ee0398b150f8501ce3e1807d00f601cc00680030016146420589350a1e0a14392424384e2090a073c7bb08c6039a277c4ef1509098627782608d231a44073480389de2a923f2cc3b01cd1f6661e80e68847108c07347cb89de304a3e3c4ef18210a7614e80e68f7f2a1c07347bd93c2039a3dbca6301cd085610a80e68f472c4407343a589de0e9212ec25d01cd1e6e44680e68f2f2afc073479389de2e923c4c94301cd1d862778a74827704ec07346698cd2039a1ddc3bb01cd0e0e1c180e688031004073475f905a039a3a2c4ef102d0fa61f480e68e2b210c07347019522039a36dc96101cd1ad65ae80e68d5f291c07345a19632039a2bdca9501cd139e27380e68af3264407341eb83d6039a0f8c1f101cd13e627c80e68aef15e407345118aee039a0f7c1ef01cd141628280e68a0f141c07345098a12039a0fbc4ef03ed1436277857a8a03140407344fd89fa039a27fc4ff01cd13ee27d80e6897f12fc07344b98972039a1eec4ef0a190dbe277851082fb248c073412982521f0c02287ad00720034001800b0a32102c3b0836f02fa1e4a1b7c00d02521f0c005800308161d84142c3dd15b61eea094c00d0006002c00a812906e20dbc3e1804500fa01ec2448baf0b421564173884105220a143c98a470db615ec5fa4285975e105c14287ba8b430034001800b002a1f1c31783b3008a04a4078852b0f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfe14289a28723029c2f6806f051606cc0ca8a990721029e0538864836f06dc61643bb836e0eea1a7c1b7069d14de0db8536849b06dc12640cf836e033a1c2c1b7070907ee0db81fa8e5706dc53844c1836e1302394c1b712b51c960db8c228e2706dc46d42b7836e0ada00cc1b7003117760db85dc895f06dc257430b836e0c2a356c1b70d590bde0db82f68deb06dc4b446ef836e23a226cc1b709b1193e0db864e815f06dc057432f836e0cba186c1b7061906960db81a484f306dc13c42ff836e0bfa0b7c1b702dd1b660db8926889f06dc22746a5836e1c4a1b4c1b706d118ee0db863a8d1f06dc36c4675836e1bd2320c1b70c81196e0db865a80e306dc038465f836e2222325c1b70ddd191e0db864a8bfb06dc4f441c781ae22aa053c00705e61f9c45580db05e2208419480a71009070e002800f038d029e3d582f105e60dfc00381b3032a145c2f585e90bda174c2d981c30376012405380c7115620843f3828b0062036c15686b10d6e1b2447785fd05f60c0441b82bf0b0a07442b686fa8bfb06dc3e0887f05b20b5c5748119023a087c1118c2111b601841a186468b0b2e443db4009836617ac2f485530012004c2aa81c715062c321c8c0d7059e196415641b38722001c0d984298bfa21720d9c4290b5e1814275833b0af60e442f680c70516145c2f585e90ba616144b387f30f221fd41bf82f305e215b43e687ed01b6197c37180db12761be438186bb06a60d540d982a88b0b16bc30284eb067617b406386750d1e0b3c3ea858505ea1a5c0c5468f85e60bc43e782cf0b0a068c1388b1e8ceb0cec14580db0cea1c0c35d82cf055119d606d893a88530e444028865000e22ac17987e705e2036c1948820872317b406380070a2e17ac2d7842915062c343d584eb0d220dfc19d838f07220bcc3f382f1104222ac06d856d0f8221fc01885d30ca2197c38387830d1e1a9433a861a8d4b18345cd468f8c2219d6238840f08f5197e0db828b11a223741568afd136206bc0ce85a7078a236c11185310ccd194606d862d076610fc1518b1b164d10a62f585e90b5e219453d850b135508fe53c87de841b01fc3fb4007847e08340038864847f19442f485eb114a16bc27185cb161908362f485eb114a16bc106860509c5038e09380e2841b17a42f588a50b5e083430284ea841b142c0e181bb041a17a444881950bd217ac45285b107f2030428b85ed0b66031c3a480b505862b3441b82af06021ac4476849c800f08fc2f485eb114a10a43288006847f0bcc2f485eb114a08fc32f8428847f17a42f588a50b5e08fc532855309c6197e32887e6847f17a42f588a50b5e16c411f83f90cbe138c274855317ee2a0c1f5465f8bd217ac45285b1047e0fe42d786510cbe2c34275465f83760faa003c127000e197c40240078bd217ac45285b10b5e0e741fc89f3000e154c275803305e2071a32fc5e90bd622942d781690cbe13ac0ca856a8ca3145c28289950ca1197e2f58b0c8ca30e741cd8be48bfb1ff417987df01a20ca44a444298bd617a42d784e309d2154c2aa80131221109e21384290b75177e2b7826b0b29171639189da8b1705cc02245738736173228cc5390a3115c63148b16856f171415b41fb859607ea098c5c3026115ae16789f083170b3c0c542538bc2094a0a2c5e1028915a61658c1c8a970b2c5f74527807e241a28ec5c3187d143e0188a408953170c59944a7859e2cf2252c2cb149d128e29e89d089430b2c60f449f86422eaa199c5bd066512761658be289330b2c5ed448b8c522f02237c48b08dd104624584108913122c2444143894e050a243c4a502851216251814288f712840a144618952050a0bcc179028505ce0b9814288a7114c0a1445188a2050a22fc49f0285117624e814288b7121c0a14417890a050a205c45b02850f8e23081428743117c0a1439f8932050a1cec45d02850e6e205814282ef05dc0a141b791360e6c3fc81b702fa224c0d582cf073e0e740188adb111619440a18a030dc21bac0e786bb1486100a1cdc6af036f0e6c44981b7113600c416787f900d6228c15181430ca2143c445439b836e226c1678a830ff106de0db847b073a0e6c01883a10ff2016c1b286e1039e23bc1f185a7082d0e86018889b0286172c1d0839d0736142c44985390c5e14662568bb0836f06dc23d889b073e0e74018840b1116035c5cd885916561c3c22586bb0fb623d41b5450f87420e741cd84ad06822d2223dc89f0a1e00c423d450f913600c43fc88591506224c25683e30e7625044e682f1102911ee1cf839d0736016c1b286e1039e23bc20185a707c506de2e6889a804323841538021036d118e34d8338882f0e7c1ce840287c70e741d084f086a31424282880906c223020bfc3ad0882125a0abc1c9149a1adc3f988e3139a1aba0a9c3010f7d051e0a3847a800f003c00380e28287050c1a8851d0bf22d440bf87ff00b6055c45881ab082e054c1f1883105de1f84068847f0a9609a40af8a6687c7050c1a8851d02fe1ffc02d81571162054c11980f10a06034448c4157916a05f40a183510a3a17e45a8817f0ffe016c20b8153111e21cc3e5835305de0c640ab87e11092034414588f514121ae435b815f02ce19cc37489e3064e04441b182690876308a1b0c539035616721a8c85f02a6118c0a1841702fe) (q (ReplayFast.packedGroup 6 0x2844063800505f60c6446580ed01eb25b40ae40ed8c52232a002c2330bf20b140028077064e18ac17c8c4111960a6c0924005800a22f401882c50f8221fc15f85b70b660a6c36084c501ee0d2c03f815b09d60f5440186271195017e17d83191526232a002c4c7046603b400282fb063223c44654005858a0c9c6208005001e0734109809d00bd03b611985f901da06c42c688ca81db0c6410e8077864e05dc17c401d84d2000c402886504fa00a413d828310420c5c00e80f5058a03940ad814f02b216dc03b846d119615b44ca85230e5a273445e84c501da2d041df855309d503b62438143073a103a03bc8c90a822dbc51988ca803b09f4410828304f600a413481d10416083c00e85b70b660a5c36080c700ee23242a08b6f119603b445e84e51006254a076c54103621e1a03bc0ed00ee232a076c2f312a61f9c40180d109ca1eb445e407786a600c44ca856d02e613dc39d8941139a22f427284e91326181c5a0840f08c10076018831706a6007403b88cb132a15b40b984f70e7625044e688bd01da2d041df855309d903b616080e502b62a6c243839d115501de584815b08d9007618b88c90a822dbc4658b0902b628ca001c865100a01dc2c28003117a157409d801d03de03b428f8521080103b62ae88910abe0e4c01982c316162492019c6c10ed600cc5e6401d83de00a413d831702b20b142db815b080211b442b4003900a161445e813b000601dc4108585117a14f407680c703de0a2c0d884270f7a26a416285b90d820074464821104ee0fe41f582f884ef213c19d8b4113fa1354109873104d200a43aa873f02b6053c243401d917a06c421387bd0b66182445e81b101da031c145801d112219a44654003900a161445e813b00ee208407680c7032a156c3de89a9050e16e414d86c1000600cc1fc801d11960844464866911210846216853d0c8a30145da89a5020e034438e87e7074218bc4ed401d818e22f429e8211119200743b88b6a8423182c21683d70bf20c541ce82770d721d5c0b485c4803b246c364860b018e22f4018853d0f822324042821117e62ed4129814504e6034400e455b832a20142c280771042109e07680c70632232c2f08047010e0bec45e853d0f8221fc1458211062a1ac435b86c911c62ba416c8ad109aa0bcc19f8345096e1f9a18ac28b112a0ab2122c4bf0a51084645e80c7051600c446587c110fe2324042821116d61e04258877101aa0314364891b0c72094c0a286468277201403b882101da04ec06342318d721adc47b88e3154104ee455828b0362071c318407780ee011c3de827d03de02ee162829b01373104193407b884e10aa03bc0ed03de09fc36082bf06320b0c03b813b0a0e09f40f4807b154602ec04d82130462263c2004231832a031c25582f1042322f44648be7010a133c32988d48137031c46585e100ee141c13e821101360c5420084bf0462091429582f105de23242ad87e702f61dbc4554315983615f209dc27d03de04ec15f8319062a2e4427f85010f7712fc2be47b78f4a036c4b147b58aa61534008469383c61a4c33a45a58d1e198a16dc11d02321b6216ac2d50b4a0b6a3d6c28b13d5152619f854915610e961d287ea8f571a1c1de47a7883e12223cec44b07d91e3e46089eb10491e0606388c917ce1d923b1c0db0c2d02164658629119101ee03d80850afa10023abc62d119501ce1e880728e9b0f2c07984048e8b12e4272410f8446087c36c40a7821e029c088460f8a8e183a39fc62f145103b60f78a10811f0ad412a80d111c21ae433980ed0222152c047830c8dbb06a406a89b48c9f1914390460f836216722f6c505097213f22d4c031140914d64b786ae883b2a0c46543a3873a1822052c0a515e22842044c56d11de0d540448bff09ed03d618b80f5058902361f18608803f246c36485d50c5214f40d3827115ba2c945ea83a30a6a066c1c384d5123e16a42d3808d13fe007c0a28ad90c9e1ca425b84390c1e10722b5c029064d12de08d811d0e2512865c884fa891b1abc3fe445982e605e40224429851200c44978c00872f0b1414c81f6872305a42b543698be2122200ec5db0a7a06c43b28b5b128a00741d783b70c9d02b61b48713096e02b2194c1a3059e09c412042fd81a20ca2120c9bd11d6280a0ffc6dd0c95070e1a983b30dd21c345ab8407081201441e584790c72191a0d9c03105160aa435888ed160207fc39784a1091a0bf4053c08f02dd001e0538a83000d05461a985b311de148c57a84f6801305441934007800e10a405381c307221fcc2e581b3014e145c2f685e90bd629ec004850509c2116412082f5072e1f541d580db147a1ae402d85af8dd22d5a22cc5e90bd629ec22c83e30ca21f521c8c2f1038706cc0e180090b5e1d1400184e30e7e0e443f9473f814e001c28b85ed00de06cc0ca85b305e61d5c06b828b059e0aac35b89e30d7219cc35888ed00b608140e8873f0e991d5e282828b00621f342b680db055a1ac40e788ef0eae074437d4745814e17b4037828b0366070c0ca85b3030e1d143f982f30f9a036c15686b1039e1d5e0be892516e61fba3a2c1b3030e001c05385170bda01bc14581950b661d1440782f30f9e036c15686b10d7223b433982cf0e9b1f3c06d805b02220394161880b14be1e5a3a2c2cf014e06cc2f6806f032a) (ReplayFast.packedGroup 6 0xecc407802b104618bc4ca8b7d16ae209440586e514ce1c7c0af8a2700d903b60be882080eb0b3c02d805f0766203c01588230c5e208403a873f0b2a14ac29c8565103a03b4375869f137a081c0ca81d10af607742b6880b133e2092076c82100b6017c1d989a106ce0cec1a980a18a0a1b6a03ac2cf00b6017c1d988210eba1d5434f86e513aa26f41b3881d032a0cec5ab80428057203c179802b0fda03b451d805f07221f3a015c8210142202c076881d00be07e435782f305ce1f3c40683b302d203441458075104a306428b846d055211c401586b90c121c8c2168490814303d405041258e061aec24c40f581a2017c0b4856881db208454187ed10420bcc3e7805f02fa02761d9805b085e129a02fc82101da05f4410809d07362064076805f0fda2b6c40e40ed904203b4411880f013a0e6c40c83c301ea0b9c40681250c120bcc21687cf01ae0a2c50a85cb059e30643f6850b00ea2072092c82101da208c407809d073620643268007103a0bcc03a87ce81eb14ac410809d073620641e180f5091e207207ac821013a203c076882305ce20341cd881907860d4c3b08a8301ea1fb4209805b05e6035c14582cf0f9e261c5a98a0914f2112407781670d621ae4477867311ee072c0ed86a481eb153438b40ed813a2084407839b103203b40be835301ea1fb402d8b7d1016170c1e188110f2a0b3c06b8b5301ca03bc07588cf101a0a2c28788f5142a12cc35b8447086a130432589e3180503d64108a8301db207429c80ed0fda20841cd88190786123c35740ed903a20841cd8adb103102ee1cd85c881470d4c5fd840709521a3c077866281430bcc3e7406d8632188c31285b30bde01b4286409d8b9a208201ac4550bd60f3c01a40939762159c239402b80561fb402f881d006220842958811101e0b9c179880d0f9e0a2c06880751832172c2e682a90d621ae435b81cf11de19cc471896f1316267440c81a1067e0e6c1a984a5143a0eea03ac0d10b9a265443a839b1031017e35788208057207429588111492017c01586b90d6e19cc4f188e3059e034403a819b00b60d144de8205049609d413c811080eb1adc47185d680bf1f3c179880e805700ac06382e7101d00ae52482cf1809007e24587710efa1ddc3558731003d00760318061000b0a441a74003900a00140f68865003a000c015831900be00bc5198075091217c40f6837b0a1a254a02fc805000a07b4022801d10ca00ac18c8009100a2194002802b063207b451940478632254c1b4862480572014001801d10ca00140f681d100be2324178802a806716e41e88c41058100ae0e881ed0066017c46488cb115620844ca88cb03da0e74017845905e60b9c17d82bd008e1f9c06380d10bc21eb401588bd000e182458683cf0b76135c26d821a80bf232c018805f05c6208431487c110fe0f5202fc8cb0062031c14580930fce034404e87710efa1aec47a82a308b2017a04ec8cb0c5228345b3837313da116443f88cb0c5215b43e0805f0dc21bec3a1873d0d9e1e1412981450db20edc02b8b568127232c314809300be1dc40ae885a80bf232c314891b00be0c9a04dcb8f091500ce0e880331192026c465808501ae1f0443f85d9013a1f9c177882106d615042b680d701ea057418183050eee1de437e86f71382111c05086d904e61642050c4b3010502762ea856d01ae00c43ce8ba10e76169c279409b8066232406b81ed063228cc193847102be024c22c87e7087a18bc1f6871d120500ce52983d703da00cc18c85e712a600bc17988030a1a0dc41bd846f12b900ce0f6803305f600bc465865114fd00ce465856d0516035c01881ed03a21f0443f8033008e021c17982f10fce208405081af033a1ca4366873d0df500ce46580a3005f00cc2c58326800b219400180051156071c01782bf008e026c17d83190622031c1788821010e0274050c28b11961f0443f82ad0d621ae417986c90fce0d3c031834300a218f204ec8050006007443280051156071c01782bf01360bec18c8311018e232c2b685e10516011c04380310f8221fc0ca8213013a02841788821035e028c17987e7069e1b3436586fd0f06186c2388487017610b42d38bd681770f0c34340a38eae0a8c3bf8a9281370c44063831905f62324465808501ea2a4c41087830f3a1f72017c005038e22ac4028865003a000c14d802f008e026a017c6c1050e028c42788bd032a19fa002c80510ca00740018005005e02ec15f409b81360b12051c29b0d821314427403382f20c9a017c8c9005e0c440638319119623243ab82a300be1e2c35d86cf0cba0c4406383191196011c04382fb11921f0443f8a7f0516034455d834e805f0c4406383191196178402382fb02f20bcc17887e710420344015821304321eb445e800709be0e8a015c39d119600c4050848708e20d4c2b6851a800b2014432801d00061f0443f8005104200ac17d804706320c4404388cb018e1754019802f02f2028c243847106a6049407781310d5a03b42b685710dae169c19940a38146028449b83dc805f208401784450fb900ce2168319119618a418880c712ae1dc448d805e805f031c465862b12ae1dc448d8a968057001441082bf0b721b040df8213005600bc01983f70822117c193413b86a6022461241258bb600c41a98409122a1e143148ad6800b))) (q (ReplayFast.packedGroup 6 0xae4357819108e212b44b544f3950600cc3f187d306e618bc15184ed851225620a6c1ab01d9030e061814c89cf0abc47a81a309bf0dcc429412581ae112c09283e489b72f1c41d42338466201a269c94f09310b7e2a3834101ae06c42698bc30b56169c16f8bb489a706c42a387030dfe1aec47184d3176906ce06b82cb0365123e06b84ad068206c42a386150b56123a152c8071072034c4e386f9039e2dcc357412183460e4205fc5cf053e02fc09082a489af151c01c41d783be075c3f744c381a2292a25ec8d10e4112ee06d8228872f03442b4430996120b1418485b30c310c2618c839684c7003c14d830882b72b6c3f7406d8c6a129a023c06d04c6056c02343c787ae055c17a40cb878e032c1ef44b3932e276a119cb7d107104ee2de813a845b08cc11643178466311203bc23300ed055e119815680570c5c015433384660cca24fc2330f1d125e2cd802a841b08cc106449589ce00aa1cac233072906e60dc802a831708cc0c544938a9e00aa0c9c1930055121e25d802a845f08cc117427f84fe00aa237c4bd005511b61198a98845708ac015446b8466158217ac2f5005509f613e802a88c7155c015445f8ab200aa17cc23305f110be2aa802a838b071401542e985d200aa1b8c05515f10a5638a837084cf099c28641938986064a114c5db08960f9438186fd0d761ddc1148a1e82370bec4d340b3852a046c06183cb01661c3c203427b81a20b2c3d742298452132449c42298dfa1ddc37c81a1036a00c42ed828b127208a4299854504f502462c7868f0db21d2c0488b570ae90fb621f847707d905260a5814885e30bc42178463005510be1788901005505664798158884f179c236831912a6100e27c8c14875b0eb42a443c18782100a20cc27111f5103e29e887088030a4411443d5882e11b20c1c4ad03050d9625188e50391060e4b783d50e59047603886d90d4210cc08e85e5026619ec33e86c911ae2db41578183044d093e2cb824f0b1d07661b281d906bd0fee0be886087ef150455e41bd837a00aa1facb1d18090fbe25280d117b109ce0d382710c5a0ecc13943ed89261e921f5c28b170907060e0802a822b04542e543bd89660ef21b8c02f06e2188a11bc479027e125204bc097046d0f9e2208b0687bb0a44180898287b7150412f43d98a5e07fa1eac5c306a6073c477879f17350efe0b48b290415098e18c806d0c3a056c244837b0a1a098c1d4894a82b70c6403f815b072f0e5c58443bb8d662d2a1d3c3530dd204a42e18b7901e2077c0f081c28727170c1a981cb0c6e11cc17643798a721cfa171c02b05c6031a1b9c2e300550dc622d802885df14f4175c2eb0055033e3168b22804b14e42ed81f9095a0dc432487710ef223bc48d86f7004a15b42de861313fe2a741828098804b176c5d48539095a19243bb8731099a1dc4018828b034208a41a088af0ae61f2429c86490eee1cc425684cd175200941d98b210ace033a12fc2ef005508b6510822d04be13f21b8c4ad06e218a44fb4371846612b429c85db135e1cc44718031051606c43d687770b5a2ea4300862f07b60da62b988ae80d7142438040338fce1f8c14580330fd20da43f587e30fce1abc03582f1071200aa1b5c53d06b50da601987e90d5e0a2c2f08369095a00c44f7873b0d060f0c11f43698d5e0ecc3a9835b85e200aa019c2d10bf20be413e835b00661f4435785db0a720a2c018878d095a0da41b5862f11aa2ea43b88777034206d447782290e620d4c0e580ce86d715cc24c87de86d3176c29c828b00621ac435b88d70452238c3bb84cd11aa180431783d9047f15cc3ef40338fd614e41458a670066235c3bb88d50c5e127c22c40338fd61abc03684ad00d6259418c82a9047e0304019849f06a611641d98ab10f4e2da21adc2330a720a2c018878d03f2122c31483478ee21de4364891b0dee05144ff80990ada1aba199c9af11810c5e17182f110a107fe19581ff068d0c5602b8365012e044a181c1cf079208a420c84a885db0d4c2548409079203bc36c42bd95f60e8a141c497082a125213dc3c7078a1c4a0f4c6bb12822e220abc15705e621720abc2f302ae11ac13d8b87172e21944df886903d20a8c621839b07f509ee2358b8704f6037c1e883f510ca26fc1cd82a310d109ee015827b0e8e07a45cb427b86760d2c430827b0e5a23bc1418031172e053c0f788650ada0e9a141c34b10c22d8c43289bf0a1227bc434427b8a7a08420abc02b02ae15cc179886482af0bcc176883d10ca055c430817d06a60ca454187f284f31abc3f9427783a216a2139c53d04af21b44de425388220fea10cc003106d08460d884d482a717840a9420b888a19ba04cc5910132163a103c3430e25078e0038378839b301c60241bf8a26128204cc0990d5905e63de8a6d057d05661b989ed06b62d9c325414f83a229ac0f7413189e213d412b81e280eb26cc293828d121d017e25f83e6805704c440e805f0056208c29c882100ea1fb440786af095a0ecc1a98ab1067e0d1431787611762159c4ca8c1910221e5461889130f9e192c172859d0eea20340d083570bb60cbc07583ee8263208403a8a830fd901d603a82cf00be00ac411862f06c2207207ac6ef018a197c28140ed8a7218bc468894111e626ec0cd85d715a217ec17b407581da01d4134805b00be) (q (ReplayFast.packedGroup 6 0x2f2a0acc8870f9207440c084ff0a0218cc25c84bf0d1a23042be81ab048e07920abc00b01e202141d98031110e1f241a983a716f20ed436287410ef61ae439a81df03c2072c0ab88cd0c5e244c47089b301aa18e426c87130dea052422085a310f1055e00582b109b6107419982f5186600ca042c015115e15cc465405984be00ca00ac015006621a40c188cb01ae002c24c80591506230429c83410461016600584990d6e238c4f186b911ee0054019886901ae0f5c404805903fa230202cc8091196002c158879703ba0ce412f401590d2035c1eb88cb00160ac402c88c1083a2024042844b09321ae435b88d70f2e23dc4f1877703ba303c5c085890029021604588cc80b3035c02c86b90d6e235c471877711ee035c0ab88cd03fa02120abc539066d0216404886911960dac29a405991c2002a012c1570065002e4348159119a021431783b30016009435c88d70e461ddc0e6400b810a016440488cb02b22334457800b118210342e84025919620ec02c8809004a07bc284802d172213fc3dd86b4804b0f5c10a821b010a016440483b302b223343178031004a0d4c4898b570162012c0848051020608a401982e503ce214c3b88a1f042e00da114c773186214fc1ec421b810a0ecc0ac88cd0c5e1b8c37288f30e3e07360f3820b006500964658159119a021402c88090c5e142c37688c10ee600940e64215810a016440483b311960564466862f043a00cc17281e710a61ddc3bc8c050dca1bdc0ca8215004a23041ed850b0b2e09a410d804b16ad08560ac88cd010a016441d88090c5e232c0f78351042a2e4412e421d8416130c38e41e784be056446680850c5e05744c281cd90a60646172803282b326b401980d113720644460883b00b2000c40486af0f5a05620c8c0590321021602c80850323107440440859182021402c8809107621a400182f30ae61abc01986bd115d05660ac8868810b02144654177874200ca042c8cd00b220240428a830ae6230445786af0a72035c5dc408580b2202441d88870f9202144298177119a000c541857317d6230445786af0682123c06b825f045200ca0bbc8cb00b2202443482f3006603441ad808510a60a2c541849f0d5d021604282e710d1021643488cd00b220240428a8306e615cc46082df115d016602c88cb032205dc0e688cd17d6097c0198573115e036c22584df059e0dda0e6c177137106460bb862f137223320bbc17705fa00cc434862f03070bcc466417785fa00cc0bb88af01ae21a413882cf034619642734177878e15cc042415985ce214a03cc28b0bb60fda038c8f3008d0166465886900e200cc4d688cd059e01642e6839b04be22bc1388ac280b301c40198bb3059e0d84460807902fa05dc44387c9051623543be87770ef21dec35d86350dca1bdc39189b309ce30140c180d5033218fc36f873f0766016c136805902b205940bf4177910e1f242a0853f0a5e0dcc03781770862192c1d9805b030616bc35c4183859e07320acc77d0eee1aec372815882ef0a2c167807906c2221c3e48957185e1df43bb80d5018a1aec3728c05033218fc36f83b300b6056657f8366826b09c42a0873e80e301c4466886901170bf41ad4071919601c4222844b06d101c60ac88cb0a5e14fc2a088870f9221a41b9806f0516176c4ab87710efa034436486bb0d02287c0d48199096e2db416c8133026a094409f808b061e01c436941599196180c3be86bb01a221a41678c2f18120dcc037413b8896036c1b640f991a2056207ac2710346167a06ec1770065033660b8850806700cc3f3409584da079a02cc64717a602541ff80588173060438940a597f6113c1c082b2808f03345c9856316ce03743254033808e00cc1d280b8806700cc11f40478172011c09d87d4808f02e402387d4806702943f480330f9a1f541ad827103460b9c562806e817305f43f180b90fbe00cc56d87cc817305f43f180a50fd200cc3e68573059e02e43f5827306b61f5205cc17d0fc600cc3b480b9014a1fa42e584270fa900ee314803a814b00cc3e680f50fc61da43ea8183059e08d405280f9043a064427c85ca81f300cc3e680f50fc61da4167853900de30141b086b70c5e238c2b984d506821f7a052c03101f212b4396873711de1aec0528c0500dd08d607a87e300661da405cc7d100661f3416787d70f1a016c56d87df0ae603c405c8428830700cc3e687eb0c5203d43f1816f859e0d8207ac7d502fa03d409d804780661f3402387c6827700cc3e6805b059e00c42b987df0f8e035c1a98b530632039418440f582fa1fac31480f50b9a00cc3e6805b0ada0b3c01887d70f1a0e6c3ef87c701ae0d4c59f808916a604ec335869501de0d0c4db872504da05ba07ac3a502f902e605c89bb0dba016c07a86710de21bbc0bcc0f114d103d605c86dd137607541d9803100b6278c37388e313aa0d9c5688275067e1bbc197823481730ecc02d86b90d6e19cc37489e30de20d9c60089d5068a09d407a40338faa1abc54187e300661f4c05c837302f214f42b987df12de1cb447789ee82f32a0c3f180b900661f4c3f585f306260a542b987df06e614f40c140b9950600cc3e980b905ce1fa205cca8300661f4c3f1853905721f443578311052e02e43f5817912562d7a05cc19104c202e215cca830fc600cc3e984f30fd6) (ReplayFast.packedGroup 6 0xaaa042c7a10c821b7c006885d07360d4c3c983b3006a219c31788550e821dec3ad8735039602140c081d908e624f2010c00d10ba0e6c4ca83530f260ecc01a88670c5e21543d08829172e2df40788b79074e0ed40ef81e10d8a1d043bd875b0d721cd40e580850ece03f4186865b02ba1a2c01040fd8ece05243598236810b12b429c8379154e17ec19f839308e61b640e781650e362d2a01ac00d10ba00d403680850b95028e02d81ab0c5a03440b484a713b212cc33686430886250438f8ad1079a2d2a042c17d10c2003442e85090fe62e1c0d580a301fa154422f8455079e22041cd8391010903f6006885d02fa218428487f303562e1c018803501fa0e6c1ce83a3057a16c42e9895107e61ac435b833b071e246c4f188e308f626f42eb84710b12160c30840fd8a121fcc07e82b102fa21845c3803505d620f409e80d1010904f62f0828b0c5a016c0d5803105561ac435c86b7123619cc37489e3028e27fc08882d3140608141fe83850962277208ec169096503f6414800d10ba15cc2848b870fe605f443080350c5a06b413982eb107901b64ca8572806b03f43f9800d10ba016c01a85cd073605f41d9835316ae0ca4375806d010900d6006885d01fa2e1c3f9851710c206ac051808507220e8c1cd80350aa103f62e585090a16218408e82b101f90476284850b10c212b42e6800d10ba0e6c28b88550f4220a45cb811d074e0bec362849c823b0c4c614831081fb03f409e87f3023a173207ec00d10ba04f43f98031095a2e5c2b982a30a2e0d4c0b881cf11de1a2427881d10aca0c64188847105720bcc1768409107a011407280fd0f5a09fc5ca82c282e305c4006885d0ae60ecc35886e10e5a2d5c4c5810905de287c41e4171801a217409e857306a60ecc1658031095a21543d081b1036a068404282eb107a02cc319868d02621cec3a088ef0dd21c343a880b116ae04a450e84cb05ee040c2f185670cce070c1248592823b0d4c3c981f9095a21543d0811d036206d40d0808505d6034441e828b01660aa431986b10d1a23bc098411d801a21741a9839b0f2612b442a87a102e20214175895101a205a4539883d0d62015c14588ef0c2a281c27881cb067e03bc2b7811c82e327340128be0827b07e45c381ab095a21543d0813d0766016c1a98b5715660904370833f04ea073c4778392827b07e45c381ab095a04f44e687370d76254209ec00d10ba0e741cd813d0aa218242d887f0827b003442e8455079e1fc204bc1f50cd500361998861063e1fcc0068b8701ae028c1e180968147068c0c5869b12a1025e00382eb085e20f45bf8608801b0034414831f0fe62df419b407188e21594184400d90ce0cdc18f87f306462e1c02d817100e2025c39d87070dc6219c314803110aa0f0c1a98b570396161c1d780a30019025e06b831f170e23440a088f5043620f2038c31f0fe62e1c43388550f4201c4191831f0fe6035c5c38867066e00c442a87a10e761c1c33686e3136e04f419c8447086a0d4c5cd81cb03b6025c52885a486730c7c5c38a1310cd0c8e4338337063e1fcc31783b310ce10f401888550f420f0c4ca835310f21664238833d067223cc2ff89570ba60c8c41e433986a61cec37181cb03b61c4209ec05b027a26da19bc3fb06670c7c56d87f286470ae4189432184de0c4a18fca8310c2035c133c5810d5d093618c8267062505c60c58b870346251a048c24f012102b654580ac824f18b41264123824e048a019c17100650386070803282eb05d401940df81be00ca18ec46900650c6e305857c8017189c00543198c3e002a189c62300150c46310800a86131894005430788b6002a181c51100150be618e800a85eb0c6c00542f38642002a176c32300150ba62bb800a85cb0c4c00542db8632002a15cc31f00150ace2f8800a852b17bc005426f8be6002a01ec03d05d9028e2e180a282a3170c0a840898b7e0222053cab9014d0086144802084c3170c181425f85622b9a0f3c62903cd00de2e18036817f0f4405f425d85960fba059c0eb01650956145826e84a30a2c1c44247859630ca122c5c315d508fe31783e68283036c0a040838a62020a11ac94910b9085e2fa8216842b0b3c10a42318b8e1d32038c8d100e108ae20b800a8453219406d80030346031c50f86b911ee002c110864d07aa185c4e088bd085a2c343044221824e0be2055c91b0d920a2c01880ab11e9086e1748032842f08ac122402581a2035c012421581a230220fec837159a23820f3c5d503460fda0c6c18d0a51043e11e823b00ca043a0f2c2970bed077622b8032839b12d44fc41b796ea20ba0c1c22104461c4a069c0d3151d05ae16b82d9043e0b6a006c0d70786003450a4163966e201a0acc13510cd00de1a9803682af10f45e540cf8362135a042c2f5006501ae1798032808f1ac43b88046802b11dc2b6862d0f4a0fb40b586f90dfa058c48d871f019e26341d883070bb9002e00582cb002a22bc0428b9102ae01ac466800b01e20f1c019816901a2152a035c00b01e2221c3e4862f02b223844d980d500d5056607883b305121ac435c88d711da19cc39187770b521cbc5348b67165a060412a82370db101ae465862f06a2002c14488870f920a9c0ca81590b521afc4798b67030206dc4e78357171a230440484b9090e01aa0c0c53f0882)))) (q (q (ReplayFast.packedGroup 6 0x212c2f0883300d60a2c06d837f006221dc3dc85cb02720f8c1ad860907860bf43af856d06a6054405986b10df20ab44e0819d035e10dc38985fd0f5504e615183ea809b005423285170c120f8c45e83d71661007600a846500d60b9c425801d0a2e18241f188bd05162e141588a310d5e0934238835312a900761ad82e710960c042f0806b0516036c1bf88770f720b2c52c86b10d721b244c182d9003a2ba411184b702d606bc0268c26802b21dc3dc806b027204f441981470292229c45e814d14620054357414d85122e120a4c5eb16b1051e0358b65114e04f44198289027217ac1ad88bd0c12107c12686af146e1eda09ec5eb027a024c20f8608827b04e42f5806b0c12115432888a6827317ac2298608823f08ac049410b8dee04d2082c3b304ad03fe15c82c081fb08bc15f40ef85b60c42076c307005103ae25c874508d60c0c25040bf85b60c9a05cc8d70e6204e2058c2e50625028617c82f50089024e16d8312810b0acc14a897480bf22ac1f580c68017002c43240438356193a01ac35306c5008e295854103821392010c1dd127d003e2b2856d001b09bc15c831080171734006885d006a0e6c5c8800b0d5e1fcc1d988670c5e0b3c01085db04aa218428284b90172024c27d87470aca003c59083f10a560282010c035001a217400580210d5e1fcc0728867107a008c295853910c202e404980a10e8e0fc405f4023801a2174005883d006a0e6c35787f30766219c317804308da008c393820b0435008e01a8867001a21741cd862f0016008407888290d5e1fcc1d987a110aa039407780eb107a017c0218275010a163c2b28647171a0b3c02d869f040a008c0e887830bda03b443040858ea2246c0114043801a217401a839b00161abc3f9805b0766219c31789cb00861cfa02fc00d10ba00d41cd800b0d5e1fcc02d83b310ce18bc13680b11396010e3ae833b0d3e0212011c30b134e0ae45374021801609e4021800d10ba016c01a88670042218429c839b076618bc42a87a1059e09540d583b9107a03b433686970dc60444089820506ce008c062816503a21bbc51788288087003442e805b006a219c01088610a720e6c1d987a107a2010c02f83f906760d9c0a686e280bf003442e83d100b60084430800b07360ecc01a88670c5e0b3c12a83bf107a0c740ee829f00be29ea021c00d10ba0e6c01a88670ee6037a010c00b001a217401087f30172024c3a3800f07e2062402140b9801a21745c8800b0a0a12e427f84fb006a219c1cd862f0706063c0c38829172e0a7402184e50b6a20f41a4851f0b7606b41598a7a8127002c006885d073600d41a58043038a056434c818a801f002c282800d10ba2e4425c84fb09fe099401a800f07a2168414d85bb0a4a0c6c15988a514f602842318093014102c600580b110c21414006885d172212e427d856507360ecc01a88670c5e093c2ca878904da1fca058c00d10ba0e6c1d9803510ce18bc29c824e81270fe428f8394810b016c00582cf13aa082443081950085008600586ae803723b40e78b768017003442e839b076600d4433862f0f260d4c00d800b0ade02c41aa813c8037006c006885d07360ecc081814916ad002e05c800d10ba0e6c01a88670c5e1e4c1a980fb00420ac44ca83b310aa021437086e50d92073c47785230e3e101c2048a1d0396159410585ab0b460f2c238863b001619dc368883d023e0c3c16c40858172003442e839b006a219c317879306a603ec1d988550f4204a432080850dbe1c340e181d9081212d429c809281f703bc08240b98036003442e83530f260e6c1d9803510ce18bc07d8b570172040c08240fb801a21741cd8035028e219a05cc01b001a21741a9839b076600d4433862f02522d5c081810b010a1c8c0bf401b801a21741a9879307360ecc01a88670c5e21543d080fd01de03ac00d80b9029204a45ab86410c8e014407f80fb0dbe18e40ec817f0e361c9c47786bb051a073415541498036003442e80ef00420ac41a9879307360ecc01a88670c5e21543d086e10dca073c4778755143a072c0a4856509e2163c27b8595096a14fc26086928293003442e839b076600d4433862f0dca1c7c105879306a61b8447781cb039e287437188f30d92006c07580ef00420ac44ca88550f42051c36c867500ae05b433c86a30daa271408f830f08e2002c41e85db05aa0b64149815d044d051e37188f30301002e13782b9001502e60758353076612b429c8ab117620cfc1a28567028e1b8437181cf11de250450e84f501722e620a3c353076604a45ab847301fe1c2401e401b801a21741a9879307360ecc01a88670c5e15bc0588519003502c62b786e10dca23bc3aa84f70496165200dc861001a21741a9879307360ecc01a88670c5e02c45ab8a030676006c07f87f3028e1d443ad81cf11de1c8c50e81cb02fe07fa0a3c5df049e14ac0dc40fd801a21741a9879307360ecc01a88670c5e041407e856f06aa1b8409ec7510162280c2ef824f06761fcc295853903722182082c16508f20eea07ec00d10ba0e6c1a983b50f260ecc01a88670c5e21543d086410dbe0214374870d0e46070c5ab8407081216ac2d180fd0e7623bc4798751047e076423985390ace163a07ec00d10ba0d4c3c9803510ce0e6c31788550f42072c0e6847302fe08fc082877d0d76) (q (ReplayFast.packedGroup 6 0x1ddc11d823d0c02088c1c5844f082a0592096c04303f20024005808f00fe000c10c82fb05ca031c04a8059159a052424e409581e209ea03fc09505b601fc04986af06120c9c14a84ee812b14e42b9809506120c4c2e982950d5e13bc193815f01ba05ec1cb882e812b0b9406385db012a14e42b98b9f029a05ec02c4095827a04ea047c04300160c1c014808f00fe02fa047c04300160c1c0148095011e0c9c22e85cd1599023e0058043012a04b40ac80090016010c238808f03921ac435b81cf11c6059600481b10a8e07e410c85c701e210142d384ce811f07e410c85c701e21f04063828911fe1ac4476872f0576023c0c841598012002c0218095025a07e410c87c110fe11c402c80d104be091c35886b90d6e073c33988e306e6031c0a8c5c701e2286c11884050812015c1ac85a705fe0d5c268412d860e15ac22e85cc812b00240968095159a05362b982df173d025600582e5018e04b4004804303f204f410c809502931afc46881c8827b0b94063857306ca20bc04a81b10f52277a096c00b05ca031c2ed8009025a016456682cb0ae620bc29c817a825b002c17280c705f6010c0fc80090276086404a82910d7e14e4096413b85ca031c2ed82fb0ae614e402c8827025a05ec35f872f105d04b62ed88d10d9623cc47a82d90c0204b402c410185320b02067c53d034e02e447386cd0d4e0b5c07a822302d5030e14a83030621025617d82e513021cba021c0c3119204040218be7100a25fc5e780d1055e1adc471800916762014004887f12fe2f3c0688a39055e10e422686b713c6238c0cd8ad10d1e1a3402d89bd012a0812021c101018623240048539100a25fc40280090e421adc4718b3b0d6223b45ef84cf15a2010c0cd84ab0872201416487c10012144c5c882f709fe03cc13b40c38ae6030c4508806818704ec08080090186033c3fe40c38186085209dc1010016002409d8807115a06ac06d841b005504ee0058009027a06ac16780d1055e030e35c86b70ce6238c16781ab0a7204ec5ef8a3915a2066c21c87b100b6030c17b413b835614e409d413d8ffa1db409e40b184de02c209ec0db08960dcc06385db023724e43bb86fd0e620df2080c0fd0012040440288c9179e046a080c57301fa0024080880705be1ff2080c0fd00120b3c08088ad023709c402d847e82032b6c00440ff8322031a07ec0590015039601880d70e9e06ca036c49d14fa1afc25e87fc80731c3c0f48706803b06c43b1400d84de003415c80fd05c1005618185288013002445f801d002a1114036886102d21dcc4ed85410e3a23cc4ab80388107057c0bf403986e6212a00ac8bd003a034400488bf002a175431485731746229a00ac01d001200e400a886100fe02fc13e802904420c1c137809280ff0b6c0b9845903da0ea44a640458df22cac2388093061215940a84015906622f400e8009117e1ee42b988a70896005201cc8bd10020b3c00e8573114e002445f8045146e150401c404590c215cc45383c3003a036c00488bf08960dcc4c3884a8067112c509401d808a0074151801d0066020a00ec083001222fc00e807f0baa218406e88bd0d5e150408086290ee22dbc48d826913ce274a03fc083029201fa041c045059e2002022c083027a07e4022807f001222fc00e88bd0a8204043b8877912361bdc5af875f1722046c3f24083808a007445e886102021df42b986bb114e0644577884a808b0534041803390c201fc16d806d003a002445f8541076603940ba803303e6011407b81ed04b1039600488bf064e0644134884b0bb61ce201bc297057203fc15f80e503a200da041c01d146e20040a6806d001222fc2a08082829b01fc09e814990c2051e06e82db064e00a41838313061216cc14a84ef0f7904f6430801d146e20040c882710de6212a080c009025622fa03fc833059620cc00488bf003a00c443b87b900fe01b445e81010d5e04e607883a716f20d4c3a0877b03c2244c07d81cb076a060436c4101801222fc0368541100228dc041c271020901fe03f8573117901fe45388610f7206440d9884a80db002431788be803b0164430400990c2007400488bd0d5e0d6c18b806d0c0a020c4198995012603bc244807f1005020e173884b051601b4035816901a20b2c61c406d86b6007445e86af001214ac01888770f7200941a98573114e134c1e1883305ce1734425806b0c0a0a2c059806d0bc2022415681af033a18fc069847d00ca19d42fe80830b5901962248065067a2b7c1d786fd0719034e1e18b2b078210dc22485fc81130d4c01880b307861ac435c88d713ba23dc1de84b501a624ec56f820680db024c16d845d060e15aa026c2e50621005606b8014803b2004167835b146e09c44de8025158d00560fd89c0801322f4173884b051600542f48609085a01ac1ad803110ee1ee40688009114e0bf440086af0786134c4e083531656285441986f90e0611c436481cf0d761a040498a2b055a022408081af0c1a04dc030834e801322f4173884b051600542f48609085a01ac1d1816901a20d6c2f4837b05fa0ecc40086af132a172c0048a07059620cc07780930aca11c4291871b0921002607280f110660b6c04982c50912083c0044015802a1194035801d114e119c304835b0a2e22f417e880100da1aba00ec01508ca007402688bd05ce) (ReplayFast.packedGroup 6 0x741b980c70002002446488390d5e0c0449880cc80cf007400080090a7218a4005804b0062019c566837300de209c35788d50ada026c5f487710ef200fc12586c912361bdc0a280988033037c00c406780960074000800909161df435d8373003a209c154804f81a20162025c5730005010e00e80fc80730d6c403401f80960076000800b0072010c00e8009009e18a42ea8271034e14f44fb80670662262456e89990ae61ddc34b87310422128c1ae87b1105e080c00f81d11131019e164860e809f00e40218573003a228400e82fd00fd010e00e8009000218b40d3853d0766103c3aa82a3017100ee4ca8000803b00e40008009003a1754314803b0ae606c45d4804f091900ee00e80010c520024151860e803b007401d8573007100ee01c8001001200ec40383b30ea61aba01dc001001600e400481b1006214f41d987530d5e1fd43c882a301721c7c3aa8785024e01aa00ec03900120074456880709461abc39688ef0075007601c800900fe034402186af003a1ff2021c00900161eb4529403b800227bc004403980720004004804304e200ec0fc862913ee12042558565037d010e01c82190006010a01cc00b119201ac01c81f9021900e646480010016002429e8219000617040d8828900d62b3406882a700721ae435b867311c6135426785a701e2286c1ac8406809f06c41404043800218a40048acd09d900a62f08400801b060c1ee4001801a0004014802b9862002200cc0e10e91003e25f830309f90006004800f0002002c014801903560e440064019919200c444187c500b2201c0b480d10d5e12b41a983b30ad220e416d802b051602cc00c804f0866110c03387430e761d0435d89410dd2287c5e28b57025206841ab804302061c4c0e185e30ace0894333406785b60d4c256868909e207442b28a5701dd013e1458353095a03440b48031009e06d40d083570c66195c34681310e861cec3a086811282010c3748137099a04a4034404f895a00c415686b10d721adc477872311c613c44ed857f131500665038bed0551003e005800106b5003600580590003003400081210051003600580ff001200a4007800100fe14f4138800d04e214f40fc81b100620b3c0e480b90d621adc35388ed13c6238c0cd823d04760e1c0b18425009e0dc410f801900ce2c04569400d8c5e176c1d98738800300240d8802901da021c00088070a7a11144c2877d02d2034435d868117a2091c1568133018e1fbc1438117001900060768087001e1abc00481b1001e00a443f87c1119208642a38289130a18bc3be87770ef21aec39886f7055a0364064806d07662b44267826b0b1e12c4000408781da00240d8800b0052021c3c888070a7a18bc0c880c7019e01e43b287770ef61cc439180c5020e035426783b302fe0a0c2574087801e1abc07680090362002c4648547010e235c3bb810911aa03fa084c8c90c5e00a2076c0090362003c00580290a2e01fc07686af0b9609743f782db01de100c04940ed843201fc00481b104ba00a2026c3bd0e7a072a013c29105fe0ada007c00b005200240078027139a065c39b87310d3e1d541678251084a031c0e8826f009a28442b288390c5e1062007c009001600a4007853d139a1cc43bb8027100e261406780fe801f00240d88031001600a401380ed139a1cb439b873111de1aec3bb898501a21eb415780c7169a2844007814e81db273439a86e90322031c12887ad02120ecc5ab40cf8c5e2352043c21900062b344ef40278052002403f89cd0e6a1ba41968031095a1cb44778a9d0e6e1aec0e781b1004a009c1a982ad03960eb450e828d051e1c4a03fc06b001501b639988c8808714b429d84c90e560cbc2f28682805f0c0c10b40298016010c28b806b06b60b9c063802908b20c940438bbd001100a601780430a2e002c0368029064d01b6005804300da145c017807f0ae601ac17d8acd159620da036c00b0086145c017807f00da002203fc09301da02fa036c06b01a20b9c063835b0f5a1abc5668365115500be00580430a2e01fc049830701de01b400482e700d6031c1ad81b1051603443fd81d104ca00bc13480cf100a2f3c52240cf951a172a043c2e9062101fe03680090086002c173806b018e0d6c28b8a3f00fe021c2e6812c810f0e6c086407f8016010c51f80090a2e01b41ad831300fe04ea036c00b0142021c16d82fb00860b9c035835b00da20145f880ce80db002c16d82fb001215cc036813b82b620ba067c009018e201443f87c1104e033a096c87f0f8220dc07880d103921ebc35886b90d6e073c33988e3062611c40a8402980520c1c189410d85fa2012047c229115501fe005804300620b9c413800900d6031c0e486b111da266c35b88e30d7219cc0e781b101a2145c1158471177a030c4be83e30c1214ac59c81510e5d012e1ad800a808700240058043009623242b988ad00fe051c35e86ae80ff23242b988ad03f220e415288c90ae622b43e281910366031a025c04303f2002c004808f00fe0864096813b01e20c240fc807f00060864566828901a2091c19086b10d6e088447688e304fa16a419381d102be116408682e9009628b4109413b825a010c0fc80090016023c03f8003043221fc06e8191064e031c134827d0bb60a442a38acd036223fc35886b711ae03940e786a911c6))) (q (q (ReplayFast.packedGroup 6 0x7e0038001020e044c07e82e70056028400f80cd00f625f4229822b00ba01f41e98bf9022d00ae0038313018608ac4be401f80da026200ac1d503320802009c01500262b34000805e803b01ac432401390ca01ac009401187ba2ba41118010802b0dd4009c86511922b343178001115610f441b801300b2036c23a4013800222ac009877d0d762f6a009c54102ad0046043864a800b08ac2288484800303ac00080050266002c00f835a800b00044648865000a0ac410c82cf03f20434007c0670d2e234400a40058022000443282db056208641678107000a00e409680c3024e25d405c86c10816028c01d805b002616ec1fc8049032a09bc06080b5018e287c36182c6800b00041588219059e219400881070c5e0014295812d0056031c46a877d0d76013c47a40058c5e0ac410c82cf020e049c360805b0766004c2dd85d3010a001405181950722003a009c3cf00e6028c0f881210326004a008c87f00020ac40088133043221945e7835b004a0b32008c00111920044158821900330b3c2a0862916e2019a00ac9a301fd004600082b10432016c46488650c520b3c3e0803106e6031c02c80d101f223d433686970f06235c3bb802c801f006400783f901be0cec063836713ea3012007c42d08420c741fa89750bea031a002c3b3056208643e08031020e00ec19d83670dc21bac37186bb11e608fc1b980c70516301447a8b67165a06a40cc80ac800321fc0008107000a2324003886506b601ac086811300fe0054008801d022e026c11580e7001d0076002800111922194083811300fe005408b80110136039c00e82a103d6046c04f401d88aa02dc208893e8023001c08980fd06b6041c084810305ce046c1168010802b041c089807f079e01cc04d8102801f0c4c3ac8155001d0046003810716ca0054008400580ea007441b87c110ca01ac1738acd004a031c18080f1093a24a444286bf02ce01443658004803f0434035401d86b62192000c5f9000200740ca8031159a20dc4ef828901e21ac435b88ed13c60aec0e880ed1386201200ec001025e20dc5668865100a016402d80d1048e243450d4001906e00045668075003e00744028a350043068c142401f90ca03c45668059003e091c068887d10090076089801c803f041c089807f019e0acc1e7801f08a208ac073831308560be4007c0bd0245000641b886505122b3403a8001032a003c06082ab0d72235c3398777004200bc4c28018805f01b406b4021825e048440284a70031003e007819505122b3408380d702360f44317807907ee031c2e98ad4801f065409788050c5e0e440ca8acd004204b4007804b04a610b418e83f512ea00bc06340018002015406bc805146a042c35b4055820e044c02a84a0800318bc5668001100a0164068844502390006083811300021dcc02c400f8262048409781070f360cd406b804301720a54181818d001d0086208802080eb04dc00540558226041c08480750a3e015423540cf80ea033c05c413780462322033c1a31385008e03388370046091c46b87770255008e5668067106e0a24314854113121dc401180fe81db2e440764067906e016412386b100ce0b8a011c301150100060118000826716140004131838a0002097c1c1000104b624d8000801300240ec4129892a0002093c497000104860de8000823f1ed4000411b898a000208bc1e30001001e0038000815b002405641138a0e0002084c6910001041e25c8000820715e400040fd88460002076c3e9000103ae0be800081c31e8c00040df944a000206bc4930001017602e8000819f121c00040cd8caa0002064c4dd000102e64528000814711bc000409b961a000204cc34d0001025e5418000810f0024332407f9326000203dc54d000101d6274800080db06ec00040698aa6000202ac3490001012e27080008087138c000403b89d6000201cc2b3023d00b64ff895711aa27b4226852f00d21a3c09780550d0a044a015c3cf03c9007e159822b08a20f3c03d401d800212e4274834901d500262638001803a002c1ad8001110601d4043802a80030074005835b0012000400f802b0356010c02582cf122e1f14051402b805600ec025402b8002002c001801d005a00e4021802b0095007e000804b001201fc04b82a30c5a007c41c83610012010c0258001141a01b448b409780fe0004025862d008611dc25280f1012d01fe00080430096002403f87990546028c41b86af0fdd01fe03f80c70002012c31682cb035901d64158289001200c400083310656220c564872d154d01b604d8be90efa06d412586bb00e900b60f78509005a2e4427f8501097e0c6a02ac68d0cb6015413a8b0280970074025806d013208d4456409980da012c00e88ab0062000400587b1186e18a404387fd06e6211c145834711a9021e000862902de0022036c00b003a002403680870132035c13382cf0071026600e8001001600242ea853900b2036c225811a810f002c00e83990f8221fc004804300fe031c1a084ba80ff00741b9800a80db00740058059003a002c1b980c713920022025c04b001501a65798acf0db1012e004804b00d207e4000862906c215cc5e74069803a15cc1cc406791da0c0424e404b80ce1fcc033801d06b6201c02587ef00b20024000824711f2122a033c01d00ce002c025835b169a) (ReplayFast.packedGroup 6 0xb3c058806f104e23d450486b902be1ba40a183ab16ad003e00080310fde0d4c12380f100350026004800d013a0002004c00100060044009800f001a025c01888070f221fd4003835b07660d4c04980ef08e215944aa82e70a3a01bc35d816901a202cc00f8a1f033a18fc36f80150dc21c6c00484430921005600081cf11de2d0a009c0010026003c0068003012e022c1194013801a000c04b87ef147e05a40688c1c801f000c006862f088a05a43b989db0a821c741b988f3141e01ba006c0010006025c02c800f00d60374009800d0465004e0008003001e037402c8011012e0b6c05f820d0ff6096c13181f701ee0402006c0010a8200c400981a3001a20ac1a982cf00ce1a5434b869d039e23bc4688b2f0dd2072c38280a48027000401887ef147e0d4c07884d30ffa0e6c0bb8461090a0eac23884090e1e1c2c35d86e711c222741af400f8026016400a82cf001d005600180971581004e001862f00b20644037815d0ef21bdc09a8001000618bc02c80110026025c0c8806f02ba1dec39187790dee1ddc37280310516176c3b88a8b05b615043c883b30e7e0d4c13480fb1226013419380830121004e001862f00b2025c2a08031002609c40d18a3f0209004e00087910fde1fd451f8138802300040098003002a00c4008801900d6009417e8573012e1ff43c887f505ce01bc1a983c30516178404480b3009a0ab400f819d01a618e423e864b0a86019200cc00300320b3c03381a30d2e23442b98705115900660018097100d004600080130ada005401885f90baa18a42a0812b00222dbc3b8877d076e09a413588ef12361aec56b89d305f6052c00c824700ee0b441858041007e13da00cc0dd064d004e001805900320d6c00981151159004e00180970032016406885d50c52004c1678ba30ff9004e3148003003201640688031006621bc3d880970ffa0dcc07c806f0dc623d400986b08033000c00a8572801b090c00040038002007400c800d000600e40fc82cf06de008406882fd025a0dcc063828b11ea1ac435c86e9000223bc068805b059e00c443f87c106a628240b081670396076c5ab80350c820ebc19d8675008612ac130402180060b3c0078058801b003441b801900020d4c0788031048e006e13d86b105f6073c2918071081100360008837001a134c455400d8002007403588c900320644063883705122b34018887f0f820f5c0788b7d06a62de40f080590a82013400d800d0f5e281c35c813f0041006e0008b7903be0d4c2ed803101aa031400d86390cd61b843b88601014a1c3c3638315004d008633980a68037000401888ed039e006c58084070812077c1e4848301021c6200cc02300060064464835b05fa01aa00cc0230006006400086290ada1754001805b059e00c443f87c100b203e439d86e30f0618441a9802116ad008e41b8023119201ac17380c706020252009c00100b615b44778ba706a62d5c0098021967e072c0ed8bb6803f036400f401d803a0d6c035802502d20bf417380c7000208641448003159a21fc3e0800d0a96282435880e900ae01444768027056e18e415a819d03090076464862f003a000c16780210a8209c40d1810480430ecc3178003059e087402c401d919218bc1d98acd043a2b34464862f00b20644063815d11f2007200fc1af143d007600085db106e21fc3e089df03fa26cc0d7819d0102273c29b87710efa23b431a8179004d00564ca8000802700040e788ef0952169c12240118a822c82006c00303f9000607588650026004400a800d0006000400e88ab01b609c40d1800710fe1f0417380c7011e0a2c50f86b10d6e1b24354801f0c1214ac04d89211512104c031834f060a043a00fc00d0006004c0d180010022007445580db05ce031c50f86b911ee10b44e0401590ca003400180130346004400088ab10fe1f0413882e7018e0a2c00a80db087e287c35886b90d6e1b2447b86a9151e279406583df07ca03d42d38343030608ec11c82dd0a62018408c84b7034a074c330401580d60042009c86506b60046008800d0006068c0fc800111562f3c0108704802321944648001001a000c0fc88ab038e2f3c02c844b06e60ddc063400d802a004c008800d10ca0d6c00f810c802b0074008c865119220dc1448001115621fc3e08acd0022112c1238033028204940cf8aad11ae1a5c19d833d0686168c1e287770c0214ac2c485410a5e04a43898015100900465668001115620dc0c880e5018d003641b887f0f82004c000810710ca00b41ad806b00560a24006809b12ea0b9c0668515018e044c18085e1100a0b2413881a312020bc435886b703aa1b244f186a905b2082407a8053096d00360098865005a0d6c03580011156036c41b8289000e21fc3e0841308a60b9c30480c70a560f0c032800d00221ac437c82ad07c2065419d80e105922012008c3010b821b240088028801b0c041e180db14b21ebc35886b901e61b2447b8b7b001900b646485d5000222ac41b887f0f820a240168805059200ec06383010c52079c0238a23015223b436480ab086a00ba01dc805000222ac432883706e628d435c88f716ea0642017c44712f6235c0578a60805b23240898629005e00b4063402f8c5217544328191000222ac06d8ba2805b20dc00088ab020e2b3424c81530d6100ae00380690119)) (q (ReplayFast.packedGroup 3 0x261c37c803700dd001e0018011000a17340048039012e003c40380070056024c4b3839f00f61822007c0010006004404b8009000a15cc3fe8353001a034416d8031089601145ba40058002000c0068097001e08cc1ad82fd0002000c0068011012e00240078233000e034451f80310fde0b9c1a98b79183a134c03781e103ae057c0b081670ffa02cc3d9839b01760e741d18017000a032408f80e2801f0004001800d0012004404b800f06a600c416780d105fa016c5be882b06e601bc41388f514121ac435c8167039e23bc37488f703b6072c5ab83af036e00f41cd84710002000c008800d0012025c007805b01a2) (ReplayFast.packedGroup 2 0x16000c00680090ae6172c003800105fa0d6c5dd40018002000c006800700220014004857301a20b3c02d800f10de0bf41b9806f051623d450486b90d6e057c0b386730dd2278c05f8111006a09a421d8724801f00041e1844b16ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h26 h32 h36 h43 h52 h56 h58 h60 h92 h94 h100 h107 h122 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u43 (R u36 (R u12 Z2232 12) 36) 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3993,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z992 u52 52),(R u43 Z2190 43),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z331 71),(R Z4098 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1222,(R u43 Z2401 43),Z3458⟩,⟨(R u12 Z552 12),Z1566,(R Z2645 u123 123),Z3713⟩,⟨(R u1 Z814 1),(R u37 Z1907 37),(R u56 Z2862 56),Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4014 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1028,(R u101 Z2310 101),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u71 Z367 71),Z4129,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1282 u90 90),(R Z2482 u128 128),Z3524⟩,⟨Z644,Z1597,(R u101 Z2732 101),Z3761⟩,⟨(R u26 Z873 26),(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57),(R Z3909 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u94 Z1119 94),Z2343,Z3328⟩,⟨⟨Z440,Z4157,Z440,Z440⟩,(R (R Z1390 u92 92) u123 123),(R u121 Z2529 121),Z3575⟩,⟨(R u7 Z714 7),(R u36 Z1726 36),(R u56 Z2768 56),Z3791⟩,⟨Z903,Z2064,(R u57 Z3012 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z261,(R Z4073 u32 32),Z261,Z261⟩,(R u71 Z1171 71),Z2369,Z3388⟩,⟨Z484,Z1499,Z2583,Z3652⟩,⟨(R u12 Z759 12),(R (R u36 Z1841 36) u52 52),(R Z2803 u120 120),Z3835⟩,⟨Z935,(R (R Z2141 u44 44) u58 58),(R u57 Z3118 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z996 u52 52),(R (R u43 Z2195 43) u44 44),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u7 Z335 7),Z4102,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 (R u26 Z1239 26) 57),(R Z2430 u107 107),Z3483⟩,⟨(R u12 Z560 12),Z1572,Z2682,Z3719⟩,⟨(R u65 Z845 65),(R u37 Z1913 37),(R u56 Z2874 56),Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4035 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1056,(R u101 Z2322 101),(R u56 Z3266 56)⟩,⟨⟨(R u1 Z389 1),Z4135,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R u26 Z1311 26) u30 30) u58 58),(R Z2487 u128 128),Z3531⟩,⟨Z653,Z1659,Z2748,Z3769⟩,⟨(R u26 Z878 26),(R u101 (R u71 Z2000 71) 101),(R u57 Z2927 57),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4058,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1132 7),Z2347,Z3335⟩,⟨⟨(R u26 Z446 26),(R Z4165 u60 60),(R u26 Z446 26),(R u26 Z446 26)⟩,(R u26 Z1396 26),Z2548,Z3589⟩,⟨(R u7 Z723 7),Z1755,Z2772,Z3806⟩,⟨(R Z912 u90 90),(R u57 (R u43 Z2076 43) 57),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3937⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4078 u32 32),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1182,Z2373,Z3410⟩,⟨(R u12 Z496 12),(R u94 Z1534 94),(R Z2591 u122 122),Z3658⟩,⟨(R u12 Z771 12),(R u37 (R Z1888 u5 5) 37),(R u56 Z2808 56),Z3854⟩,⟨Z945,Z2145,(R u121 Z3136 121),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1012,(R (R (R Z2274 u76 76) u100 100) u107 107),Z3232⟩,⟨⟨(R u7 Z340 7),Z4119,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1248 57),(R Z2457 u44 44),Z3505⟩,⟨(R (R u12 Z570 12) u44 44),Z1580,(R (R Z2698 u100 100) u120 120),Z3733⟩,⟨(R u65 Z853 65),(R u101 Z1936 101),(R u56 (R Z2881 u52 52) 56),Z3899⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4043,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1075 u69 69),Z2332,Z3317⟩,⟨⟨(R u1 Z402 1),Z4147,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1341,(R u57 Z2497 57),Z3563⟩,⟨Z667,(R u37 (R u1 Z1678 1) 37),(R u56 Z2757 56),Z3778⟩,⟨(R u26 Z882 26),(R u56 Z2025 56),(R u121 Z2940 121),Z3921⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4063,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u7 Z1143 7),Z2356,Z3339⟩,⟨(R u26 (R u12 Z452 12) 26),Z1447,(R (R Z2565 u52 52) u58 58),Z3610⟩,⟨(R u71 Z740 71),Z1765,Z2788,Z3826⟩,⟨Z917,(R u121 Z2100 121),(R (R (R Z3104 u92 92) u122 122) u128 128),Z3963⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4086,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u56 Z1195 56),Z2382,Z3436⟩,⟨(R u43 (R u12 Z503 12) 43),(R u94 Z1541 94),(R Z2615 u52 52),Z3666⟩,⟨Z787,(R u101 Z1892 101),(R u56 Z2815 56),Z3873⟩,⟨Z958,Z2158,(R u121 Z3143 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4008,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1021 u92 92),(R u37 Z2290 37),Z3236⟩,⟨⟨(R u7 Z344 7),Z4123,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1276 121),Z2462,Z3510⟩,⟨Z602,Z1586,(R u37 Z2710 37),Z3757⟩,⟨(R u26 Z866 26),Z1958,(R u57 Z2919 57),Z3905⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,(R Z1097 u30 30),Z2339,Z3322⟩,⟨⟨(R u65 Z424 65),Z4152,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1364,(R u121 Z2516 121),Z3569⟩,⟨(R u94 Z694 94),(R u101 (R u65 Z1704 65) 101),(R u56 Z2764 56),Z3784⟩,⟨Z891,(R u56 Z2031 56),(R u121 Z2944 121),Z3927⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4068 u32 32),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u7 Z1149 7),Z2365,Z3382⟩,⟨(R u26 Z457 26),(R Z1470 u30 30),Z2570,Z3620⟩,⟨(R u71 Z748 71),(R u36 Z1822 36),Z2799,Z3830⟩,⟨Z922,Z2122,(R u57 Z3111 57),Z3967⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4092,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1210,(R u43 Z2389 43),Z3449⟩,⟨(R u12 Z547 12),(R u94 (R Z1551 u90 90) 94),Z2627,Z3707⟩,⟨Z804,(R u101 Z1899 101),Z2850,Z3877⟩,⟨Z970,(R Z2168 u122 122),Z3158,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z993 u52 52),(R (R u43 Z2191 43) u44 44),(R (R Z3184 u30 30) u58 58)⟩,⟨⟨(R u71 Z332 71),Z4099,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1225,Z2406,Z3463⟩,⟨(R u12 Z554 12),Z1568,(R Z2646 u123 123),Z3715⟩,⟨(R u1 Z817 1),(R u37 Z1910 37),(R u56 Z2863 56),Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1032,(R u101 Z2313 101),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u71 Z370 71),Z4130,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u26 Z1302 26),(R Z2484 u128 128),Z3525⟩,⟨(R Z646 u69 69),Z1598,(R u101 Z2738 101),Z3762⟩,⟨(R u26 Z875 26),(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57),(R Z3910 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u94 Z1120 94),Z2344,Z3331⟩,⟨⟨(R u12 Z441 12),(R Z4159 u60 60),(R u12 Z441 12),(R u12 Z441 12)⟩,(R (R Z1391 u92 92) u123 123),(R u121 Z2532 121),Z3577⟩,⟨(R u7 Z716 7),(R u36 Z1727 36),(R u56 Z2769 56),Z3792⟩,⟨Z906,(R u57 (R u43 Z2067 43) 57),(R u57 (R u43 Z3013 43) 57),(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z264,(R Z4074 u32 32),Z264,Z264⟩,(R u71 Z1172 71),Z2370,Z3390⟩,⟨(R (R Z487 u76 76) u90 90),(R u94 Z1528 94),(R Z2588 u122 122),Z3653⟩,⟨Z762,(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z2805 u120 120),Z3837⟩,⟨Z938,(R Z2142 u58 58),(R u57 Z3123 57),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,Z997,Z2261,Z3211⟩,⟨⟨(R u7 Z336 7),Z4114,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u57 (R u26 Z1242 26) 57),Z2435,Z3489⟩,⟨(R u12 Z563 12),(R Z1574 u32 32),Z2688,Z3721⟩,⟨(R u65 Z847 65),(R u37 Z1914 37),(R u56 Z2875 56),Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4036,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1058,Z2325,Z3267⟩,⟨⟨(R u1 Z392 1),(R Z4137 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R u26 Z1312 26) u58 58),Z2488,Z3534⟩,⟨Z656,(R u37 (R u1 Z1666 1) 37),Z2753,Z3773⟩,⟨(R u26 Z879 26),Z2011,(R u57 Z2928 57),Z3918⟩⟩,⟨⟨⟨Z141,Z4059,Z141,Z141⟩,(R u7 Z1135 7),Z2348,Z3336⟩,⟨⟨Z447,(R Z4166 u60 60),Z447,Z447⟩,(R u26 (R u12 Z1397 12) 26),Z2560,Z3591⟩,⟨(R u7 Z725 7),Z1758,Z2773,Z3820⟩,⟨(R Z914 u90 90),(R u57 (R u43 Z2080 43) 57),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3938⟩⟩,⟨⟨⟨Z285,Z4082,Z285,Z285⟩,(R u56 Z1186 56),Z2374,Z3432⟩,⟨(R u43 (R u12 Z497 12) 43),(R u94 Z1535 94),(R Z2592 u122 122),Z3660⟩,⟨Z773,(R u101 Z1889 101),(R u56 Z2810 56),Z3861⟩,⟨Z947,Z2147,(R u121 Z3137 121),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4004,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1017 u92 92),Z2276,Z3233⟩,⟨⟨(R u7 Z341 7),Z4120,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1253 57),(R Z2458 u44 44),Z3506⟩,⟨(R (R u12 Z571 12) u44 44),Z1583,(R (R Z2699 u100 100) u120 120),Z3746⟩,⟨Z859,(R u101 Z1937 101),(R u56 (R Z2882 u52 52) 56),Z3900⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,Z2333,Z3319⟩,⟨⟨Z410,Z4148,Z410,Z410⟩,Z1346,(R u57 Z2499 57),Z3564⟩,⟨(R Z675 u30 30),(R u101 (R u65 Z1692 65) 101),Z2758,Z3780⟩,⟨Z883,(R u56 (R u36 Z2028 36) 56),(R u121 Z2941 121),Z3922⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4064,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u7 Z1145 7),Z2358,Z3341⟩,⟨(R u12 Z453 12),Z1461,(R Z2566 u58 58),Z3611⟩,⟨(R u71 Z742 71),(R u43 (R u36 Z1773 36) 43),Z2796,Z3827⟩,⟨Z918,(R u121 Z2109 121),Z3105,Z3964⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4089,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u56 Z1198 56),(R u43 Z2383 43),Z3437⟩,⟨(R u43 Z509 43),(R u94 Z1542 94),(R Z2616 u52 52),Z3668⟩,⟨Z794,(R u101 Z1895 101),Z2824,Z3874⟩,⟨Z961,(R Z2164 u122 122),(R u121 Z3144 121),(R Z3984 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4010,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1022 u92 92),(R u37 Z2294 37),Z3237⟩,⟨⟨(R u71 Z361 71),(R Z4126 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z1277 121),Z2466,Z3512⟩,⟨Z605,Z1588,(R u37 Z2716 37),Z3758⟩,⟨Z868,(R u37 (R u7 Z1962 7) 37),(R u57 Z2920 57),Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4049,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1098 u30 30),Z2340,Z3324⟩,⟨⟨(R u65 Z428 65),Z4153,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1365,(R u121 Z2519 121),Z3570⟩,⟨Z700,Z1712,(R u56 Z2765 56),Z3786⟩,⟨Z894,Z2052,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3928⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z4069 u32 32),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u71 Z1161 71),Z2366,Z3384⟩,⟨(R u26 Z459 26),(R Z1471 u30 30),Z2574,Z3632⟩,⟨(R u71 Z749 71),(R u36 Z1825 36),(R Z2800 u120 120),Z3831⟩,⟨Z924,Z2124,(R u57 Z3112 57),Z3969⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4093,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1213,Z2392,Z3451⟩,⟨(R u12 Z548 12),Z1553,(R Z2641 u123 123),Z3708⟩,⟨(R Z806 u76 76),(R u101 Z1901 101),(R Z2855 u120 120),Z3878⟩,⟨Z973,(R Z2169 u122 122),(R Z3179 u58 58),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3996 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z994 u52 52),(R (R u43 Z2193 43) u44 44),(R u94 Z3193 94)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4100,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1231 u120 120),Z2411,Z3469⟩,⟨(R u12 Z557 12),Z1569,Z2675,Z3716⟩,⟨Z833,(R u37 Z1911 37),(R u56 Z2868 56),Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,(R u101 Z2317 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z386,Z4131,Z386,Z386⟩,(R (R u26 Z1309 26) u30 30),(R Z2485 u128 128),Z3528⟩,⟨(R Z651 u69 69),(R u94 Z1635 94),(R u101 Z2740 101),Z3763⟩,⟨Z876,(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57),Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4055,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1125,Z2345,Z3333⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4160,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,(R (R Z1392 u92 92) u123 123),Z2537,Z3578⟩,⟨(R u7 Z720 7),(R u36 Z1728 36),Z2770,Z3803⟩,⟨Z909,(R u57 Z2070 57),(R u57 Z3014 57),Z3935⟩⟩,⟨⟨⟨Z267,(R (R Z4076 u32 32) u60 60),Z267,Z267⟩,(R u71 Z1174 71),Z2371,Z3401⟩,⟨Z493,(R u94 Z1529 94),(R Z2589 u122 122),Z3654⟩,⟨(R u12 Z765 12),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2806,Z3839⟩,⟨Z940,(R (R Z2143 u44 44) u58 58),(R u57 Z3124 57),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4001,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1000,(R (R (R Z2271 u76 76) u100 100) u107 107),Z3221⟩,⟨⟨(R u7 Z338 7),Z4115,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 (R u26 Z1244 26) 57),Z2439,Z3500⟩,⟨(R u12 Z567 12),(R Z1577 u32 32),(R (R Z2694 u100 100) u120 120),Z3722⟩,⟨(R u65 Z849 65),Z1931,(R u56 Z2879 56),Z3897⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4040,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1070 u69 69),Z2329,(R u56 Z3272 56)⟩,⟨⟨(R u1 Z396 1),Z4138,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),(R u57 Z2490 57),Z3545⟩,⟨Z659,(R u37 (R u1 Z1672 1) 37),(R u56 Z2754 56),Z3775⟩,⟨Z880,(R u36 Z2022 36),(R (R u57 Z2929 57) u58 58),Z3919⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4060,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u7 Z1137 7),Z2349,Z3337⟩,⟨⟨(R u26 Z450 26),Z4167,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u12 Z1402 12),(R (R Z2562 u52 52) u58 58),Z3593⟩,⟨Z728,(R Z1760 u100 100),Z2784,Z3823⟩,⟨(R Z915 u90 90),(R u57 Z2083 57),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3960⟩⟩,⟨⟨⟨Z288,Z4083,Z288,Z288⟩,(R u56 Z1189 56),Z2375,Z3433⟩,⟨(R u12 Z499 12),(R u94 Z1536 94),(R Z2593 u122 122),Z3663⟩,⟨(R u12 Z776 12),(R u101 Z1890 101),(R u56 Z2811 56),Z3866⟩,⟨Z948,Z2150,(R u121 Z3138 121),Z3980⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1018 u92 92),(R u37 Z2278 37),Z3234⟩,⟨⟨(R u7 Z342 7),Z4121,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1254 57),(R Z2460 u44 44),Z3508⟩,⟨(R (R u12 Z572 12) u44 44),Z1584,Z2700,Z3752⟩,⟨Z864,(R u101 Z1939 101),(R u56 (R Z2884 u52 52) 56),Z3901⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4045,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1077,Z2335,Z3320⟩,⟨⟨(R u65 Z415 65),(R Z4150 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1358,(R u57 Z2503 57),Z3566⟩,⟨(R Z677 u30 30),(R u101 (R u65 Z1698 65) 101),Z2760,Z3782⟩,⟨(R u26 Z884 26),(R u36 Z2029 36),(R u121 Z2942 121),Z3925⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4065 u32 32),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u7 Z1146 7),Z2361,Z3372⟩,⟨(R u26 (R u12 Z454 12) 26),(R Z1468 u30 30),(R (R Z2567 u52 52) u58 58),Z3612⟩,⟨(R u71 Z745 71),(R (R Z1813 u100 100) u107 107),Z2797,Z3828⟩,⟨Z919,(R Z2112 u107 107),(R u57 Z3106 57),(R Z3965 u32 32)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4090,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u56 Z1201 56),Z2385,Z3439⟩,⟨Z531,(R u94 Z1546 94),(R Z2618 u52 52),Z3670⟩,⟨Z798,(R u101 Z1896 101),Z2832,Z3875⟩,⟨Z964,(R Z2166 u122 122),(R u121 Z3149 121),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4011,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1023,Z2299,Z3251⟩,⟨⟨(R u71 Z365 71),(R Z4127 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1279 121),Z2468,Z3514⟩,⟨Z609,Z1589,Z2722,Z3759⟩,⟨(R u26 Z869 26),(R u37 (R u7 Z1971 7) 37),(R u57 Z2921 57),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4050 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1102 u30 30),Z2341,Z3325⟩,⟨⟨(R u65 Z430 65),(R Z4155 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1378,(R u121 Z2523 121),Z3572⟩,⟨(R u7 Z710 7),(R u36 Z1723 36),(R u56 Z2766 56),Z3787⟩,⟨Z897,(R (R Z2058 u100 100) u120 120),(R u57 Z3010 57),Z3929⟩⟩,⟨⟨⟨Z179,(R Z4070 u32 32),Z179,Z179⟩,(R u71 Z1165 71),Z2367,Z3385⟩,⟨(R u26 Z460 26),(R Z1472 u30 30),Z2579,Z3635⟩,⟨(R u71 Z751 71),(R u36 Z1831 36),(R Z2801 u120 120),Z3832⟩,⟨Z926,(R (R Z2138 u44 44) u58 58),(R u57 Z3116 57),Z3970⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4094,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1219,(R u43 Z2394 43),Z3454⟩,⟨(R u12 Z549 12),Z1564,(R Z2642 u123 123),Z3710⟩,⟨(R Z807 u76 76),(R u101 (R Z1904 u69 69) 101),(R Z2856 u120 120),Z3879⟩,⟨Z976,(R u43 Z2185 43),(R (R Z3180 u30 30) u58 58),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3997,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z995 u52 52),(R (R u43 Z2194 43) u44 44),(R u94 Z3204 94)⟩,⟨⟨Z334,Z4101,Z334,Z334⟩,Z1235,Z2418,Z3477⟩,⟨(R u12 Z558 12),Z1571,Z2677,Z3718⟩,⟨(R u65 Z840 65),(R u37 Z1912 37),(R u56 Z2873 56),Z3884⟩⟩,⟨⟨⟨Z61,Z4034,Z61,Z61⟩,(R Z1046 u5 5),(R u101 Z2320 101),(R Z3263 u123 123)⟩,⟨⟨Z387,Z4134,Z387,Z387⟩,(R (R (R u26 Z1310 26) u30 30) u58 58),(R Z2486 u128 128),Z3530⟩,⟨Z652,(R (R Z1657 u92 92) u128 128),(R u101 Z2742 101),Z3764⟩,⟨Z877,(R u101 (R u71 Z1999 71) 101),(R u57 Z2926 57),Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4056,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1129,Z2346,Z3334⟩,⟨⟨(R u12 Z444 12),Z4161,(R u12 Z444 12),(R u12 Z444 12)⟩,(R Z1393 u123 123),Z2541,Z3579⟩,⟨(R u7 Z722 7),Z1737,Z2771,Z3805⟩,⟨(R Z911 u90 90),(R u57 Z2074 57),(R u57 (R u43 Z3015 43) 57),Z3936⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4077 u32 32),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1175 71),Z2372,Z3408⟩,⟨(R u12 Z494 12),(R u94 Z1530 94),Z2590,Z3656⟩,⟨(R u12 Z769 12),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u56 Z2807 56),Z3840⟩,⟨Z943,Z2144,(R u121 Z3132 121),(R Z3977 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4002 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,(R (R (R Z2273 u76 76) u100 100) u107 107),Z3231⟩,⟨⟨(R u7 Z339 7),Z4118,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 (R u26 Z1245 26) 57),(R Z2456 u44 44),Z3501⟩,⟨(R (R u12 Z569 12) u44 44),(R Z1578 u32 32),(R (R Z2696 u100 100) u120 120),Z3724⟩,⟨(R u65 Z851 65),(R u101 Z1932 101),(R u56 (R Z2880 u52 52) 56),Z3898⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1072 u69 69),Z2330,(R u56 Z3278 56)⟩,⟨⟨(R u1 Z398 1),Z4139,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R u26 Z1314 26) u30 30) u58 58),(R u57 Z2493 57),Z3546⟩,⟨Z665,(R u37 (R u1 Z1677 1) 37),(R u56 Z2755 56),Z3776⟩,⟨(R u26 Z881 26),(R u56 (R u36 Z2023 36) 56),(R u121 Z2939 121),Z3920⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4062 u60 60),(R u12 Z155 12),(R u12 Z155 12)⟩,(R u7 Z1139 7),Z2351,Z3338⟩,⟨(R u12 Z451 12),(R u26 (R u12 Z1408 12) 26),(R (R Z2563 u52 52) u58 58),Z3596⟩,⟨(R u71 Z736 71),(R Z1761 u100 100),Z2786,Z3824⟩,⟨(R Z916 u90 90),(R u121 Z2096 121),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3961⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4085,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1194,Z2377,Z3434⟩,⟨(R u43 (R u12 Z500 12) 43),(R u94 Z1540 94),Z2594,Z3665⟩,⟨(R Z782 u32 32),(R u101 Z1891 101),(R u56 Z2813 56),Z3868⟩,⟨Z952,Z2156,(R u121 Z3142 121),Z3982⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R Z1020 u92 92),(R u37 Z2285 37),Z3235⟩,⟨⟨(R u7 Z343 7),Z4122,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1274 121),(R Z2461 u44 44),Z3509⟩,⟨Z599,Z1585,(R u37 Z2703 37),Z3756⟩,⟨Z865,Z1957,(R u56 (R Z2885 u52 52) 56),Z3902⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4047 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1089,Z2336,Z3321⟩,⟨⟨(R u65 Z421 65),Z4151,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1363,Z2511,Z3568⟩,⟨(R Z678 u30 30),(R u101 (R u65 Z1703 65) 101),Z2762,Z3783⟩,⟨Z887,(R u56 (R u36 Z2030 36) 56),(R u121 Z2943 121),Z3926⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z4066 u32 32),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u7 Z1148 7),Z2362,Z3375⟩,⟨(R u26 (R u12 Z456 12) 26),(R Z1469 u30 30),Z2568,Z3613⟩,⟨(R u71 Z746 71),(R u36 Z1819 36),Z2798,Z3829⟩,⟨Z921,Z2117,(R u57 Z3110 57),Z3966⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4091,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1203 u32 32),(R u43 Z2388 43),Z3446⟩,⟨(R (R Z541 u76 76) u107 107),(R u94 (R Z1547 u90 90) 94),(R Z2619 u52 52),Z3674⟩,⟨Z800,(R u101 Z1898 101),Z2843,Z3876⟩,⟨Z966,(R Z2167 u122 122),(R u121 Z3150 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4012,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1025,(R u101 Z2304 101),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u71 Z366 71),Z4128,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1280 121),Z2474,Z3515⟩,⟨(R Z621 u5 5),Z1592,(R u101 Z2729 101),Z3760⟩,⟨Z871,(R u37 (R u7 Z1973 7) 37),(R u57 Z2922 57),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4051,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u94 Z1117 94),Z2342,Z3327⟩,⟨⟨Z436,Z4156,Z436,Z436⟩,(R (R Z1389 u92 92) u123 123),(R u121 Z2525 121),Z3574⟩,⟨(R u7 Z713 7),(R u36 Z1724 36),(R u56 Z2767 56),Z3789⟩,⟨Z902,(R (R Z2060 u100 100) u120 120),(R u57 (R u43 Z3011 43) 57),Z3930⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4072 u32 32),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u71 Z1167 71),Z2368,Z3386⟩,⟨Z473,(R u94 Z1476 94),Z2580,Z3641⟩,⟨Z758,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2802 u120 120),Z3833⟩,⟨Z932,(R (R Z2140 u44 44) u58 58),(R u57 Z3117 57),Z3971⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4097 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1220,(R u43 Z2395 43),Z3456⟩,⟨(R u12 Z551 12),Z1565,(R Z2644 u123 123),Z3712⟩,⟨(R Z810 u76 76),Z1905,(R u56 Z2861 56),Z3880⟩,⟨Z991,(R u43 Z2188 43),(R (R Z3181 u30 30) u58 58),Z3992⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
