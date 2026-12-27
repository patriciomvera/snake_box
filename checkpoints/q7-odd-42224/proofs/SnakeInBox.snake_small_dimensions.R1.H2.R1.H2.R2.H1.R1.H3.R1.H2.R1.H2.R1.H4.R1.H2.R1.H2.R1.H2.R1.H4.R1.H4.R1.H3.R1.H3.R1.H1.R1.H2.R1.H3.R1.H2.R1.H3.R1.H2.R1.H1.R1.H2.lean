import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2470909 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105564391079976) (lf 155653) (lf 155653)) (lf 10847144912193109418018) (lf 1044949476249731208) (lf 15906726061)) (node (node (lf 385041) (lf 17047249022) (lf 385041) (lf 385041)) (lf 7449468967) (lf 1728595) (lf 679987)) (node (lf 118208171548823) (lf 279253416822489110) (lf 8389369933) (lf 141304359002353)) (node (lf 8191210140627843104918) (lf 140200686117047) (lf 129757943185572) (lf 3260743))) (node (node (node (lf 4630585349) (lf 1409103) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 1053962173398220994) (lf 69826572574823)) (node (node (lf 3288604689) (lf 16107823216) (lf 3288604689) (lf 3288604689)) (lf 62126769446959) (lf 120960373522580) (lf 7986798679)) (node (lf 88520954929301) (lf 106115288719513) (lf 69825364418591) (lf 3195139)) (node (lf 53330676293657) (lf 4362469408) (lf 1071984270166999206) (lf 3342687))) (node (node (node (lf 1237127) (lf 126456051843126) (lf 1237127) (lf 1237127)) (lf 8560081976655523119240) (lf 15906611405) (lf 9372026984762365821102)) (node (node (lf 1812127763) (lf 139653412798566) (lf 1812127763) (lf 1812127763)) (lf 132503030833321) (lf 53332287348809) (lf 17114816731)) (node (lf 120409073868947) (lf 16980074669) (lf 1843297) (lf 3211535)) (node (lf 2886000675) (lf 112713432342661) (lf 15638257865) (lf 1409159))) (node (node (node (lf 110510650499205) (lf 109964048269376) (lf 110510650499205) (lf 110510650499205)) (lf 1053944579064430763) (lf 53331750363153) (lf 132507192074449)) (node (lf 10268876933) (lf 3691405347) (lf 14832853203) (lf 69827243663423)) (node (lf 2080595991) (lf 34638576148527) (lf 1859683) (lf 3227943)) (node (lf 11611185315) (lf 44535120453641) (lf 7449960491) (lf 100065759117336)))) (node (node (node (node (lf 1204357) (lf 13892911144) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 745551) (lf 16175177901)) (node (node (lf 1216014783430770704) (lf 123158724870216) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12819243183) (lf 1761491) (lf 2056371)) (node (lf 118209782210711) (lf 531458844581478422) (lf 15101305037) (lf 141304358904001)) (node (lf 6509830175) (lf 105015911309471) (lf 1892455) (lf 3244363))) (node (node (node (lf 4630683653) (lf 15436447846) (lf 4630683653) (lf 4630683653)) (lf 468400752277372964) (lf 7315529805) (lf 69826438291503)) (node (node (lf 11879456909) (lf 17047347326) (lf 11879456909) (lf 11879456909)) (lf 62126769446929) (lf 52232641372183) (lf 8523849851)) (node (lf 101715094462601) (lf 105565532897432) (lf 123710025195735) (lf 3285391)) (node (lf 123708011454623) (lf 12953526433) (lf 1908841) (lf 3244397))) (node (node (node (lf 22541666164741) (lf 105565599039546) (lf 22541666164741) (lf 22541666164741)) (lf 1342130966160039970) (lf 647239) (lf 62129856946257)) (node (lf 10403111059) (lf 106114751733905) (lf 48934106505241) (lf 9372081034554964132026)) (node (lf 2214813717) (lf 16912957612) (lf 436900846807679008) (lf 3326223)) (node (lf 11476983971) (lf 1679557) (lf 128108608430249) (lf 1597575))) (node (node (node (lf 92919001391241) (lf 123158187999296) (lf 92919001391241) (lf 92919001391241)) (lf 15906250925) (lf 101553901350691461298487312) (lf 8892402629997261095088)) (node (lf 30238650343447) (lf 12282388627) (lf 16846151899) (lf 572024230804963390)) (node (lf 6375596055) (lf 69823216705567) (lf 1892579) (lf 3178801)) (node (lf 11611185285) (lf 3837319124235667931144) (lf 16846282987) (lf 109961363914776)))) (node (node (node (node (lf 1335431) (lf 131952670539816) (lf 1335431) (lf 1335431)) (lf 127005338427555) (lf 1679555) (lf 16980484301)) (node (node (lf 1302663) (lf 139651399532616) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 14430134419) (lf 137454121795762)) (node (lf 1253401) (lf 105015642742935) (lf 1135030266232520908) (lf 141304224555201)) (node (lf 2214797329) (lf 140200551833775) (lf 4353927054535982596134) (lf 3178833))) (node (node (node (lf 13221568645) (lf 102266795671606) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 7315628109) (lf 132507192090855)) (node (node (lf 14026940553) (lf 138552827412566) (lf 14026940553) (lf 14026940553)) (lf 97318524526761) (lf 4353854988144777674774) (lf 8523833451)) (node (lf 720660063086346376) (lf 549473243359494186) (lf 123710025162911) (lf 3178761)) (node (lf 123708011454609) (lf 1614019) (lf 7047274569) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 13893058618) (lf 40133852274697) (lf 40133852274697)) (lf 102815948431523) (lf 1695943) (lf 508967238281003088)) (node (lf 1220629) (lf 8855234388183685070992) (lf 6510288921) (lf 8389607516)) (node (lf 17593931038732) (lf 35738356244527) (lf 141302345490641) (lf 3277079)) (node (lf 15235113123) (lf 1468220762757857351) (lf 132506789159081) (lf 14362402902))) (node (node (node (lf 6198790635083801870468) (lf 139650862661696) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433647) (lf 123709085556881) (lf 1007735)) (node (lf 47832447049751) (lf 409620) (lf 9224371956933029675162) (lf 141304358756543)) (node (lf 12819112095) (lf 96114251527134608856825886) (lf 15504007331) (lf 3277119)) (node (lf 56627600613411) (lf 110514274869385) (lf 68727060930667) (lf 123155503644696)))) (node (node (node (node (lf 873787397950718084) (lf 12483657786) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 1925327) (lf 1957999)) (node (node (lf 1187857) (lf 15034081376) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 14832672917) (lf 974903)) (node (lf 396334361072549908) (lf 828762948696850582) (lf 69825498701911) (lf 1157564758318907584)) (node (lf 6509830161) (lf 1581121) (lf 131407277777095) (lf 3211615))) (node (node (node (lf 13221666949) (lf 12214460470) (lf 13221666949) (lf 13221666949)) (lf 97318121808009) (lf 15906513101) (lf 140203907735727)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 122060220809366) (lf 16980599019)) (node (lf 828750302635262088) (lf 12819325099) (lf 140202699579551) (lf 3326217)) (node (lf 2617548835) (lf 1613893) (lf 7584161833) (lf 3187075))) (node (node (node (lf 9740205143287027277828) (lf 131953878499386) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 129204361715875) (lf 53331750395977) (lf 132507192107241)) (node (lf 204821) (lf 483379) (lf 6241869907) (lf 17249050845)) (node (lf 2214846491) (lf 35738356211743) (lf 1153045214564941984) (lf 3178789)) (node (lf 2751766533) (lf 7896134315035445444742) (lf 7315742819) (lf 16912539772))) (node (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 132505178546321) (lf 1007699)) (node (lf 87421443301523) (lf 1499191) (lf 8389369947) (lf 1153061709118554302)) (node (lf 14966579355) (lf 106115691405471) (lf 15235326117) (lf 3227973)) (node (lf 56628540137507) (lf 936859236700815496) (lf 16175177963) (lf 139648178307096))))) (node (node (node (node (node (lf 286725) (lf 13087604776) (lf 286725) (lf 286725)) (lf 96218610196643) (lf 647245) (lf 139104127639725)) (node (node (lf 647185) (lf 13422420040) (lf 647185) (lf 647185)) (lf 7449600047) (lf 6107619411) (lf 549504032302579762)) (node (lf 118209782161559) (lf 531458844581576742) (lf 15101305051) (lf 141304359002337)) (node (lf 1318945) (lf 140200686117039) (lf 127558517031076) (lf 3342663))) (node (node (node (lf 1409392645) (lf 1695916) (lf 1409392645) (lf 1409392645)) (lf 26940786663433) (lf 1679437) (lf 62129856897071)) (node (node (lf 5436088337) (lf 16912449615) (lf 5436088337) (lf 5436088337)) (lf 35737416572945) (lf 14765555860) (lf 7986798647)) (node (lf 84122774184073) (lf 101717107875993) (lf 105784551419033653416149022) (lf 3227907)) (node (lf 53330676293649) (lf 12953575609) (lf 1044962122311188646) (lf 3309923))) (node (node (node (lf 1368199) (lf 131953610063926) (lf 1368199) (lf 1368199)) (lf 8560118005452542083208) (lf 15906480269) (lf 9372026984762097385646)) (node (node (lf 3422740499) (lf 138554572243056) (lf 3422740499) (lf 3422740499)) (lf 106114751766673) (lf 6510288983) (lf 17114816699)) (node (lf 102265185853586) (lf 16980123821) (lf 436900847076180048) (lf 3244303)) (node (lf 11208532131) (lf 1646789) (lf 15638257833) (lf 12214919222))) (node (node (node (lf 92919001325701) (lf 12885549120) (lf 92919001325701) (lf 92919001325701)) (lf 1053944578930204834) (lf 62128917192721) (lf 132507192074417)) (node (lf 83572884127876) (lf 3691405331) (lf 16846135515) (lf 69826438225983)) (node (lf 4228112411) (lf 34638576148511) (lf 7181492323) (lf 3309863)) (node (lf 95119098552453) (lf 48933703852041) (lf 16040960235) (lf 102264782405656)))) (node (node (node (node (lf 1335429) (lf 117659019165736) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 876623) (lf 139104396091597)) (node (node (lf 1187975) (lf 126457259802696) (lf 1187975) (lf 1187975)) (lf 16040468655) (lf 1794259) (lf 1859795)) (node (lf 6715326495144419672198) (lf 105015642841255) (lf 16980386013) (lf 141304358772929)) (node (lf 35736342749209) (lf 140200551866551) (lf 61029808365639) (lf 3260747))) (node (node (node (lf 4630814725) (lf 16107536496) (lf 4630814725) (lf 4630814725)) (lf 468396903785332744) (lf 5436448781) (lf 110620845065368920025317422)) (node (node (lf 14026940557) (lf 123159664394326) (lf 14026940557) (lf 14026940557)) (lf 11215908654132681310224) (lf 4353854988144777773126) (lf 8389615723)) (node (lf 88520954912905) (lf 105565532782744) (lf 140202833862875) (lf 3293443)) (node (lf 106113677861009) (lf 17248559289) (lf 7584161895) (lf 3309933))) (node (node (node (lf 40133852209157) (lf 13087752250) (lf 40133852209157) (lf 40133852209157)) (lf 96218878664867) (lf 778319) (lf 62129856946225)) (node (lf 12013723795) (lf 132504104607913) (lf 5973401625) (lf 2072701)) (node (lf 6241394715) (lf 16913006764) (lf 436899747296051232) (lf 3162391)) (node (lf 12013854883) (lf 1613957) (lf 16175145161) (lf 13422878792))) (node (node (node (lf 110511187435657) (lf 126456722931776) (lf 110511187435657) (lf 110511187435657)) (lf 130304007577741) (lf 123709085556937) (lf 9445818464107209818288)) (node (lf 47830836387863) (lf 12550824099) (lf 14967070875) (lf 572024230268092478)) (node (lf 6375858207) (lf 69823216672815) (lf 1925347) (lf 3244337)) (node (lf 774711505958748292) (lf 3837319128084159971336) (lf 16040943787) (lf 10201194520)))) (node (node (node (node (lf 1335443) (lf 138549740404776) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 1794253) (lf 16980484269)) (node (node (lf 1433735) (lf 14362001487) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 14698569875) (lf 1040503)) (node (lf 13745439023113) (lf 7010591510958326464662) (lf 1826911) (lf 141303419248833)) (node (lf 4362346521) (lf 140200551833759) (lf 4353900032388126785574) (lf 3211601))) (node (node (node (lf 10000375941) (lf 105565330604086) (lf 10000375941) (lf 10000375941)) (lf 97318121824393) (lf 7315496973) (lf 140203907735787)) (node (node (lf 11879587985) (lf 139652339056726) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 122609976631495) (lf 8523833435)) (node (lf 828750302635278484) (lf 549473243359494170) (lf 140202833862815) (lf 3211529)) (node (lf 864779649745617040) (lf 1630403) (lf 7047274537) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 117660227125306) (lf 40134926016521) (lf 40134926016521)) (lf 129204227498147) (lf 1827023) (lf 508967238281003056)) (node (lf 1677893651) (lf 8855301943827497320592) (lf 5973286937) (lf 68727664902236)) (node (lf 50579682574356) (lf 35738356244511) (lf 141302345490593) (lf 3326231)) (node (lf 8338730055520019054755) (lf 1468229558850879559) (lf 1080992019110232232) (lf 15033491552))) (node (node (node (lf 7379382255801213173892) (lf 13423370312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719403) (lf 132505178579089) (lf 974947)) (node (lf 10256632915856673923090) (lf 3355738132) (lf 1810525) (lf 140204578693311)) (node (lf 14966595743) (lf 96114251522628260181950494) (lf 15772442787) (lf 3350935)) (node (lf 30239724216359) (lf 128106595147913) (lf 68727060930637) (lf 126454038577176)))) (node (node (node (node (lf 1089541) (lf 12886310976) (lf 1089541) (lf 1089541)) (lf 8486322024707295297670) (lf 1794243) (lf 62129856929895)) (node (node (lf 2214731785) (lf 15435874383) (lf 2214731785) (lf 2214731785)) (lf 1450033) (lf 14765670596) (lf 8523800679)) (node (lf 396330512580509704) (lf 855785096552431766) (lf 53332690001951) (lf 1157563658807279808)) (node (lf 6510092321) (lf 35738356162593) (lf 128108608413863) (lf 3244383))) (node (node (node (lf 13221798021) (lf 13893025846) (lf 13221798021) (lf 13221798021)) (lf 128104447385737) (lf 14832738501) (lf 140203773485287)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 132504104607919) (lf 118211594469526) (lf 16980599003)) (node (lf 1269787) (lf 9224227823600260169882) (lf 8265145767599913156766) (lf 3178765)) (node (lf 2885984291) (lf 178125984538628) (lf 62129453998121) (lf 3219847))) (node (node (node (lf 9740205152083120300036) (lf 138550948364346) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 129205167022243) (lf 62128917192781) (lf 141303419363565)) (node (lf 1677893637) (lf 417827) (lf 6241869851) (lf 16980484317)) (node (lf 2214846487) (lf 69823350956087) (lf 9445746397716005126304) (lf 3195173)) (node (lf 1315073083908046852) (lf 8486430125394151096454) (lf 8255283307) (lf 17046757502))) (node (node (node (lf 112159850864772) (lf 15436636262) (lf 112159850864772) (lf 112159850864772)) (lf 3154468903) (lf 132506252353681) (lf 1007667)) (node (lf 100615582834835) (lf 34638307680279) (lf 68725987057741) (lf 1153061709118423230)) (node (lf 12819095703) (lf 140200686117051) (lf 15906709701) (lf 3342661)) (node (lf 56628540203047) (lf 8560226109437932765320) (lf 139104396091627) (lf 11544100904))))) (node (node (node (node (node (lf 141839281831940) (lf 109962437656616) (lf 141839281831940) (lf 141839281831940)) (lf 100616656707747) (lf 745549) (lf 16980517101)) (node (node (lf 647199) (lf 13893173320) (lf 647199) (lf 647199)) (lf 11879702699) (lf 5839151123) (lf 2056419)) (node (lf 100615985488019) (lf 531458844581576726) (lf 139103322218715) (lf 141304359002305)) (node (lf 2214846489) (lf 140200686117023) (lf 129757540286628) (lf 3162443))) (node (node (node (lf 2483134469) (lf 14362706006) (lf 2483134469) (lf 2483134469)) (lf 26940786647049) (lf 5436448837) (lf 69826572574767)) (node (node (lf 5436219409) (lf 16913129596) (lf 5436219409) (lf 5436219409)) (lf 62126769446953) (lf 1761367) (lf 7986667575)) (node (lf 101715094462613) (lf 106115288604825) (lf 105785658228184424664121374) (lf 3252619)) (node (lf 106113677910169) (lf 12953575601) (lf 1071984270166769830) (lf 3342691))) (node (node (node (lf 1630343) (lf 138550679928886) (lf 1630343) (lf 1630343)) (lf 8560118009301034123400) (lf 1695823) (lf 9372022478413690945710)) (node (node (lf 10134659219) (lf 139654083887216) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 53332287348761) (lf 16846250171)) (node (lf 119857371898002) (lf 12886425772) (lf 436900847076180000) (lf 3260687)) (node (lf 11476967587) (lf 13490495621) (lf 132506789404873) (lf 12483354682))) (node (node (node (lf 110511187370117) (lf 13893107776) (lf 110511187370117) (lf 110511187370117)) (lf 1053944579064422562) (lf 101553310987325458780586000) (lf 9445818464107210014928)) (node (lf 1237015) (lf 12550856883) (lf 14832853147) (lf 572024230805094494)) (node (lf 6375596059) (lf 69823216705591) (lf 6913024035) (lf 3326247)) (node (lf 11611218085) (lf 3837319128084159971396) (lf 15906726059) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 123156577386536) (lf 1597573) (lf 1597573)) (lf 127005875314855) (lf 1486246157188972620) (lf 139104396091565)) (node (node (lf 1302673) (lf 131954818023496) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 1728659) (lf 1859763)) (node (lf 7895918115861830975622) (lf 105015642841239) (lf 139103322218701) (lf 141304224686305)) (node (lf 53328528793625) (lf 140200551866543) (lf 61029808136231) (lf 3293515))) (node (node (node (lf 10000343173) (lf 16912842876) (lf 10000343173) (lf 10000343173)) (lf 468400752277372936) (lf 6241755205) (lf 110621361578709332567638062)) (node (node (lf 10805715081) (lf 126458199326806) (lf 10805715081) (lf 10805715081)) (lf 11216124826914795094032) (lf 4353854988144777773078) (lf 8389615707)) (node (lf 101715631349909) (lf 1531963) (lf 123710025195679) (lf 3326211)) (node (lf 123705863905425) (lf 17248559265) (lf 62129454243913) (lf 3211631))) (node (node (node (lf 40134925950981) (lf 109963645616186) (lf 40134925950981) (lf 40134925950981)) (lf 102816082665643) (lf 909391) (lf 62129856716849)) (node (lf 12013756563) (lf 132503030800529) (lf 6510288969) (lf 68727664902236)) (node (lf 6241345557) (lf 1564735) (lf 123710025212113) (lf 3211543)) (node (lf 15235080355) (lf 1630279) (lf 16175145129) (lf 1105999))) (node (node (node (lf 110512261177481) (lf 131954281152576) (lf 110512261177481) (lf 110512261177481)) (lf 15906218149) (lf 114912724066449) (lf 9445818464106941382832)) (node (lf 47832447000599) (lf 12550824083) (lf 14698569883) (lf 572022031244836926)) (node (lf 10805829787) (lf 69823216672799) (lf 1859747) (lf 3309873)) (node (lf 1368103) (lf 3837319128084159954952) (lf 9224444023324234498218) (lf 13892780056)))) (node (node (node (node (lf 1597587) (lf 139649252048936) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 1925325) (lf 15906480301)) (node (node (lf 1433759) (lf 14362992726) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 14832787653) (lf 974951)) (node (lf 48930482233367) (lf 855785096552530086) (lf 53332690034775) (lf 1157564759124345024)) (node (lf 6509830169) (lf 7084410014100092207262) (lf 4353927054535982366758) (lf 3244369))) (node (node (node (lf 13221601413) (lf 13087719478) (lf 13221601413) (lf 13221601413)) (lf 101716168335497) (lf 14027432133) (lf 140203907735783)) (node (node (lf 14027071633) (lf 126458870415456) (lf 14027071633) (lf 14027071633)) (lf 132503030849709) (lf 122609976533143) (lf 8523833403)) (node (lf 828746454143238280) (lf 549473243359428634) (lf 140202699612375) (lf 3227913)) (node (lf 1008911880453079184) (lf 1728707) (lf 57731273269289) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 123157785346106) (lf 40134926082057) (lf 40134926082057)) (lf 129205167038635) (lf 1958095) (lf 508967238012370992)) (node (lf 172051) (lf 1466419) (lf 1794139) (lf 8389492828)) (node (lf 50579682574348) (lf 69823350956091) (lf 1153045214564942032) (lf 3195163)) (node (lf 1351717) (lf 1468229559387799623) (lf 1925227) (lf 15436144742))) (node (node (node (lf 7379454313395251101828) (lf 1597519) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719399) (lf 132506252353737) (lf 974899)) (node (lf 10256777031044749778962) (lf 3355738132) (lf 68725987057755) (lf 140203773386943)) (node (lf 10671579287) (lf 106115691405495) (lf 15638225093) (lf 3178821)) (node (lf 56628003282983) (lf 128106595131529) (lf 1639371844329750604) (lf 131951596797976)))) (node (node (node (node (lf 1409359877) (lf 1597612) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 1925315) (lf 69826572574827)) (node (node (lf 3288473609) (lf 15436734566) (lf 3288473609) (lf 3288473609)) (lf 35737416622121) (lf 14765670548) (lf 8523800663)) (node (lf 396334361072549896) (lf 855784546461073558) (lf 69825498701855) (lf 3162371)) (node (lf 35736342700049) (lf 4362584112) (lf 127008828350631) (lf 3277151))) (node (node (node (lf 7231862348606289805445) (lf 117659958689846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6789194545579406164104) (lf 15906480325) (lf 140203773452463)) (node (node (lf 1543675923) (lf 131956831289446) (lf 1543675923) (lf 1543675923)) (lf 106114751766697) (lf 122060220711062) (lf 16980598971)) (node (lf 10404369013426501148690) (lf 12953542829) (lf 9371954918371161129118) (lf 3195149)) (node (lf 3422855203) (lf 13758963909) (lf 7047028777) (lf 10201653272))) (node (node (node (lf 84122371432581) (lf 139650460008506) (lf 84122371432581) (lf 84122371432581)) (lf 837765199746654370) (lf 53331750395921) (lf 132507192107185)) (node (lf 172037) (lf 417811) (lf 6376087579) (lf 1153060609606910172)) (node (lf 4228128799) (lf 69823350956079) (lf 1153045214564843680) (lf 3227941)) (node (lf 95119098552483) (lf 8486466157489704943750) (lf 7315742763) (lf 92369177608216))) (node (node (node (lf 112161729937549) (lf 16107724912) (lf 112161729937549) (lf 112161729937549)) (lf 7449468971) (lf 8265082710607389065360) (lf 811091)) (node (lf 118207768879251) (lf 30239992635415) (lf 6510321741) (lf 1153061708313116862)) (node (lf 14966579351) (lf 106115691372719) (lf 15637979301) (lf 3211591)) (node (lf 10846928735012546469922) (lf 1044945627757707400) (lf 132507057873069) (lf 100066832859176))))) (node (node (node (node (node (lf 1106053) (lf 11274936360) (lf 1106053) (lf 1106053)) (lf 127004935774371) (lf 876621) (lf 16175177933)) (node (node (lf 647215) (lf 117661166649416) (lf 647215) (lf 647215)) (lf 11879702695) (lf 6107586579) (lf 2056403)) (node (lf 118209782145171) (lf 531454995955236886) (lf 16980353243) (lf 141304358904033)) (node (lf 4362346527) (lf 105015911309487) (lf 129757942939812) (lf 3195211))) (node (node (node (lf 2483200005) (lf 15033794656) (lf 2483200005) (lf 2483200005)) (lf 216195324652584968) (lf 6241787981) (lf 69826438324327)) (node (node (lf 9731940489) (lf 17046683727) (lf 9731940489) (lf 9731940489)) (lf 62125695639569) (lf 47834326425623) (lf 2056315)) (node (lf 88520954929289) (lf 105565532897448) (lf 105785658223678075989245982) (lf 3260675)) (node (lf 123705863954585) (lf 141300197744817) (lf 1071983720075411622) (lf 3195245))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 663631) (lf 1974385)) (node (node (lf 10403094675) (lf 139654889193596) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 5973401673) (lf 16846119099)) (node (lf 119859250946194) (lf 138551351525548) (lf 436900847076114464) (lf 3293455)) (node (lf 15235063971) (lf 13490495621) (lf 132506789404841) (lf 12886007872))) (node (node (node (lf 110512261111941) (lf 117660629778496) (lf 110512261111941) (lf 110512261111941)) (lf 11611234469) (lf 101553901283135817486237712) (lf 9445818464107210014896)) (node (lf 30238247673875) (lf 12282388643) (lf 14967070931) (lf 572024230805094462)) (node (lf 4228112407) (lf 69823216705583) (lf 1594332549051342882) (lf 3309867)) (node (lf 11342749829) (lf 3837283095438648967176) (lf 16040943843) (lf 13087473688)))) (node (node (node (node (lf 1204359) (lf 126455112319016) (lf 1204359) (lf 1204359)) (lf 100617059360931) (lf 1695949) (lf 132507057627309)) (node (node (lf 1433745) (lf 138551887888456) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 14698602707) (lf 1728691)) (node (lf 7896026205551422750854) (lf 100617327796375) (lf 16980353229) (lf 141304224686273)) (node (lf 53330676293663) (lf 140200551866527) (lf 4353927054535982596166) (lf 3342667))) (node (node (node (lf 11074084997) (lf 17047060606) (lf 11074084997) (lf 11074084997)) (lf 468400752277356552) (lf 7315497029) (lf 110621361574202983892762670)) (node (node (lf 11879456905) (lf 131955757547606) (lf 11879456905) (lf 11879456905)) (lf 11216124835161333678096) (lf 4353827965996922093590) (lf 8389615675)) (node (lf 6789122479188201341064) (lf 279255615845777434) (lf 140202833862871) (lf 3350935)) (node (lf 123708011454617) (lf 9445602264933327044768) (lf 62129454243881) (lf 3244399))) (node (node (node (lf 22541666230281) (lf 12482895930) (lf 22541666230281) (lf 22541666230281)) (lf 129204361732267) (lf 1712335) (lf 62129722499121)) (node (lf 7748434236364146507923) (lf 132504104607889) (lf 53332287234073) (lf 8389607532)) (node (lf 6241394709) (lf 35738356244535) (lf 141302345490653) (lf 3227927)) (node (lf 12013887651) (lf 56630687899719) (lf 15638012073) (lf 1695879))) (node (node (node (lf 110512261243017) (lf 138551351017536) (lf 110512261243017) (lf 110512261243017)) (lf 8707655931444491223180) (lf 132506252353741) (lf 9445818463007429755056)) (node (lf 47832446984211) (lf 409636) (lf 16846119067) (lf 141304358985951)) (node (lf 10805829783) (lf 96111964126363120197550110) (lf 15772475619) (lf 3244351)) (node (lf 30239321546787) (lf 128106595147973) (lf 1941613) (lf 117657945423896)))) (node (node (node (node (lf 1597603) (lf 12215222326) (lf 1597603) (lf 1597603)) (lf 6715398561535624495238) (lf 1794255) (lf 139104127393965)) (node (node (lf 927837191354318982) (lf 15033172047) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 14161584277) (lf 974935)) (node (lf 144128933447761928) (lf 855785096552530070) (lf 69825498701915) (lf 1157564759124213952)) (node (lf 4362346513) (lf 9371810785588751483038) (lf 4353927053985891008550) (lf 3342673))) (node (node (node (lf 11074183301) (lf 109963377180726) (lf 11074183301) (lf 11074183301)) (lf 128105521160359) (lf 14832771277) (lf 132507192058031)) (node (node (lf 14027202705) (lf 131956428636256) (lf 14027202705) (lf 14027202705)) (lf 106114751783081) (lf 122060220809414) (lf 17114833147)) (node (lf 828750302635278472) (lf 549471593488007194) (lf 140202699612319) (lf 3293449)) (node (lf 1335331) (lf 1859779) (lf 7584161865) (lf 3252619))) (node (node (node (lf 9740061028098951421956) (lf 126456320278586) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 102816082649251) (lf 1712209) (lf 508966138500743216)) (node (lf 1677893637) (lf 450611) (lf 6376104027) (lf 16980599005)) (node (lf 1302559) (lf 35738356211759) (lf 1013431976714698912) (lf 3277083)) (node (lf 2751766563) (lf 127008023060679) (lf 7449976939) (lf 16107233392))) (node (node (node (lf 1207006482650996740) (lf 14362894422) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 4228259887) (lf 123709085524113) (lf 1007715)) (node (lf 10256777044239291965458) (lf 294932) (lf 6510321755) (lf 1153061709118554334)) (node (lf 12819095707) (lf 106115691405487) (lf 15906660549) (lf 3195205)) (node (lf 56628540153895) (lf 1044949476249747652) (lf 1639378441399517260) (lf 138548666662936)))) (node (node (node (node (lf 2483101701) (lf 13423181896) (lf 2483101701) (lf 2483101701)) (lf 26940786663461) (lf 1925339) (lf 62129856929839)) (node (node (lf 5435957257) (lf 16107044943) (lf 5435957257) (lf 5435957257)) (lf 62125695688745) (lf 14094467220) (lf 8523800631)) (node (lf 396334361072533512) (lf 106115288719529) (lf 69825364451415) (lf 3187075)) (node (lf 53328528744465) (lf 4362584096) (lf 1071984270166999238) (lf 3318163))) (node (node (node (lf 1122439) (lf 123157516910646) (lf 1122439) (lf 1122439)) (lf 8560118009301034123428) (lf 13758931085) (lf 8855513644349823500462)) (node (node (lf 1812111379) (lf 138553901154406) (lf 1812111379) (lf 1812111379)) (lf 97318390276241) (lf 999917328870719638) (lf 17114816747)) (node (lf 102815008776339) (lf 16980123835) (lf 9371950412022486253726) (lf 3162383)) (node (lf 6644080675) (lf 13758963909) (lf 16175145191) (lf 11275395112))) (node (node (node (lf 92918464454789) (lf 13087801408) (lf 92918464454789) (lf 92918464454789)) (lf 1053937981860438178) (lf 62128917192777) (lf 141303419363561)) (node (lf 10268876947) (lf 3959873587) (lf 14967087323) (lf 2089087)) (node (lf 6375612447) (lf 69823350956063) (lf 1153045214430625952) (lf 3211559)) (node (lf 11342749859) (lf 1646665) (lf 7449960547) (lf 11543969816))) (node (node (node (lf 253969) (lf 16913031292) (lf 253969) (lf 253969)) (lf 4228243495) (lf 8855378520966094717072) (lf 811059)) (node (lf 100615985504407) (lf 34638307581975) (lf 8389402717) (lf 1148555359906676926)) (node (lf 14966841503) (lf 106115691372703) (lf 129757943185604) (lf 3227975)) (node (lf 10847144907794660253730) (lf 1044949476249747592) (lf 16980484331) (lf 102265856147496))))))
set_option maxRecDepth 524288 in
private def p2470909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd344784a8984a617b2543c0fd09712a162f78586950713cc5344983862e0c5407f8982950303ec0974a7f84120c5253ec5ab0b6e222a270c4e109be12da4ffc69313fd29ee07284ac94f30dfc1be809694ef1a1c37b491f923e16f42d8880e923f247c40249558592255253ac3910726025a539c103026d29c603480b894df082c31e85a094db172c2bf4a6b8cea0bc2534c6a90da1299e2b48a4e94cb0b2c1d747c58f8a025a531c513097129862f5825e94bf079c2c04a5d84a2074a52dc06d048929664d682f094af120c28a84aa94ab1aa43744a538f721c7400247798f6e1de2528c0e5095d1cd63db8734949f18d42cf4a4d8ae21a424afc31f12bd292e25d84bd091e14f2524c34f148f21741a0882e948b1abc521c4ff0da11e3e3c7840c94830b5c5114a3f83da0c7251ec2d7060d28ee18b8235063928e6244849c946f141c2784a3588c20faa4abc319062e0a4c4ab4a33869e0e7a518c68f093d28be06c811e945b01bc1fe4a2b8ac615944734a2981d2039c3924a0388be0fb246ec0ed0d4a0c12159c2c30566025a155c2ab11ba0222267c4cf1405278e16c8a1e8e831d0404448f38d6e23cc51487f891e71adc47989f8931f06bc50e48f387321adc45486b9110223cc4c787db0d7a1a1c3428611079212842c280df13c60d12514c6bd144f2174512c2d9144703641784a218942287e06882f0943b1a1c2af843509350a160fb8284943703f4067428585be0d3c34c830284c30a141304a19841a0c5250bc19b0741285621f8584942716fc2c04a1188be152a507c1070631283634c88468f131e242064a0b83260e7a504c1030975281e0818316940b0d3418a4a03832a280602a811e93ff1a5446049fd82060c8c18b49fb8b8616024fcc87113ef0d0c4174127824e08f24fac20506291e2e1e485848e531034394878a93e707cc1b0830284cb0a340e4826493e30154269811a91d71a142b588eb0db924860d3892093df040c18c49ed8ad20f5c2e085a292171a8c48549eb8b8608fa4f4c69d0d5226624efc50713bd1396272814493cf06ac1648325075d0dce04483730ee31d143d8877093cb05cc059809693c707a40f0801893c30f2424d49df891612824eec569078617042c149db83ce0f2c2c149d9820212e24ebc6b70ad218ec2ff85a10df217b42c0820704160dec0f2825c93ab18c42b7859e93a714a44e8c48f096d273e07f8096939b1c4c0d7855e9397060c1cf49c986b60e724e3c4f30da10ae615c8096938b17e44e1c56b0afd2706070849e80cb01941e283fc92e31adc4b842bb859e0aec04b49bf88f2025a3c2c47b0ab91c7e38f8785081926f6081896c93771eec39049b987ba17241ec49b78d521b3a0bcc17909d614f2376c3e9013e0f92375c6ed0ce21baa4dac6b5066126ce33a867b0dd10de615e837893631a7c1b28304935f189c37249ad8cf61b424d5c801067e1ffa4d4c4f30941269e3f1833d0fbd26961e1857e934715b42c049a18f0e10321c6c38d071e025a4cfc60510d9267629786fa93370d94438437983ba08f21bbc37706f1266628c86e8932f0e2c18b499584120e1c18949938d1612724c8c46b0abd263e35c86bb0841263623a855e93170e0c1c28096931309140e18246930f0dd418b4985840a0c624c1c209012d260616081e5048d25fe0ef824292fb20041a187fa92f715a42bf49798c2616024bbc393062d10f621e843b0db925d6106824292e71adc36e49718c6a1be23c0c7b10f0125be361833a92db0f5c25d496b8d5e1b424b4c3c30b05259e10282e706312596102823c92c70e0437c496180320ec41d983fc86f30de404b495f841225761be831a92b70814173831292b30a244abc171012d255615b809692a7122c24e4951835e04c24a3c68b0ada251c24f47558f761d524a7c94f057a0b04436494f90360b2c415494d83ca173c120494b81be04d24a4c68b0935251e06f8018928b1234067484b90961f1400c49438e0621a24a0c8050b9a22323a5c7b90e9524fe0bc8144927b188c30d893b811210343a087bb0f0d24e6285849c926f122425d493583361512499c48d0d2124c62b485c30b4124be0c983a0925b122425c492b83ee1642494c4cb110d249e24484b6924b17bc367492381be123424e414b86661b440a5839e924306b404b491f8b66222a32ec29b0cc6197411481d50b01247616581a5075d246e35185910cfe0c1a48cc5ef122f13cc36a474981620902397c0890e5e1d2248ac4ff0a89244e0e4821a92230b0440f490f89e61272486c1a90362025a369c4f30bde1b4a485c1f7060524260ea82ee91af1a8c46b49078c121602482c2d905e1240e0d0839e92030d3c47fc19b073d23f6249869091f717341668247016219ba392c00501121c843dd87408e470014392872291f30b6417748f7891e12fa47ac2d705e123ce283850f084123c6072830491df0b5c17948ed87020e2c1a248eb8a0a143421048e9811a023c1ca48e7800a103439187b70f11239628586dc91c711ec166866c91c31abc36748df81120ab446ec73f0f721da246dc4ff0a8523662e3820d0489107620e801891af07dc2c8867f060523560fd86230b21234e25686810609234622d84fd0a95233e27b85150a89233646684c3099a221a466c8ab098e2222465c4c309a21fba464c3c30935) (ReplayFast.packedGroup 6 0x2dae152839c96d30a9450b4b678452007c1164b6580aa08aa5b1c5650b252d8615183a096bf1c1438888ba9287250c4384b5d96b6231438688ba96b71c0c38088b696b3111c226865496af06845a94b55876a0edc3484b53888e112c2a44b51855e08a25a7c1a1169b0a941d04b4b912e1c3444f4b49853a0d441ce4b47968e21c4380886c968f1c1438788c4968b26ec07b4b4382ba057c3744b41889a112c3724a6d8d6a14745364b198cae194c22d8b18967f1ad41b386250dcd2cf6404800d002e00543d24b3b86aa2c7a59cc4670a912cde310869b0dc929b61b486e8877f0efc5364b35877e17042bf4b1590ca2c52591cb2309750bce33d82f296670d741af872a9663119c38f8790965f1ad41aa8998965b0344595c0e502352ca62f1863e964f03140864b259076005c00680150f752c8e084853d096d2c861498218963f1ad456c4b1d851618fa58dc35507392c6630e878c93331a744cc4ad98d362b6258bc72b0efe0f4a587c00d161d2c460068b10962b005c00a800d0f712c4e22d893a8ecf12f425c8045091e124400b83b484931784002c0050ece0922588c015002e1e8a587c017002a212a586c5610d052c2e28986fa96131a7c1814b078c76167a582c92d152d2c0e343849c9603225c3924aff88f61c1c2af4afd854217c449d4afb88f61c1c337423583da0c1c0728131046a04ca57cc63b0ade17b250dc48b0a56286a189c2bf05620c4a57bc2e503ba081418c831501fe0e1c04b8069057e08f207cc0df01f603e4097899500d2025a57ac80309a21f2a51bc8cb1156132c3f84a1b8d8e13c24ebc8bb098622ca4dcc83709a61f824d0c7f909a62242494c9a112521fa24d0c4c709a61fba4b7c96f0fe2134c444496f89a213343f449138ad61a42440c2e5071625ba43fc2ed05d6106a43ec0df143502e616d82dd0e45017e02f80b881f30bb424680f9027e033a43dc6d50d9e13e428086ab0f1121e6343849e90ef1a3c250487585ae0c120a0c141083521ce1d884a090bf00d403d481d8b86275a3ebc4cd142100663eb801890071f4c40e47e78fb2200a3e5c7bd0fcd1eee3e187ba8f731f1c3dc47b78fa21eda3d8c7d50f611e9e3ed87a68f4b1efc3d247a38f821e8a3cfc7cb0f3d20d635d8a368f9f11444dc44218f9e10823b9c7cd0ee50ece02283b28f93010c48943dd88a20f721ecc45107b10f6e22883da87ab11241ea43d388920f4a1e8c44907a110863e48420802f005c210400d801a108200ac0150841006643e8018903b21e400c480390fe00623f3c7e700311eee41a80188f73217c00c47b790ee00623d8c87b00311e9e44080188f4b200c00c47a3903a00623cfc87300311dce43a80188837106c00c43b3876600621dac3b500311046208801887630ec400c43b7876e0062396c7730e591d963b987648ea71dcc3a947398ee61ce2206c79f081902263cf8088800b1e7c00247378f3e1cda393c7b10e4d1d863db87608ebb1edc3ae474f8f6e1d3a3bfc7b70efd1e363dd89a08e431eec39047778f761e9a3a3c7bb0eed1cf63dd873c8e7f1ee439f45678f46159a3a1c7a50acd10363c6840c81131d1c044473f8e7e0222395c7430111001639580048e4f1c9c002472d8e5a00124c1c32313051e1e2268786928f0edc4a34379864a0de24bbc39312ed263e284898e943b142450e48eb876e23aa46ac6a311a92476192891c946f122c51b49b9876626e24cac2e5132926c616f89b0930317344c0462d889a18b2233c44708cd18ae226862a8c5f113431745278896149a291c44b0a451496225852488cb111c2324469888e11a2571c38b15c5279622989e480eb00fc03a4071807e01c2039c03f00e511fe227847e88fb113c23e410d80820432087c041021d042e020810a92270a3448942198086086231fc4550c7d085e02182168437010c10d453d88a614f2320c4550c81190e22a86428a7f114c29f453b88a614ea1eec3b307b90f661d983d88c8b115432243db87660f6a530c29114c105e6229817895b7114c2278ada95e70e0438483ae95e319c43684aef87022bb638583ae95d71c2c574c52f0ab12b9e1eb859e945b0f5c51647458e8a0222572c0f5137700144dd874c95c71b0c37f4ae185ba0b6c0ec872295bf1b9c329829f0dca194c0b582a70ee31dc41b747218e42001256ec05f04792b6e2ab889895b31884373437980d20de24acc6190b2102ce059895895af15b40e94ad58d0a1682569c107062d1c7600281db0e3a1ee43ac4ad1920a2122567c52f08ea1552566c2c7056a025a565c0e503da0c1a564c25303a51e1e206862b0f0e1eec3d64ac78a2612da562c109062d25de299897715871a2437d44e389c6137c37d4ac18082010c18e4abf8d120c5255ec01b0e452aee08184bc86271f1404b82e50082010c18947c590a21f1255cc4f312d52ade31986f8956b1aa43664ab3886e11043354ab18c12161a0e5c1cd03961a42557c37b0df92ab630481e50b0d2aae31d86f89553114c227855c954f076c3af875b8f761d6a552c3d709792a8e1b887718ee202223a2c7b10e892a8617f84ae953f12a42c94a9d88c60a9c32a4a0d8d26283254dc1ed03aa090254cc2d712152a5e34b869910792a5616b83029527183c3354a918b8a18d43364a8f8c6617f43354a8d83aa2a2e16b82ee91e3)) (q (ReplayFast.packedGroup 6 0x16b41e78c0d981a12ba164c20d17dd01b6164806c99f30dd4172831495bb078c56e4cf78b9e15fa67ac3c31387173c4e14bef8b862fba1ecc04507b12b1653c8ac5012d33ce65b807304850e1e1728209070e0c525c1cb83062933c62b882070b4133be23081a30a9533b6230854899d70c640bd831499d31aa43724ce78d860e2c37c4b2782fa2c9a672c6f90dee05fc29d4ce38082010c18c4ce181922202169c23f196e0b4a66fc20907220c5266ec23f005e091266dc1e3048d27d617389f499b31a2c2504cc9891a03142504bc1978212ba1fdc067078e0fea064c0c9199118a634d835d0c521b9a66bc06719ab079c1234cd38f22119a668c2e705d21ee2667c3d707f933361c186390df1147628e86e8820b0ba453c8105012d332e22a84530ded0416082831680db01b4123427383460e6c19881bb04e61c92664c1750219331e06d804b023d331629586c10df5330e2b786310b4d33061738213063132fe03a8136997b04cc01681369977166c1ed4cb985ce0eca65bc23f015e090a65ac6a91485283e1748a0e974b15a40f381df0766168a53bc6c117492856228845308aa29dc25f44438886285247bc41b0f6e0ecc02088f68927124c06384f09967005400680e28a2f13dc28b85449963117c2a14caf864a0b2415b8a79012e32b607f831a995713fc654c0d914b1315e27c8c56994f19ec3674ca589ee145c2a14ca38c66258a650c9ad05dd327e31e83830df125d61918974993b0c8c07f8136993704e40b78134993313cc2514c9784ee152c2a280a502d61caa64ac0d50e45324e1ab872a992302e464743e784f209d42c843d587da0f9c26383d492e31c044b84c8f81aa0bc2646c5bf12f5322e318856f15cd2a46318856f0b4126fe5488c81137d32262b08584990f00841dd4a678b7e299a642c3d717b1320e29787070ded320631a86f702fe1be263fc09f0136152263ecbc1095531ee0fb859492ef03fc4bb4c79879e12aa63bc2c10ccd31d60dc82ee95fb0d5c1ac873f0ed22bf427a84fb18720ab257ec73f0ed21b4436a86ad15fa0ab2639c78903721c8a638c2a915fb17cc57e4c6f879e12c23ccc7990a4931b627a84fb0f1931ae0cf811c98d307cc0f7872498cf0bc448786d098cb1a8c07684c9079e3192170c2e10e8131961838c638d0212ba630c1f718bf0d6c34f8a9498a70b5c629839c98bb175c4734c5b8ad215b410d4c5989ea315e35686d098ab1b44367843109ea1e22629c30318a3087c1774c4f873a0e845f58357189b068c49d4c4b8546068c1d04c49830604ba28ac51b0a2a24ea623c0d905ed243e068890e988b0bdc17780db0171310e3a0872b0e4202e406982f0958705bc0b98ac29883075417b4c3f83aa30f606882f69877147c34e86210dc930b62d78c2c986f17c461b4c3985422bf449d8c378d561b3a312c6250c3a24ea570c2f715c20bc261ac02d006e090a619c195122930c60f68594983b307440c4c2f8b5a30b63118654985702f40794c298b5a0f3c1f546f18206282425e868f0de20c5a613c4b906320a4c0bf8396984b144c4934c2381a21272610c6770d99307e28c851b06e52b0e5618316983b07840f4884a98370b9c109831c9833117c2a44c17897612dc0be80c50215305656c86770b1d292e25e84bb14961a3c0bf8ac498270f3c2ca4c0f8d62303a608c4890935303e359893a981b19f42c74c0b81c2127c604c0310269301e283849c980b0f144e04b1388c62c4a601c0ed098a237434084ac899f03642674c01879a12c25ffc3cf0b1d2ff6396877a97f7117c2dd865497f319e45e64bf7852e18fa5fac3cb006e161a5f9c8d5145110ee21d858697e307840f4841c97df15a42d144dd8d1e1272011c4dd02aa054c011807697db051419d4beb86b22fa60c7839e97cf0c1c181872702ce1d4407a4be581a2060c09c4be3851a2f8a5f0c69f17c12f8e0e4825e85730b3415c4be185ae0d6c18246498c920f924c3c2e5130d2f7e284846f0abd2f76281852b0ab12f6e43c843b1605035e02480d7023d273e1908a79062a0c5c10a89ce97b3040c49b4bd784b6074a549c2e705d20ec2170c2e105c61c82239c2c708e62a4a5eac3c317a2160a5e9c52f124d2ade362870707162ada5e8c68b093d2f3e0fb822c979b1a7428c86e4927b0a5410b4657820e12444b6445b8cae194c231845b12792f2e1b183610e552f260ad81690a8905661a98159073d2f1e1408279045105660ac8332978b18bc32a4bc384f21e1a4f9c2df13e52f0633e8592977f18cc35f86f6977b15ac2c24bbb853a0d741ce4bb98ae2084c2d04bb783ae1c825dac3650dcd1eae2fa840d0f5506760ce83a0976706fc3414bb187020c5a5d7c05507d52eb6223844b0a852eae223844d0ca12ea6410893a974f0d341cf4ba5891e1a425d1c355073d2e8615483a0973f1da41574b9d833a1caa5cdc56d0b092e660c5839e972f08bc0dc822c972b065408c4b93885e195a5c8c36306092e3e4528017001a00543f34b8d8c0a1b725c5cb150c1621b25c4c04f0322047a5c3c6050c222e164508017001a005400c4b818c262e025c1c1ed0b212e06302882a96ff06841d04b7d854a206a5bdc36d06d61d025bcc18d16ef059c08c4b75832604625b9c7e516e30d0c3ef4b6f8332152a58cc6571632118c3a04b6d86aa) (ReplayFast.packedGroup 6 0x9e422a845315c620ec20c82a10552208c54588f51ab6009c222839f10ea2a5405e815b0e4b06e4392482388aa114c571869910751b262f98d3288330e741d0835706b223d40cb8279186e11143978c57029e1e3c2f986d4881f09e4207883b083221941528b6b1392356c45444199ade09e4207883b05ae30dc47a82ef03b2075c411833d10a23254280896a881f103c58d8864882f0cf4411440f882e2db46b786cb0832103c19686c904f2191c1cc82a51ac2113c2298455073a0e84368834d030613cc37e85570e35103e13c82a507322db46b78d610d96191c222844f08a6103c68988a90e2a1b3c2f985f1073a0e845dd86d106be060c279855b113213d46264b6d84f22c6c43282a51ade35843658647082e10642278453081e11545b68b0f15c61c541d086d1030613cc2ad8d5496db2c6c432827908a611545b58b6d069a1bfc4544b1b9ade358458d4c959ade111462b8c949637208c13c8d6f088a0cf442882d91afe17cc2f8890516360bba6bfc6cf1add35f62f98d7b8a021b526b7cd6f10ca35e64528343104535de0cc85489adf22946b7834d1ae635dc4544d439a860bda6bbc419082e103c1aa8b0f1aeb0d044114d7388a6115435b86fe9ae30b7c1814d6f96d609e26b1c679166d2c6e62b80d51a5e1e22578c1c9042d228607284b084f32c6c22a844f1ac6228413c86650cd22bc43898707114a22a4432829b089e114c53483a109e6060c2ab4af19046228413c8d63089e11543348899058a2bc26adc453081e11546ad4d6b81f60c6258dc455089e358c45082790cca19a4387870d1635359e33b85909aaf07d41164b1b91322bc66b5886484f3359c13c88a515e2113c6b1845511421c34335829b082e10642078d5711522c6c58786bd11c92bc613c8d6715e2208a6b4c35b11fd2bc645088a51ad2226420b8419081e355c4548af106822c3a5a1c0a512752bc622282d914da23e448283550d6a0ccc013839d073e02fc13942799ace22845788b431ae609e46b780dd05ed35be0ec85cd101135362288453124d09e66a688a9136e10c4450854104f20bc405c8c570f361aa42228d7084f3353445489b704f220ec62b8d6e9ae31e242eb8d710dce1b941af85229adf10c44508451088a03643f68bd9112a35c43d54b439aaa2bc657888a108a6115452c86d114d226b43538d6111520bbc41d8b43069a1bfa5a1c027152a21d46b781b9017a1c7213cc4451a9a22a4354835b13921ba437389b714d20e7c2eb82790862135c5a180a1127535ce3498ccb0e0e22a26b8c5a90bb2175c2e585bf110a2ffc44e4d4d9ac62284227845308aa1c1c33586fd053635326b7c4511216299c44e4d6d83ee0c026b5c29b142d129e25385929acf21946b188a1089e11546b587131acd35ae6b188a1089e11546b388990e121c3c4548cb51149359e6b3866a9997114422984550d261a5434c86971152227441d88950dfa332c50a86850622169a6b4c6931aae22a26afc45308aa357a6b3c2c5104535962f789b6955306bc5544d63914218244114c95992a1e226b0c4170832114c20784550d5e1aa45878ae31151357e1c086fc9abb02f41834d5b869a0d3c68986fe9ab30f0c1fb4d578d6e1c046654aaf88a611545574d5589fe2262584c2df16110c266758387012d0c0618486750601354e1098c1b024a0c52339c67f0ce60c0a6a8c3cd158d26ee4dd8c2a9a9f1a646294d25840e34926a6c34d07391e2e0f086150f15352e40682a5116d35263008615002d28d60298a3496130d945844d478a0e143c5924d4587420e7c17b82ef05462ccc6a1c0dd0171350603a81309a7f10d425144398cda10e43334d3d8dd20a0c3724d3b809e047269cc0890f652f1e0ea8bc69a6f17e42c04d358bf62c92543c52f09222a1a699c4fb0da934c6675831503a60a3c1cb4d2f83b2075c3914d2d8c0e17e45c74d2b86420c5a694c51315c5349e4d9890a9a4b0bac2b881dd14b91a8e16b86a303ee0c1a691c6390ccd348612a85fd0c6217b268fc68b0afd34765e8857e9a3726941e18bd09a3323cc68bc5070db934561928069025d31ae0278c6a81f3003c07c4af780222bda49cc48912712f5e2b98bd69a271b0c35f86c1161d344602180450b49335e22884550b492b7e5a08ade98730aa461c445b96b2116a64bcb53192d307e2258c1e8c4b11343124b13888e2c4a28ac44b0a29234e35288d298071a946014b7989a22de207cc32301f130363508c0c820b003c0824c3b8d6630ea666c8a712752bde1918af692af338c4ab4ba58b862e92616c29f18592b0e1c98ac2903b1c1440e4add857e2b721fdc5cf07f532ee2e78cd6991b1c246664a138ad2284a5ebc2eb17ad2cd62b48b34877f181c1df4a1b8a06286a43ec49110f9322e2e28c8a970f18146464b5f8bfe2e1a4a1cb5f12852be635f8af8960f15bc5834b1190462c42587c851161d217e0218cba887f10fc42f47cf808a1f3a1eec04507b90f6e02283da99ff22a40068cfe85c3072410c4049809e01241704d0f9936043a686c0ad00e9342e1e1849e972b115c2a544c581da13145ca4d0988be16b41f24433886605525dbc2f105de03745db4d0781ba03540eb82a30e4931960fb8c649a0b17bc36a4d03811a01a408781369a03140c284801699ff22a400b80150f4d33f621a847e99f7))) (q (q (ReplayFast.packedGroup 6 0x171c63b4e1b8d8214d437b4e198ad216fc5c38ae70cca199c21e80b708f9385e105809692f307944bc4e15802a1f2a709c1330272040403480969c230d5c150839c9c1f095457c4e0d8d121a1c18b86f30971236615c88d89c1708341918dff012e1a3431e87ce9c131afc6d84e078cca381605b86669c07184c2c24e018426168a6ffcce314ea260a4bfc20512fd37f604781b49bf7244c6d84df9869a18646fbc5130df9017602e813884e7063c1394df580d6025a6f9c2a517f530d60318323041a0c6c18c8cdd186a02cc0974df18b86276a6f7c063197a04d4059803704792f0e2eb8bc29bdb1adc38186f695ab18d456a4a778912276c3dd80cb018a1a4453b8bdb0d7e2c9256ac5c715a91f3e2d387cf0b4136fe244852f0972041c49389db1a2236fc1d94deb8b6e0f926e2c5031b89320e2e386350b492b5656a8c829b7f1b045b68dbe9bd318ec2b785a69bcf242411e4de5868620a26f1c5ff0b09378634a86971159377e338867505de32543674cdd8d1a08342d18cdd197137766d889a89bb71afc4894d118b8615a44ed8dd30d2126fe2e386351a221a5c54b88b1041a1adc38089710b4a32041c883d9057226fa6ecc50f1b6d375e27987d69bab0e2c172831c9ba7083465c8bee8bbb177419b4dd18412025a6e7c6c11b9b36c42c14dcb8a1e141c67f4dc989221a4265cc2e91971371e6e286bf0c761bda6e2c50916da003400a83b3124d34fe69f855e9b471afc6d14dc395ee127a6e0c015003136fe6d88c1096572cac25f44718a12157c24d84710d1e2b0404b4dbd8a122642535c0d114d536ee06681429b73003400a80170f6d27de4fb88c69b6f00540068017100536d6512885a9b67115c33549a98d0e24144b580d1135136c61e583c91b5f10846d6c015002e0ec26d5c7090c6a258a6d4c67505dd369e00a8017001a1ec26bfc1951afd3696287861112e5368e31d89629b4319d45114d9f878615a42e08b87134a22bc5af84890a0e23226ceccab118d366e2b686909b330f2430a8586965b24dc596849e9b2f18d4641499785ca265a6cac52f0912142c49c84b91b2328546c84d9387b222b453388ae9b2303140714d8f878a128a6c5c6c31b15363600b879e9b170b943484d89943e127a6c3c6710b8215a449289a49b0b13cc5104b8b90da17ec5c5489980aa22626c1ca25109136062de85b9111935fe06c81189af3010402284ba9aeb29d437d86f90a7235ce31c80969adf0104021831a9ac3059c08e4d5f8ad207942c14d5b84ee310a64ac1d5192935660728d5583da35361a6831a9a93033427842178386085a699c6350b4134861a188169a03143c58a4cd78ce219d46334ccf911613244564ccb8d1612542c24cb385da200a657c54b09ae149a64ac5ef0b01313664b839e920f07942b48906974319c452143098912232213cc2790611255613c895496df09e46a44b6d84f2340258dc279195d2bde13c8cb2820b09e40824ac584f22b124dfc279137d292e13c8a4a939f09e44e742b984f20ae2006c2790019005613c801481f309e407c42b384f20aca189c27906252b6e13c8af68ecf09e43b3401784f2005a53cc27914f102ce13c80b294eb09e453a438d84f20e324c5c2791315260e13c8982959b09e4566495784f2255a15dc279057523ae13c88ea924309e4490490d84f224321bbc27906ed025e13c809692672a4c4994aaf8ad218244d243c180ce0f046674aa98d860bac526446d82f212e2030c061078211b42004a2f974a27aa4fec5c313f9285624d8039093927f62b48ba513b633ca4e4c0b1016e0912454c9050ffd13a62748690914b15bc3628d20913b03944c34899832628ba44acb81105a182446148858786128a432c613104921462a284270a91208e072845185ca0c6220cc34f073909e620c885104f235d4452441990460d3420c886504f222941aa845090770f3c68448238832219413c88a5073e060c0cd88990a162b6a0cec2a903391fb617289fc88ab027c32a445383462e82228cd731151113e0dd832e888b118c5b7441984f235e220bc0d301b61cb213cc279113210644328a45082e214213cc27911521064432870b088a2aa43f6444584f222a420c8865155e21446af883b05be114c22a86fd069a332c46e8305112a039450a440f821e04ca13cc40f110a111444e82791045103e2078451089e173c6ac48239a9a225213cc2790c4216ac34986a90832219420784c7079e33ec2ca8ad901ca07b417f834d1076202618f831a881f103c404475b8d9e17cc26dc333073a056436884db1871106620c889d088b103c404845108aa170c2b4859e8833208c20c885105b21abc13c83990d96191c22984550d2a1b3c0ac890505de1b4401389c9069a0d4422283a10eb61c6c37e475b830613cc22784530aad111613c840f088a0aa4638874109b21d6c341856503b5272620c885105b21abc13c8159088a0ccc1ce84db18e1208e20c885104f22cec4544419883222a44e4835b06be0d7441d88a9163622744db88a904f217cc2f888230d5209e42228b3707421b4426b8c70904722a41cc84450306208c44c81a3127613d453449c9883222a43548279081e202456c889d163620ec34f8a9503da272258dc40f1012114416449c98b86335a411c8a90d9609e4323844f08a61c54541855a8833) (ReplayFast.packedGroup 6 0x2be0578695042a22d44ff8da10fe6378434c8539108108560578de10d2a1a644208da10fe6040c4ff821507020c84695868f05d227b210ac695015e37846d087f30d32210410a82d18646040c5ec83db00de252c09a80e1197226143d84215815e1a5443580af0d2a085445e8699108236843f98de109122f644e08d7907b60f0c2e58829128e18242bf4215815e1a545b4880e815f1a646d0859b042a02bc2718a970fc21ff43e1852f05a22a1c4328671064a1c2c0d78aeb0aba10dc23f808f13ce384c1bd850b01c20d243dd820706f1219629786350b8e1c1c6cb8ad511c61bf4343829313b2025a338c69909c6166c6d087e1042a1ff405785690b8629bc54b8a870a5e1a642448b0514ee04040ef8aa90b060e541e488f710c9138e27180af0ce225742cd49bd8e6a015a4aec20d126218ec2e185691b7d02be34c895d015e20fc5d0884492bb138c106867112ba040c1918a1c92bb02bc6d087f7141a26f2271c4e30ce1243e1a688fe8de70fa4376805689c708542cd8da109c61f72338c697042a202c1068da10fde166c338838b10a625741ec8bee8ce3368434b86f30fdd02be34c80af0ce2243669088328ce302bc34c859b152e08543fe890d108636843f082d1106e19c441f490d8f861adc31a85c70e02320415c84391c3634d43334671952e19d4244819b05e2243c3eb42d187ae01bc2e48a2d160e0ffc21a8b250a6a2742057c59b0d6e085434b8671121a1c141c08dab0642327c6b783431c3a0ebc71582d1015e29cc4054a1d941e0c6434789ed85ce26fe0818bd918160eca4c7c68d1be2374a486c671121a138c2cd490d8ce21b2c10a859b0d2e202c4df86f3072224324aec06f0b9225d4499c1d511f1243610683230ad2170c5f7897905a601145d280fb18691bce34b821510160834191859b1c5a35bc4fa80fb01fe1edc7058add104909ce05f82728ce336842cd82150fba1a5c3f786b709123442238c50f0ecd085623882150b3619c438586991b422a5c3f0852f035e2bac5ee8dc688e308542cd86710e161a5c6d08381198a1bcc1908471020638344ce4471842a166c1c08da10d2e19c43858cc50de6368c6dc81af0e160e046628da3131e36c464f86fb0a6611c2379c70b1b460e043f787670a5e267437e86890c7a2b044868a1c8ce31bcc34c8671108a24cc54b467193da08542cd8381064235bc33881031a56257455246718d2e1bcc4588671148622aa552c10317b232f465c49ed8de636843fb89ed141b36842cd86c30fc61b0435f8ddc93db368437987f7137b15a46d086990fc21a5c3f786710cea122434882e905ce0bc43e580d1079625c64e384a08de71bcc4b889bd042a1a6469049bd8b36085438286b7193e19d41c08103064235bc70e8e29143e04ba4b8c2151b422dc23b3c00d002e3852379c2150d2e0d0c41245398a5e040c49642158d3225c410a86f30a721d9c42289338912335a47bc6bf0d82005a432caa90dfe18ec0a1801716da13c23b3c59b09c614e634b88b10d2e2a5c2cd85691b0e0f646d481d5104a14e435f86c10ecd14e62b485390ece14ac24589c10d220b9c17488f68ecf36c46dc86150b0914e62b48de90c02010c1098585079624cc3db42158de625c42cd86990d6e1c0c10a852f0dee18ec31e85390082040c4908ae90a0a143459245398a5e1c0c25c84bd091e01144908ae90a1a00343b342158de6166c35b870311ca1a5c432406182060f5c4de86570b8227b45528b07091e010c10a82130a720ed404b806100191bce4b8859b0d321a5c379886709c620ca379c6f3141929ae22b83e48de725c434c859b09c612243798cd710891bce34c859b09c620fc35b8b69108618d438086ef8c0a3862271c489138215a40818bd9097232e434886bf0dde1bcc2718c1b1c3d28362cd86970d2a28346c98d9f1b0e22c2506c2a50d2e285c45549719b421f9410e832b1b421a5c3f784890b3625c46ca8cd70fed25c66d085690d321f8434b87ef0b3612246c587e3141a041c53587f50c6a16fc5338bb90b4212d43e583110dfe0f2c4b889a90fed29ae6d08b690fe128366d086970fde12242b486990fc2166c33a8e0d126e1a4465c83cb1b11166e34b86931b4228343fc87db1166040c2cd8a6b102a0c8c1068e2d141e0c6405982e70f4e018c11e81e3105d29ae3498a0d1b421fe43ed86971166040c2cd8a6b12bb0c8470e821512b929ae349859b030637244628693169a21c22cdca0d0d2636843fc86971166166c081832114d604ca2cdc6930b3637244624c358646083461a8e309b931a4c2df85690d2e22cc5068ddf0c0a372450981e1105d377e3498ddf118d37262b487db0c0a2e1c4798a1300761e9c5498dc88b37166c1a686931b421fe434b88b3141a040c71788150646083465e8e319c622fba717c6931c5d38c665c83189c5f2dac438459b8d2636843fc8697116628340818e2d0b362052716c323041a0c6a2cdca0d0d2636843fc8697116638b445d8da903aa20bc2b4810309122f6425c85291c5e166c18e8cb913830f2c4e04e2f9b3216043008cfe9c5b1a4c5b488709c57083458d44e3893e12742718db095571afc5554e29875e1bec0578539012d389e1068b1b0489389636085350dfd388e1e58e2183d2161270fc0df076538760d581a5012d261e081898698ef)) (q (ReplayFast.packedGroup 6 0x4dc18b831b0d1e282410484b913ca32ea487c0c30646292c1ed836f14da08741918a6f121e1a3c17482e711fe27041aa884a94df0c8c10e82e5121f1464466890e94db0c8c44388ad112623342d88a170336274414d827310a60e7c6d482e5069a1b8c4c18317013201a407d8abd1665243e4878daa949701040218091012635bc2288396941b16c41e788a11aa9276624084aa86df040c52540c381860dba067c5071a01030e06180cf10d620044ec8a0d1836212440d8a6d05b2218c09282ef03aa15a44ee86130b0a16044308a13077216a44368a7708be1cac02983ec941b26bc60d49d9898613344338c8510c126be1a0881a8b3731fc11640c3935e033c40780c301c2037c3d2819b05ce166a487c0e5121d21964278a1c8b372e9c6a940c3935e166c40584c30a32201c17c8111033615242a28865073e0e8405284f306ba1d1424e87510902030a2cdc9af019e203c40382730ffe166c0cd839f069a16724d7c9af033623fc1d0886517760d54151884f024a1caa4d7c0cf033632444d784c316a628724d7c19b073e0d3428b859d112628722cec2e502060c7449b84890b3a386228bc89b1439033e067836f94de21a2092c9d113b1033e06788010a2e0344092886706de2b42092c517019e04944d780d115a126be08185891642004c00580d1039a387c4374517819e20044d78516919f2144467893a935f033c400812505ca2a1c433836f865a218c17c811106dd033e0678125135e03440708a0d19ae2cba5b6c90510a5283608184891412309c18b49af819e16241f88e0a819f04940678ced05ca2db2067c0cf01be038409281cd1b7e283440389ae839b1af41728103091211446718b55039a386268dc3c30b960fda676cc911016204c4038e149397272c09b4a87820604d409980ad12ad04960888125100233b406880e101be1ee45688c1b10c60be41968a8705ce12242b68e1899db04944008d1b0a2d2b0628c84ac8a2f212453682d90d6a218c2c482f902220fc4433851909862f34313890513a20bbc56080dd03ae0664396851719d9346e19681251002218c2c482f902220fc4543c86706df130c28c89d113b21dbc5438d3d13322f341b786270312145c6a24a878986146433c86b10d662a1c256878909fa2f221f8c10307e122a62e58d1a824b049471480d11152034466b4e29824a38a40818e0a9c5304942c483f11c17066c5d1884f135e214a1f8c93709120f6c25c849d093e137c1f8853d02e604c2092c2e5141a201c06780d1024a038406f87a5033626bc40584891c1638644098e1f89fe296270cc6bd0d21382e0e68e0a819f28344038589135e202c081859b05ca1af406749af8336146426183a110ca0e7c2a48851119e26ba067c0cf126e122402283db093a12e4348849f077a0f1426f83b70ae62cf270ac6a90a32130c53484fb09ea18a467488650c4e24ec0d183a116c302942a44a0d96c23244068819b073e0d04178882107420b745064cd783360e7c17b82f10cf60b745a08a17054634bc5994b6196c2040c6488cd7098636fa66bc0e519ae146425884ad089219e42418485179a189c4ec819b1a8b21443c44b6196c232460cd839f07420a8c65a88a31a8a2ccc0ec8c9113b12d8617c81111c2a0d0441288ff10421464261819b06be2d845604e158b1224dc2448d0b07b53836151872a94131a3c65c8a089c172e9c18e4e018cfe0bba6fec7ad0c5926ee1e785b106460be4088819b13a20e7c1a6831b03da164c33f867d0aca0bc425584af01ba146c4dd4df5890a02f42574df18372164a6f0c1dd047a0ac46efc2bf012d05c60b88dfd072d3776104823c9ba72b6c4134dd1869a1b8c618831a9b93274417b82ef01ba19ec33f82db0c52164c6e3c7210ebe07f26aac4ab0cf219f43748d550b2536fe1a08824957b14e40ea823d03da08142c887b70aca2af26d5cdab1136222c0cd83a110ca0e7c5528c1906ba237a6d5cda9095a12c433c848308921ba4372862903360d7c31383a10a9221445a14da9910e066c5528da8935f0d740528c0f135e24ea139c2d905e20bbc01382d906aa1ad41998ba304e60e726d4c39f06be0d744288b53181e1cbc28b86e50c4e1e3a061c0c3095936861e783e890e70ed44394c4981a231226cbcadb1049364e6b78dd1063536264e5812e96430b942288b21062d361e14682e09a87066c27f8c4d942e27444ec8c4c9a6b0a0c2ca4d2198fe08ba683c75101e533b6428878e99af224c0cd89d1142e0e7c506c9d91419327e01f8df4991f18142e585809857184c5cd47cf852e1f3a60dccb510dd2cbe4058b2f0ffd2f1e47f88ba96db040c487c90f062d2c5e534882c9047219c28c820d15ba19e435a84ad10462122582c2d915d71ad41aa8ba3120a05241994add8a3208344cc86e5069a186418a868d0f9d2b064e889d9150e34f43954aa5833233b2543c9d10cf619e41788bb7095a1d346154a778d6a2cfc1b3886d0dce2f1c5094a6f912e203450ecbbb13a227644f683a1073e28361518b3293db061c0cb872a93b334bc29c49d185ba323a4c2c85512bb0d04413486586be2fa2061cc2b01e6030c178467188922c5a2cdccb5102514e66a182ee89c723fc47c8b49120a285c1a98d0688db241442543798d6a0b641aa8332819f0ba4248810708da033a10ac5711c01) (ReplayFast.packedGroup 6 0x22ec52488c709fe22ec5dd89d7174e20525ddc2d7114e0bc45f58a8b12d61b4439286ad06ae2eea371c6870d8e1b1437149d791761f6c4eb84cd091222444e085cf0786251c24f858301be077c3d34bbb833627440a983a08e4b009c43a80bd0e492e9e5d384ff11752e9e45d82d7114e29646258c5317d62a2c1ab86d10daa07540eb81d90e821cac35586ad0bde1c8c3c680bd0be60c1c46281f7142623025d1c0e1128d2d860298c68949310ac4388065108e29245e34725873a0e7c54a80a104ea1c92599c3a1024a3832572c6211829297e0ee8207048110ae2158065107e21a416b835b151621d462f839d073e0bc405e81b904ea061c05080dd160128162b58de28e7715ac2ff8a5e885710ac60d842b00ca20cc599873a8eaf122c603473b88561cec43384c300ca20cc28c8157152a266437581ed0cf2186425583cd0b1a21ac2d285c910c210ac03288330e76219c26182d710c60bc41778b33004e146454a88750dd606e407780f105021c8455287408e770194215883305ae287c244849f078601942158489093a13cc41984a505ae044443084cd05e2274406e82ef16662a5443a81b917922b92215c065085635a4502442b9ad22d820a9c54b014a1d1439f87570e7604f40a9815501ba10ac03b4b6180ca20e413988310682205a59cc06302691f3e0dc81fe8dc3113422586ea82af055c032883f101a1b84434459d81be0dba126c4c10b6a0f3c63e41f38a32130465841578f9e306c3e7859d10ce0194400883310c62ccc26185191332234c1268a950dd6055c33c86b10d6603c40f984ab08ba35dc338459d80ca1f3c40088330b3a2cce1b28b2f935e21222cec065106604442ce8a9f81a223d22cec489094a127424f84f30b3a0f0c430459d85ae13344e882f11516009c0eb872110ea1d342ce4a6d8ae21e1e1758e1888bb2c4c31587870f6a11743974a4b8a0e36c2502ccb510891f3e03287cf1ad21ff2313c6210c4d26ee37586e90d66189247ec2ed11f92596116893d96ce0162487c5071bb1055e28c8aa511a626644d986eb02ae03c4181828109fa303a3e7c0651ad220e450e41578dd2349c4d986eb0a8632c435886b3060611640ab46e39b621282370c35b18a516765e480f487e3168c2cf82e1838624f2126c1f70b66349c6b68673153d07360508b6082af07cc3c340c38d061b842c8406580ca055c19188711176066c061820d07420a6c1cf834d1c5a27d418a80fb0f4e0b540318de68187019443881571176066c191824d00de07341ee83a10536030c06880df01c20bdc3d381d512c9030e03783230fb604d409c8c9b01f606d405a83f9078a20bc06187a6839b01bc191810317b20fc44b381cc849b23040cd889107b613345ec88b3079e0e7c1a6824d0646034406f80e105e21e9c3408a5112b509360cd85b1099a0e7c1e789d1142e26ec07284af09021a0433e849d05e20bbc2c984f301ba06e43918c9682f331b43a0415780ca205443881571176229c0cd817913ae0e84625829d105e0e7c0928c970e5613fc1a988c7068221720bcc19b114e040c6428489112212e42668a170a26312c14e839f024a24541a6872b118e0d4c2ce885c82af0194438881502ae275c459806510e222ec45386e307be066c1d0839f169a0494625829d192e1e5439584fd0a362ce20abc8151176229c4178103091212e40bc819b07420e7c09282a3053a0d34395815706a614f442e86c705ca0cec18e824d05c11b8e0328871117623042d988a711220f6c2668bd911660f3c51a819b07420e7c092829d0e56146c0b384b087e70fcc1ed46278b2219dc59b4171840a27d42b68d310672074a061c2051bc1019606180650c4e1f4c53686e3041a21a4191817101f603fc3e781830272038448788028f9f2e8c1cf8a0510a905c60b881368dc708343e9832300c601a437180fb01fe200c04b87cf13e91b8e660831905d2200a313c0650186189c37183dd16422332371c32302060fc44b380df01c2200a313c86901860c8c10e862700de1b8c08183dd1579189e45a889711120f6c3138bd91155208e6b184ac8dc701bc19181351296034407088231005189e4e882f90b620f3c5068dc90a3e1b8c02383e907d610940158a2b0b1e164c3138c728dc728341e785b1149603942578c0d0d021b8c1788be5073d292e6e889ca921f37844134823920a374c42a406580ca243c60d41cd929603841d9406581860c8c48787c700ca29b443384c310450196061886b039a0f7443383230a32130c50688610f8e292c07280fb01fe12b40328679166e21b2525c06f0646259c09a894b06df03843dc41cd86460dbc0e683da921f292c4874add841a170c5d289749497030c1918a4b14da2b7459747cf8ae21f3a56ec4c315b92cbe10683230336224c1398853073e28161728a0495bb14640618323149629b41068add0cf619e417884ad01a203940b8813294db0834191810306de283c71689671bde0eca032c06f0ba20ae40328a6c964301bc55ec3c30b9e0ff253bc0df0f6d29be01f813494db26244b0417188a205c418d490f81860c8c525890f13ca0f741ffc06f0646173c4bf83ff07fa0f1c4b08a9301f604dc05a895693cb01bc191810312ce040c244894b137d0736191806f020604dc52589e502e202cc65d894b03992796191806f0206)))) (q (q (q (ReplayFast.packedGroup 6 0x38d26f6c2a7053e24ea5fbc4790cd92f0e1aa864a94ab2fdc3f1464b8d521a4c52a86e7073a26dc3258bc29b5315540b98e6897c3146425842738fe21fac1398be097ef0d043ef4be18fc632d43ef83410fed1ba61ad8be086d31b3c36884311c661eaa0b2c36906660594374436786ce2fdc66244718a0e11c266cc61b1c61220662b839d073e061c61c43678a5637b219cccd90b090a3e4408d871ba9097619c828f04b90cc61b3833104fa1b9a6bdc6150c0200526bcc50b0935358625684ab01e219c2687c6e50dd609dc6074c33840a36a2613c5cd184d228637c868911420c725bfc1a109a215140b58b530a961b5436884290d5624ea5a1c1a109a213fc5bf827718ae1b543688c330a962d4c21486ab02d62d0a5d4cd0f026929be0208a6e97330f2c3d145538dfe154c37c4afd89a21fca26dc6af09b52ba60b4887495ab06b470e8064959f1a5c1e785b10b25298e0ae8d60933b205c4ce8a630d32209426580ed10421b7c5cc8b0b0a821c1c415819d1c2230dc3a2879d159e1b3c36885f315aa2ea2531c489133a0e644108d790e36209c32381a109a20e844818ae915fa039453181cc9af31c1c4158b0b1c2230dc0ce88210326315c1d08d7b175134e62268d390c592676416899d102d2e665cc8821104e39c44814b99822228dc4108825104e03b40d08ae896170d645cc4115873e045443a499d933a2c2c26888269617209c410890316fe0d341a78afd103207343618b0a83a3004c0e88d35927e0cea4cec99d10592a5e13f8d34933b267454b85410dbe35e440b882b104a03b4265819d0326384441083a1073e0d643a2879d159e1b3c62b8c709af3191c4108817104a03b4265819315d304741d0839f013a0d5c1ac88de95ab120c26b84ac959f19e435685250959267640b8a0b069a0d3c4ce86c3103105be2978489097235e45e98bbf1b8a2ba4567855502de0f6c23d8e1715a929863618a6111013a2e303866e9d13265c0648ab704be220252ec68f0d162972743c0ed116129263008a489af731c46bd4e8589fe2842063c2ed018d2b4e1748ad29d0706ec3914e8193261602727c1e31c9d39fe2e881e507862ac273ec1e50c1217344c088fb0b0e0f2c0394e399b6238e2641c20d190539ee346856b1ca139e60ef823e9b9f1a146e74e778a6a36c273ac7890d5a3152739c1b90e3939c65bf845315f939be27983089cdb08241c8831c9cd72dbc2c242b985720b04007800700221e8a734c4e70a7d35ce3068826992329d46b9460b8c163242733c2d705b220c2732c8f51085237635288dc9cc714dc37d4acf8e0e2b3a730c38b0629397e17882d9148d3976286861712e5396e21e861112f539662d585909caf23d44224e5590aa0d3c41f4e538bd60a4431f4e51884200545aa4e4f80f209ba721ce43023d393635b86c310b5392e5eb87a696ef05745bb4e49912624ea6e0c6bf0d82003447b8dc09ae71c1c37d86f90a6635ca49fc4eb127d298653086f89c8f2d0435488a29c8b080c0e94e43813a237a720c34110b138fe6d787dc9c331aec2828e189b5f1fac50e4cd3801e001c3e54c038a32300a428ca1509360ef46d743f790a2334c2a4407187860ff41fb80b100e200bc0168bd49bc71a1c35c86bb1bc52f0e4db8a690862135c5e14e3d8d8a244a71dc73f0f2211a271cc6070afd38de36386909c6b1b1c6d84e338bae38c62b1858e91bb03b446e4ae19a5e034c5704c63839a237a46ecc6311b938be26b8e29890612aa69bc56b1a6d389e1e185cf174725a45d18bd4993b069c64e4d8f81c2363a70cc70d171938361e58e0c9c2b0a8c6934e0d81c2128a705c6210b5a163a6ffc5690b7e284c2bf82151a0f00ec1d847278e4e341a6f7c48b1b62128c07083b50f16005a6f3c6870d8a1b1c6f1cdb109353786068875696c301345b04dd981c2006202ec0e100b9374e34082ee8f6b140436841c185be2c244da86e7050217840e0862b0eca1ed26e8c8b102061fda6e4c20d06392d56006801716a936fe6df881883830b7c35a81c1161135a62e18d689b7f16a42d58d6910ad05c60ef817084f30b9413c4a2d8b9228b2615c1e11855054e13b8152919f2d4c4674c738d2e31ca22ec44d08b905c6173817098a70c8c629424d8d4209326d5c31f1c4d189e34d862695cb1a6c5724ce3800e37ba4dfc489137d30d62e18c3484f3338c13c4cfb8d4233ea6d4c0111bc1357e1918dfe9a7f142469f43c18b920f0251ec0af1479261e1908986920f16fc4834d538b86357a696c2e71aa52abe2df8aae9a2b06ac68a478b8ada1e2a43ac0af10e92a560578a94921f142c4874af18c0a34b2146c28d15e1363633d82f09ad315a44bc4d6385ba0bc26aac5b904593516329865508521192698c2a91a4f065c1d04cd781ca04c25f0cbe1073e23d466b8a8a9a0318445884b9d802a00346c6418b83162e720e0c331038207fa676c0550459335e0ad87249923143436e4c7d80d204e2475c70d0b9a1814475857e98e7169c1e684ae98db029404e83ea818f031c19d4c539ade260c03481ad0271309e304866e9837124408384b8982b01542de822e980f10a42a54b95972a19aa5f2c27f0b212f1e30c866897771ce43cb4ba798fe0472542c1ed008e0902524c56b0b01275e04e801f188510ae0ea8a8480cb10ac4388065108e) (ReplayFast.packedGroup 6 0x5bc1ee8ea51cfa2674172838b19be27d47444afb8fe60a3c45a87d50dc6173472188c119220b344928afa94fb20a453e8b79944a1fca1aac35513792bf63f980d905e220a44ffc2d905a1126645f896b15fa215a147c28f117a126440789ff16d221aa560c6b51a4d2a062618ac094fb0d0442b49bd8d6a001224cc28f117a397c45f89bd0a0e143c6d385ff19ea222c22f856b16f21fcc2798a7d0fae13340c1819b10d60c9424c804707da0ee47568a048933141c2878da7093228140ea81df03ce0bdc54587b101a22a044204499893204e272fc9bd09e639e44148b790fe626f4279828f117a1f5419e886b03ca066c71387d71115380e44d888096f3380c43580d909a20bc416c8b789c0732ac45f80d905e20b6472f4d0f80d23ac41748d5e994b117c65281f30a3213f42a48aa503121894687865493c713fc36a49bd937a22fc4f18a4510ad278e57e89e28acf02bc16c896b0d5e23e427d84f5186e1a0c20681bf0acd0bd61dd802900560bd24f1c9bd117e0a3c45e886b13c60f0c44584cd03363a120bcc35306a205e44b54a1185420e6c5088c1909ea05ac49d49e393c6128a4dec9e31d66203c4de84a10d1620a40f28e02937b37944358eb3051e22f444d83b90786222c53e845f099a0fb4414834110ae241447f8a2506a60d4422980dd137a1caa759c28f117a2da46f2886a9d630c8c3ea806300d21ec453a89f49d5b08ec2bf4c1f853e2fea4f1cc1f13c6215a60fc82901a2387c60f4b79832a0a3c45e889b0742282c4eb82f1033a0a845bc82d706e539e64b588569cbf0cfc42b4cd580c633526adc2051cf1325e16c833697470f0c5d1428f851e21ac4ffc829068622fc52282d1867a215a147c28f0a820e6436f89ff015e01943f9889b13ad0a3e44d88c1051e0b443f98c6381b2183a168c28f0c8e226c50b819b11fe0d3413b82d110ae29141a988bf16661adc38086fb0a26318a168ca1711fe09dc0cd828f1d5a0b444078125192e20a427f8c1f868222fa168c6c310820b941968d5f05a202644568c1f0a8a245427988bf0e022e32307c2f105b60bdc0d08119023e0e7c1d08167013a007c6ad428f9d5a210426884c30fe622b408182d1091212e430780d101be241449f828f10ad183e26188ad1d5a210426887f305a2203c414889b142e066c47f829d069a2ccc1a988570d86183c72f4ead9d5a02bc44d86e89d5b230475688ff069e215c757c34110513ab65f58a1711fe226c45f814b0336054c26188ad069a215c36182d71052183c50f8e5e82a713fc4e88c5702a53aae0f68ad69d531c044b94ea78b962692752c4751a3534ee0c88d3a9d471abc354885706f62302230c4610a953a8615988289cd703944f84b438916125c735465b968623fa307c5fd0c1e369c29a8e250cb61bea74fc6091347383449187b103c2268a0a5c6af069e0b7c0a54e9d85be0564545872505e10cce1b2833295fb0cf441449ff93fe22d40328afc8dc71a9c36884f31d3a0bbc17b82d901a21b8c42b4e9d8d4e1b3c2f7868503aa161474e8e1710ad3a7635386d109e61a1c74dcc23120923b624d8b9b140a122c476492f925e21aa74cc6150c023a4c0068d7b0f613a4e5b78b9a9cd71a2c2468e6b0769397e26688a91115397609287888eb70b64357875a93af064c06c8a0b05e20e841af835d05b60bdc4eb811e9c87226c51280d90326215c505835b06be0d744208df914d20e8428084f9143a30e47214df985ca044426584d3115a222c2448309078638f42848dc38a06370a4dac6950b620f3c6fc424d8b7a1a5c0fb83cf049a2b3c52b85950a3619fc2b285630ce60c1c14180ef136936f61a688749b5b075c16d82ee9ac7034c6b149fb8ad227ea247c0af091e12dc4e9853500c936a605782d90d6a1a0a65fc29f054e1d12248c49101fa12ea4daca3512761d0422c8721009a0faa07ac07514f203d409b45e1997a32fa07ac0ff05760eba05fc3070606059c07a40058662009c4da83330dce17840dd80bf0009349e198802706ca26c458489b50dce02f40dc8248910338446be8c4106b22202620cc3718ae35f449d8c391a4d264673382ee878b1a3c72843bd878a0ef46d6460b9c4e173c59089db03be0eca200c50b110a23cc3058e930802034472f48ed8c223a422ccc3c31882161221ec50b087a2644235849b182236a2200c50b0e06239472e88ed1b7a0d1474c8e91087a26442358c11035a04ac1fc8401008a0f742cc838d0df13a663818e9b035a3a6274dc55f08ee3a6674c87c107193a662f186f89b7b142c38188e5035e36f42ff8e9091db1c0c47288ed067e397474bc7df1b2b289440c4b278bc63a42476cb270e06239472e832911da3a5a593cd950e06239472e80d1164e0bc416b88169cbb1c0c2858e5d0c063a4274bc70311ca142c37d86f90a66178c748843d132211ac0d9808f015a2ca4200859907f12c9e1a288ed132e2c9c37d4e958cfe0bc2749c50b1d1f122c464460b8a1623cc38688e50c1617ec7478e918842005c006801507620ed424d4e8f91e6142c386847511ca18342aa852b105d1f3e11087ce9d1b009c62148238d3a208a528c68f0902294418c4e718c4607d42ca4e6980a638d6153822c976b1ad45da4e338c2a180458a4e3191f22122676c5b519d937e607688dd181a37e42584e178d8a)) (q (ReplayFast.packedGroup 6 0xbc4068803f008203644a887bc833f056c1cf4093800e003c008884b00860b5c022803f0022001c020800f144a1ef417880d10262060c0d78a330f710246048800f01250516114809d045503d60cf8ba6812705142728952808b0044003800f10060114669828f0fa20364262804280cf03a40c68118808b010c16b82f1007e0104068813114de024404583a90369010e03387c30022001c007809305b2010c3d38381093235ba021c0670d6a024c16c87c300221264020804306360d340228a230f7a2f6437187d08127019c19687c3012602440218011000e010400787b901ea1b7c1cb831d05aa2baa0e0c6b50fe503d6008800f000e1ee403387c30086010407a831b069a0ddc0e040f58022001c00787a701ea0b443e987030d6e239430987a285a3004403387c308a21efc19182d088a30044003800f0f72019c3e684e285a3289466940f580ce1f6407a87c7051e1f0c02180410a2e0c6c1a683810fb61f4401f804108a204dc0088007001e06bc16846e3807e010417880d1025e26640d787d288a30b6400884508a2f019c16c87c30022126619084519446334a07ac0f50022334c512806686ef00fc020839f1892241207ac7d900ce010c3e1804106ee1efc191831b069a03d21bbc6af05b200fc3e6804105e20344098818302b22d2459943678a5e2aea147c045008224da033c7c30126024404587c50082010c6ea87db0022003c00382e5063a0dd43dc84510f9a0a3c1918066851f01040218011001e001c172831d06ea1ee41a6828e85a327a4401428f802207065058cd281eb00fc02089ca80cf28743df400586ce21ac6f2828f116a019c1b3886b035e1f5400288bd0e260b444e6898d08f607041bb80d101c223d4420832101e90dde05781c1000a22f4033828f116a0d9c43581af0e260b444c685590a26222c4e6847b1c1a28e424e8075115a120409884c714f5070600288bd00ce0a3c45a836710d606bc38982d1139a11ec45f87d5064a0b2c1d78ea306ee070442b42d186ce21ac2798498800b0b443718647000a210416b88f505de03440ea80270a2e20a43d8878511811ec645f828f116a019c1b3886b035e1c2c19e8bdd1a7e215c6d3896b149213cc44285d28f0b20a416b80af1582203c42b451783aa0b5c14788b500ce0d9c43581af015e1f5410e8325046a08f4099806901ca025c183827103722a9c0ff400585a21b8c45f828f116a0d9c4358067064206bc57788c10d52191c0578a690a2e13cc2f78afd10520b9c0f0833d13fe268c5cd885705e20bbc1e1800501a2174c1a68c5285a320a43c284f3117e0d9c435896b05a11e1645f828f116a019c1b3886b035e02bc3c288c10d52226c42b82d90f6221041b287f28f63023414788b500ce0d9c43581af0faa0c8453c80ff197a04cc06f87b114fb0b9c695489b9052203e1b3833d10d51e1638585330ab11b8e1b3886b0faa3a8228bc28f116a019c1b3886b035e1b3c4db8ea315da23020e0c28f116a019c1b3886b035e02bc3ea821d064a0ebc1a68a79131621040e088c086cf0d9c45f851710ae25ac1b388bf0dc6203c28b88570d5e0b6444d8b49120a05640a78b328dc729f428b885706ce22fc0a5884110520794033828f116a1f54371878494fb145c42b8367117e052c42080671a1e2f0c4604785864632741218247050e377a371c51710ae0d9c45f889b0b9a22f43ad835106a6310228bc367117e2adc1a6851710820e2c53e4517956e0e641b3834b0faa2bec5ba88bd0dc62af428b817f11820e3414788b500ce06b43ea8acd08f61e1457f8a8f0dea14ac5598da6956f0e641b3834b199e2adc420889b0dc62a2c4e88d2f1a9e38541ac8c928dc7203c1b388bf00ce0a3c45a81e50b9a18243718ab11d3e332c2c085030d1a37ea55bc39906ce0d2c03382e5156e2de44074ab7999e0a3c45a8ab70e0e145c4604ab786ce22fc3718ccf00ce0a3c45a87d50a2e23041728c91156e33140d68bdf1ca1333e1b388bf117a226c6678b0b101d333e5ba884105ca0d9c1cc834b00ce2de656d8b7909e62bf25bcc367117e019c14788b514b203446294b7586ce380c45f4afd80ce383449187b095f70d341b388bf051e22d444d8afb0e0e0e2c45e888110812bee1b38a7d117d2af614788b500ce1e141b388bf0faa0d341c68a7d8c9623023c2c1ad0f090d9e7578857160a230414788b50e0620a453e8abd0c06185c1b38da6957b2c1446086b7051e22d438188e494fb2c1446086b7051e22d438188290c1a239215ac2b51a4524be35a82d9015e1fce482800511f1019e53e87f301b2019c45e8afd10d62af4194832b1b1a2bea033c7f301b20a3c45a8abd15fa0cac43582f10cf6241442b88290fe6390c4608d2700ce333c367889b1416315c4978b7718e12af655e880f15fa21ac3f9828f116a03640c98a2505ee23d41d08857108208946fc811e94fb29f445f4b0b986e315c6be8e5c957b337c5bc885715fa21ac53e88bf051e22d43f9889b1c8623044148d27115a132c0ce8abd1082265c07280d916e92af605782d716162a2c0768e1111ea0c1c0dc8e8c80cf0a3c45a8d2707ba07943ea85cf07862af44b485871d32019c2b681411435349e0f2852f17a60f6c18485cf1492371266fcb7910ae0a3c45a8a7d117e2bf4435821d0fe622f472188c10e0e) (ReplayFast.packedGroup 6 0xc9410289f514ea0df452f89891522029c0588a70871b0e344348343117111e62b782e70d210e564f2804517b10e3645c838d101a0e5445b8d4b104e2dac1d0815d112e0d0442a8b4915a90e566b98827101a0e54323834110aa11e445d8b5d0d6e0b4468c86ef19c911e636f86e8872b225c50e88270c8e22ec5ae86b71d5234644878633072a339453c82c70cd611e4444804517b21fc44b78898889f0364500439595ba209a1c6c8b9072a0e342278826851318cc144444f86820b0430686470732215437486df16b61adc7548d19121e143c54786330cce1744022847d19ca113c37c8bd911d11ba61cc80af00ca113e51287f0871b22e41cc8395104e18341c688bb089e02bc0328273112e275a227c0af071a01942b4896f089e1ba21c6c64716b61adc1c646e98c8e02bc4ae890f0d721ba451b806516b60e324aec0af1d52019451b8c110dd20ef2227c48b0a0e28dc50a87570b4a0f5c0628c17042a200a1cac8b915d62c3c1ca8b0713090e564ae88b7015e34c42d5885505b2241459d88f9072a009c06a88f3089e0d341a886f9160218640dc81bf0b212c3e45b88271a621b641a0885505b2241447c8a2501a2009c06a81d50fe228e44558b07089e0d445808aa7037206fc5678888889f2c1c0138d31073a0e7c1508149089e2c02583c353030e0e7a1cac399015e019406c87f0871b0b442b482898df21bdc3338e0702fe0e341448a4f07292bfe52f83ae95e70c845794afd91f2215257dc7931a890e9e19283a7195a255257cc6210b560f3c61889fe95eb18840578bb495db0bac6594aeb92ea209a573c32312f51c9607f8096833f067c3924add868220fc72a8a9895ab2ccc09289ec959b08fc105809693d727ac4ee8e4e84af0bac12b8e44958b12243484abd85d60bb400c4ab78a1e141c5c24007800e2e8a559c00716852abe0038ad4877b001c1de4aab800e341a305c0070c152aa60038b54954f001c7134a93800e37ba4d1c00713450ffe00383fe90e7001c43948d9800e2362548c0071c3929ee0038e129117001c4454a79800e35d23ecc0070fb11f5600387d492ab001c4aa4a75800e2c6a537c007158929b60038a9294cf001c5f8463b800e18ea0a0c007028121fe003887e8567001c15943b1800e0ec21dbc007076d106e003841a92c3001c4b0441d800e10721dac0070769297e0038a788167001c0594a4f800e29d21c6c0070719262e003898a9307001c4c14a4d800e2b3215dc007057524860038920928f001c4a34097800e025a519ccab0fe928be42c833d105528b62858c1094370f445b14411800e11b43e583990822106c20e86df0d262864032446d88da286c3f3446d945e11b452c80d112d628b2517c00709e60ec4251811101c528b6003841d0822106c5878a1b0fce1e9c1da83b7076221cc6c584f30f762a2c36a81d50bde1612236c39908da1f9c00384110836107453484f31d21286e1cc846c94331504509c90f1d2111b606c846d000e1ee406c811113fa0ed41db877313ae1e9c6c588f50f7527fe1e785b10c4233ec0728d4d15c922866fb88a093fb001c1d883b51af22bd24fdc09517d916262c48b1c93d71624729400593f600124f4cd33000927762c48b2893ab320c00249cf9cb600124e6c9d50009272e6e48004934737fc002498f99e200124c6cc73000925ee50c800485930b2400249759ad200124b6ca5f00092546536800487e716241f9493195ba00121f8c3f10009247e6428004920f330400248d99c560012030c061000923064988004917f263c00246ef8dde001245ecd9f000922d67078004915b337400248a598ee001244dc9070009222e46c800490d738b4002485795560012420cda3000920a64bd8004903b37a4002480f9a2200123f9cd530009085610a80048fb728b400247d99b5600123eacc3500090f061e080048fa734b400247d18b12361a3e6ca2f00091f2655480048f8f2abc00247c593fa00123e1c8a500091f0669280048f7f2fbc00247bd998600123d8cba500091e1657380048dd3322c00246e39522001232bca13000919165c380048c8725d4002463f9902001231eca67000918ee4e780048c6f195c0024635966a0012318cbb90009174e57c80048b932c1c00245c78b12247a2e2ca4d0009170e52780048b83277400245bf93d600122d3c81d000916964b6800484230844002420b84160012103c2070009084e109800487af0f5c00245a38c6e00122d0c63d0009167e31d80048ae318c4002456f8ae20012106c20d000915a62e380048aa7170c00245178b920012272c5c10009138e2e28004898b16243e442198b12086224cc5890c7d086e2c4821a88a3169c00244218b4a00121eec5a100090f6e2d1800486ef167c00242d18c6a0012147c5890c8506d62b78004812715a400240918b120f72045c5890c8901162c483da808716fc00240418b12174a01fc5f90cc90046165800f8b9a19ba003c1b50126010c34c82d7008a00fc3e68011000e010400782f10dd2034406c87a70f7a1b0c0988183073e0d342a9808b000e024420a807b008606d416b82f101b21ef401f804101a204c40c183a105360bbc0ea85eb0bc609bc3e04091808a024c02182d7036a001c007801105e2034434c87cd0dd21e9c0488a1b084214246d884a2836b1f1c02182d7008a))) (q (q (ReplayFast.packedGroup 6 0x75c06c89f1023e056c6b18b44814302843b5818b055d064634a883f006a20340fb82d7060e039425d8045126d02ae0dd88b7006a20344138609032222ac05581ed03ee20fc163838f0b960c241e18ea71a3a2fd4346856d128e200c0628c1b141e0c7426f832b06fe0e0429e438f808a2f644b742c7806a203405581f7107e064445582c704420e3c444804500aa2f643f8438f904e06ec45b86090b960f0c61e8d1c858f00d44068191015607dc41f81ed11560e3c0c88035101a02ac0fa81f7115620fc44b83c3008a2f64163438f871a122424f8c1101a213cc4828a6910aa22ec6ea80e50206046c3f842c78fe2055e06c81251712047c08d815b0e5502ae01a880d032216cc0ab83cd0d2a22ac2448827037622dc3048275111202ac3f8896f00aa33b414d82c707720f2c1f684570cd619bc30c85750b2219fc49b80e5060e046c41f80d114da127427086911c122c8a163c489165909d62e583c31d4e0ff40388d1d005a10fa0abc695104e06ec45b860902ae222475385610b25055e01a880d07be02ac3f88055104e06ec45b860912de165467683eb0c320a6c6d940ab808a06444558489037622dc4138bd9107e27042488803015615b40f086091736055c49386331ced055e3c581e11736386c47b8a891b6102ae41380351176055c58480aa8323209c35084bb11120f3c0c8827503aa07a40f0880311f221541638e01159d0b1e01a880d0b660e340dd889703da07dc41f80fb1baa22ec3548c5706d109d62528035101a16cc25d8889079e2334163827507720f94376838e84eb09d401a880d058e1a842d984bb11120f3c41381bb116e18242c285610d0a1a342c786191ba600d440681f7107e07b40c886a1094a12ec44483cf119a31e4257851301ca1bdc18e831911760e8c0ab438f806a20340fb883f03ea07b40c884a50d4216cc25d8889079e233441381bb116e18241c6889708ae0e4c30c8665071e19aa1c9c6a1079e163c606867d18f205a471d872f080a10a421387a1156a14921c7c1bb116e209c1628a4d0cc601941c988a084eb0b1c01a880d044209d2163c1910d42129401a880d0b6612ec44483cf119a209c0dd88b70c122b3c2ca85610cfa18642c28c790772144c1f284570cd60b141638a4d10d2019437e838f149e2d8a13ac6a1094a00d440685b3097622241e788cd104e06ec45b860907d60fa421283b9005616141dd85610eea2b3c0f88a5305ba37d41784191894a00d440685b3097622241e788cd104e06ec45b8609112e1fc402a83eb07d210941dc827503aa00ac2c283bb17a21d1c0688793023e0644234427588ae01541e785b3182a08ac14d8275014a19ac71d861901d6303225dc827037622dc30485cb07863a9c55881d503d210fc62387f0887f0f0c4a343138026002c0714265878601020ddc38d006a203444b8b0a82b30cf44134129857e0ac404b412795220824093895e81570cf442a4035871a00d445b812910aa1abc10e88970d9e17cc2f886d118ae1e243ae86af11f2241406e814d0376076a01ac159006a21a43848129104e0af40f286090b9a2ac461382b50cce10d43198db7062602ac058826f04ca0902189c6c1113105660948855006a21a4413815905b2079430482f101b21fc41928b5a82b322ec45b838d0252215441388e118ae35f42f781e5000a2c7c1b2883f120a209c0f280af112e036406e80d50fe228ac5538395111222ac1e78e0a8253209c01a833d10d104661eb8c16806b02bc1cc81190fe201941c68035116e056419688270d96225c38d8881107e0b94191838b132e2b6c73083870eb6083407f8d5f19ce200c18989ea806b04a441386090b9a079455880af073204643f880650582056401a8013113612ec262821b04de023c21f44bb86461d6a01ac82703ca1734558860902321fc41608159112e12ec4c08323107e067c1ab835911ea00d412883cb100500d6413826f006a10fc40180d501ba02640db8b008977209c03180691006094421f826e8253209c0f285cd15620ee4057839902321fc403282c102b208fc4f48241008e018c0378129008a0c1425d849114ba0ed2182c8890b6222ac4668da0833f0b5c0578a8b05e2067c182475b81f6265a0acc38d10aa1abc08c87f1112e02bc0ac8323107e395474e415996aa22dc1c688550d5e225c16c875b02b20d446204b6390aa20fc72a8d7096ab0e3442a86af02321fc436785ef16aa209c5adc2c11302173469b8069156208fc21f826504dd2d564998854946f0ba46b541bb8376325a08cc38d0326036444b8119022208744138a5907420e7c62b850104ee059c61c88df116e027473f896f023d04661c681110232296451b8e6f12dd2d0e0498ea6966b172c4b44b29896e1bf402282d0963b06ac63e4287850e085a58dc069048d1f6603787d8961f164c0f68aeb85ca398256ec5cd0bf215ac71e8d370afe12340ef8aaa95ab0a0c3164961878601bc5538b2103be079c048896109122a3e06f849e94f315b41db49e98086024c4f44a7185a21be24c2c0930d21178607f85e092bb0f5c248490f8d161612474c6050cad22e616886f6871b0e3441348999316398c04b485194da1a423e6c90f10a11bbe35c81b50ae217b2374c20d101e12343e645fb8ad21c3c16585fb0ae2199a2e8c069026d0df652f8982814f) (ReplayFast.packedGroup 6 0x213c44982e507ae0d9c31b89d3042a06d43b983c115510466139804d1106145c08c82b504d104663f584cb1126142c1eb8489127224dc50a8119018a08543b9426982de013444185410746142c6c789230ee6218c36f827308060214041844b015e09a45a589bb071e0d3441c832313e90e8e34386b90d761f32134c517131e01bc21e88e50bc628642458951068a09a44b6436787ae0f6a0b7c04d0802220a026c16f0b6e01344038273175617bc41082c783ca00120b7c2c7006a013440383df04e6227c2b48367114e0b4438388e302de0f642e184210d0a082c31f809682df1c1c0b7436784e60134403889f058e00d41b384d3098e1fac449840d072617ec1d1440d815e391c431848904e60b1c01a850b1272248c50a80d108d210421b3c04d100e0b1c01a8273089611240578e4706ce218c1c7883916821b8433c86b5069a12ac427889305ca1fb44e58107145a24e401c80e286cf02bc1b343a391d638646d842c7815e150416386df00ca0d9e1b38e46858f1334224844707460ee41638deb113d0e8e026880704e61fcc41042c7914e13340268807058e09cc168844b089202bc34082d905ae12ac4278839112608344ea8ae3096a3752163c4cd0a4901361ef8449088e16f416387eb09760fac1f2804d07450d9e5a086b506cd0e8e05783b90806112c22484f5114e13ec01a840d09561a0424282ef03ae0e8a27dc0af0896112427d889309561a04292c44b088e150c1568b528a3b112c22388da89f730442798bac89eb112c22380af1c8e13d401a8b410a862d4c33d82ac89eb112c2248a2d0a16224c4ec849a897702bc2238449058e1fac2de83df04e6133426380351126122420688a71c8e142c49c8923142a03443b9846992a22414427440d815e224c244852f09720394081883905ae21d4183834d081a227c6288b58881b14bc3838b28858f16f416343a397fa0eea156c14f05e109ce2018449088e09cc2b282ad006a0e8c44185b1099a0f941f5802107761dd44e88a5287470e8c45382730ac211342248447015e0f0c234889f0b56165432885ef19ee161440381d503ee208441c81e903c21dcc47c848d1b16213a156c2730ac20ab444f840d08d320843048ea6881b09cc1d188a70cfa112c057804511060c145e98892855b09cc2b2867f081a218c15682ef05e2009c0ed875901aa294a206c2730cfe103451187ea884b23d4177802703b510362d5844d089202bc2128839081a0c94234440d884a20e40d783a3114e1c2c323840d0a660e1437e83af0b121afc37d446998f6201a206c40d08d203946de44698746229c139867f081a0d344c5890b100e287c68a440d881a0eba212c1af0746229c385832115de25dc206c2b310410e8e1398677015e2d021c9c0af1c8d0ad61a1882084e702bc15a889f0b5609ca1b3c33f109d0ad615a8807089a112405782730b2e16c40f688830b9a0e8c1c98366874700d41d187eb09a21fac01a844b088e06542a4440589a22d5a1d1c3a3058220821d1c06f129a20821c9c5cd12c10e3e1ad86e0871b2894427436786ce0f0c7528509182202421b3c3c31d4a271404884891b860c2215ac0af0b6609ca156c5b3015e09cc2b082ad113e16cc22484471042182415a87eb1d4e220c163c4d3175d0ad6156889f104218242d98449015e11342ca81f7107219dc22586e5114e19f41638035056a0114441830506ce224a182c4c718f10ad6383860908ea172c33782b5149a2484299855c858f15841638ea711050b1e33f8449088e13341f5822105dd0ab62d9844d088e0a9432a4273889211342c7407f89a206845a983a100fe1b54368854b0d5a10a432787aa80ff068426880af16a6183c06d8d630742240c13b84fb09ea016c73a8729081a239c5158c450f3a1db43d981b9055a18b403f809d039a165c08e84a90a4d016e268845309ea13ec0d08b530742240c3078e75142230e406d873500b6298a111c603116906ee2a58545014a14520acc45909f6152a032c0af00ca00d40ac87e510e2218c0c5cd6309a202bc6bf8a2501b20654178811f05ee23d433d82db003e062c5a28519133231fc69e877083172ddc28e4159806a05640adc1a109a22d4c6314159815e019413987f882af15ac2cc40ab995632d43fc40358156209c0dd88b7006a182432b81e903aa2bb457e40ab904e06ec45b80350c12195c021882903aa02ac70b8afc8157209c0dd88b7006a182432b81e1008620a4555848d130900d60ab88ab037600d440685b30d2a22dc44b80ab10d2056c09289ed053a07d4114839d03aa0a0c2ca8591079e158459a8888815702ac1c681bb116e225c38488bb0d52056442a890512d6238421882d918ae05342ee87aa82b7055c45580ab071a06ec01a880d116e209c365889710d21c5c1d0839f05460a740ad818b03aa087c0ec860903220bc406888a911120c1456783b9191106462d986950cf619fc4d680b90d9e16443d484310bae17d20c5c6df071a055c4558695112e23e41778a8b05ee0dcc34089ad01a2059c0b584f3095a128c1e188cc82b716cc34a822504460bbc17b867b0cfe0b6c16e89ad003a1b3c2c8850109f231720abc897006a203425d8889008a06445ec87f100aa0e3c0ad81f502ad056e01a880d09762224022819117b21fc402a85b304560e3c17c84a503b2)) (q (ReplayFast.packedGroup 6 0x2a5c1b9400f853602bc17c821d1166024426188550ff22c8444883cf114e22a436886cf0cc617bc68483e5118a115c00748a9879e02bc33d867705de0bc41f38acf004e37d40dc8dc6914f1aac39d86ce90ab02bc10e807f105e1aac61b86cf118a1cec73f88908e7717642eb88688157066c27f88ff142e02ac36a86d104ee0e5435588b30986301c0dd430182de215403285cd171a372c39d89c50ad60c0424a869090ab231452382d9120a20bc4ba81e511f2009c5128b071a6203543fc8855072a2a9c1a888b31122147439081bf03722b3a451ca5f14fe29ba450ca73020614c44ab489f850234e244cc63f1bf9225e3b5887091270c041be4663805610b41dd83950eea22cc04886631642135c26c854f112100ae015802905ed22261d186dc91072fac62584e9053a0d5c1ce430185ce0ba43d3404986020c1c1ac8048910318846068ae51ab2165243dc12509d11f563ea80fb126121a62d88bfe90c70d3c0cf4855804e0e741cf82a102921c5c741832e8a07144c22b8502886b15fc21a8664909f10f445c483f8a2610ec26689349073100436e4827898e14642ae482186a62fa225bc43b096d20361eb84e0900f29343354803835206c404b47f182de2e3208ac35b02291fb623d80348fd7022c3edc08f08f91f0e157822e8dc710ec37d45f98862175c34e41c5812615c469b89c50bf21b142f687c30816071455545e1811a178201fc03f08f612244e080430a0a248c60884f508d61e9c6d8809704221b8a01fc04309f600fc3c94575877a06c40d485748fb334dc6e647cd891612d446447ab87860c244e28793880a12d467f478f944a291a3c0c7810f3900fe2b8803e8f1b1de42764789880a12d459247859472248c5d440a18c320dda026c04d01411dce0268b0a833f01340cf4771809a275a3b6c04d19491dae026888082a701340a94567809a159a0bcc04d02f1183e026860e849b01341264747809a32fa3a2c04d1bd90da602683688e830134598473f809a310226dc04d09b51cbe02688e68e5701345b04729809a237a38fc04d16651c6e0268c0e8e33013450e4717809a27b2024c04d00910aae02682aa8e27013462a4711809a31a2386c04d18851c2e0268c4e8e0f01345514703809a2fca370c04d16311b5e0268bca8d4b01345bd469f809a24ea34ec04d0f55198e026871e8c870134394463f809a1e3231bc04d0f1d17ee026872e8b8701343a2451d809a1d02044c04d011113be026873e89db01343c444e9809a1caa273c04d18e111de026887a889b0134515444b809a28a21b9c04d06e5070e0e182188823103427d440b8012004c0f544098592083450783d88807083446043938b6e20120b0c1610e4d0bf628784a085c32c5400a8017001a10420c5c04d031509ce482884c82df1b5c6f141198cfe0bf42c9408788ee0fe2042c4e709d1020e27684ef0d21018623b81b1006901360b7811911462e8408c88a3089611340268ce9114d01360268883078609cc2e084e5012605bc20584090806021c04280830726130c2688e490fd60d9c3c287db00c20b821c9c119114614740b7c16f0726229c1e085c28b2f06bc099416f8b8617ec2cb83c30b96271431b816f080a25241df463789be139c24d45fb8b2e170c2ee84750786172c28189c5096a05ba2eec40d080a140a2e1c89f009a09cc44185c3175616e440385c103ca20822e1c04d110609cc2f785bb89ca024c4d2439382320e4a05ac505016a140a2d7c43b177d165e02688828b131a4c3724575812e0aec2d1866c8abf1a7c560455d8d3628322adc69b15f115663528d608aaf13244da43318d6a0cc20b2c6b502c9155610e899c860b1a841824551882638e2093c325024d153e3508c788a9b16bc73845418b7639a229ec69d17c114ee1c58a608a670c9458e4531811e2aba297c5cd1559019638780648a5b150438b45118a821442295c5410e3114a62a0871a88fb150423e45258a8214f2286c5410a7500d62ae80348a17155c01a45098ab600d2282c5590069140e2aa803489f7157c01a41ad835a00d20d8c1b10069069e0d38034835306a401a44f58a5200d225dc505006912d62818034835f06bc01a447b88f600d223bc477006911d623a803488df153401a446b8a6200d2234c551006911262998034888f14b401a443d8a5600d221dc52f006910662a78034881b11bc01a44058a1200d2200c50d00690f6e235803487831c1c01a43bd8e2600d21d1c50b00690e3e3868034871b1c0c01a42b58e1600d2134c7110069088e220843a8233013444182730126139410a811880cb1c043868064842b17fc4d24119823201344418273012608542e083c3134a05bc0ea89df0c261aec24580d1006e07ac23c88ef10710856308863482df005c00a800d0ee5046608c803504e60134441851702de20e415a8863080a1fac0378215109e0d3c20c829b152a2a6c47c4215809a220c08c8035056a218c20287eb04e601944108223042a130c44983d70fb6123c1de421583362d4a0b7c273009a220c28b820d02de1f6418f8cf9071a1faa0b7c119006a218c0b7884f04e60134441851711f210140ea87eb00de190a0b7c11900ca218c01a827307160b9457384050fd50466139804d1106145c2258449015e05bc08c82b510c60e3c5a088390d4e19e435a820d0956) (ReplayFast.packedGroup 6 0xce2012c14b0fea03640c98191102200945058a411ac60bdc178834d108606f416a89cb01ca045c00f871c804b052c3fa81911022036417b81d5004a16c444687cd00fe07bc345856b15ee1014464402581b20bc433f867b05ee06f45128d631482064c05783a10d9e296438e83e71416315c2fc801f004a164408b815103fa059c3af8755027906460a587f5032603641da82f107420bdc0ec821f03210ed60a587f501b2064c1e98a2505ee07542e0888d13e2134c1d0839f02ce1dc4151829d06e5052e233814b102236041e9884310561c640928c57118a11dc2c6809308c60f241e58a6d1b821a442468495076a2a4c0f082131591118e09284770bde118c2c2458d815e22340228bd9115e131c39d83cf09da162e217842907c9052e233858b1c1a248c0a5801901a2399444680af06460b9c10289ef115e0f641648a5905e216c41e784f90cf60da22c5c467111a0e6405784f3080a12d45c283d310860c8c2c585b1072a22bc1e78a690da225ac4628677161e21622c5c1290bd2100a0a5c467111a0e640578e0d1246128c581849d12a628e44398db1115e131c255884305ae052c1018569846a15660d6853d834e025a0a5c1df17ae052c42c44ab864604a410283cf14a1129e03789e509072c8404887d488cf20ac23381e5154d119e40887cd0786049423b85ef08c63a4c2c2836517a1118e0ea81e119420d9464c436d86da07840f4845d891a0ed2210c84307a70b5c54582f107a6218c42c43d3804e034406a842110221c741e981b918be2312210c125033e0d5c1ac87170e3d0f4e41583d30682230a1e9c21d0e3a29043fa8699079a0754553888d105617bc163804518ae16c40df81b9159e164445785f9107e249a1e6c6d508ee13cc39181b7093a248c70683b486db001c1e181e106d7127c1b2c0df1bb10bee23a84fa856f12343d841ef8b9e2f520e6c3a3124507061b281c081eb0d6c3254003996a0224001836506b621bc061c85b067a20b2051c2b715210226001836506b602244d5800306b60d945978003069a0d6c1b280c301ea028c0e6833f10b215a454682fa839b07343f240a389861a6405180c300060dac1b6851903dd073619f87e28147022407a80c300060d941ad834d0b52028c0ea81cd0ffe1f8c42482fb1b7e216217dc3250e1e0b2c48e89e715990736001808906b6030c358833f0399089e436899f0cad07364ba881a8147000c34c84c30a320bec17740898186000c1b5836d0a32130c34c82fb014616e42de81cd09de02242ac87910f6619e45e6862b080e119c2a182ad0a91073605186990986030c0018519039a31fc1e68bcd0cf212b417f8226879b028c28c84c318fe073434c8003018616a430c83d3044f0f3411343d383da0bfc6008420879b07542dc85a917020abe049858081471a6426180c300060dac1b68519014607be0f784631aed07be28c876d0ce2156452b8bf90c3a189458984fd0a85028e1e684c30a321a6407a80c300060db41b282af0b360bfc0f784ad0962121424180a30efa2a941e940a38eaa1c8409e8027004a35dc0518150855f146417d836b06da0d6c35284ef0ed2117425384ad095603bc17f82af16ce08b439083e1037e150c34184fd0e35129e27484851a5d11761b6836b09de1da4398835b0ce214f417f82af12c90f36001836b06da0d6c22e84ef0ed22d44001836b06da130c28c869908ba030c17f84ad096212141e6867088bb146426181cd1a410f36001836b06da0d6c261872b045e07340f9c4ef173d03d6061800306d60db41ad851909861a6407682fb095a12c407a83070cf2121424183cd0ce213bc0f68bcd0ed2186421085a903e6015438889f10f3a009c3e141f38a3203b434c84c309620f3400182fb060e07b406184ad0cf22f3430c84210b520dac1b680f50ce2120c1ad845d03e6189421882ab0dc111762a980431021030e001851909861a6406180ed05f612b425883070cf216345e640c380061464261869908ba07dc2d984a701860bee34082fb0959030e0618306894f146433e858b0955030e25380c28b1719dc2c58bcc88bb000c1b2835b069a1464261845d104616ac17f862688bb1464261845d0ffe1f8c4248859064a0b2c38783af0306151427987f08d630cfc400445d867e26ba0ffc06f0271000e601851909861a6446989990dd626cc07880ef0cf21acc3588619060612ac0f68281079a1634210845d0b52150c42a84ef0112156438d87310ec610b41f6872b00ae000c0ff48558a321a6426189990d661bac35888d301e226cc18182810cf212ac2c6845d1aed1e7622f8cb10c4a10b41f6459b8a3207342cd46e9877a06bc1d741cd8a320732331c35b033d190e1518bce8897190c3ce4301905e0cf442e42d38c122292074c0ed01d213a4225877f1435013e0278e348517019429541a3944a0cfc42e40ab80de224203fc5cf12d1003e0558689001e0834201897b19d617a41a682971206190404b87f900d2222a007c0ab0d4e1a241cc83010a5a231c057821d0346003c36783950ff2240c03f834d0ac6175c5c140ab873202ac09441a38b5616c446288911cfe20ba094c20d101e100c2a986e9117e33ac246828b057204a43d882d281570c0405588c6801f02bc17c88b30122003c42a83a1073a1fe40d1818f164222441e788a702f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e4019805e831f13345218c1902ef22c40328024827f04fc03cc06300d201e43db413f864604e40d6809700fa2092007c21d05f2039409f800f0646006c06e87b705ce08147308b6c827f1a541e784c7095e1a0424282f101ba05da007c69505f208741ca88b3079e131c4e8800f0f4e04fc07284af02ee1a0406e82f0827f0c8c4b3400f898e27441e7869506460be410e801b00c6003c0bb80e5025e0344178867f05b604fa0bbc69517823034257828102ed003e26389d1079e1a5417c821d03060e841cf834d04ee003c0728bc1095e05de6e3868118e9003e34a85310646364c00781a6827f21a456782811b8d04ee4ca8389012d02a601e832305d203ec0548d5f01be02ac42e890511f203ec17480bb00320c8c17c821d01ba0e544a288b3016607b40dc831b1b8e05dc138839681672b3c2b2871c81570ba44ca809707120c5a054c06901be03ec174832301560c5a01ec695007a006443080fb05d20c8c06f80a91122357c18b806901570d346c440a985d2037c07d89450276006443083230dbe0de442680f90a6204fc4ca809680fb0ac46ee403d8156224403e81bd007901f603180690f3e01e61738d5e807b0c8c03e8209040a1e7c070803d1936025a01ec0e1079600f403c881e80fb02ac4488323047a01f43cf82e713ea2b5c6af8e6101660afc13085e51bb62e6c24b813880fb0c8c11e80ab112203841e5803d0152357c3468585088609ac03e40ab803221840c7888d024e1a5419186df072a221c118879f00c6038459d884d027214c413c81ed041202ac29e42318032218459d884d15b6207a0c7c647043a25040c741bd86fa0d943cf418f8646244440f818f0f3e08140ee823e831f018c66d4127864616a42d585b1111a049c4c0881e824f049c0f2881e824f018c053879f01f60ba406f8945147601a4191812702ee08fc1048096824f0ba419182b9046633aa053c32305ce08146ad8ceb057100660c78019024e08ec05341278032063c11c8323024e01a452f810301f6039411883ff012e00bc03781bd0f6e10743cf85b1079e131c60686190532099c67c826288c714fc26f8a5f08f613ea1ffc37f1959063e00c818f07fe118c0f287a2897f06bc37483bd0fda297a231c1df00310ffe0f38018874f2f0444f8c0c874b06bc09c418f81f6037c0c7437d83ba207a1b2c1e3103d063e191895f152204ba093c019064608c40348a5f0635028e06f84628033028c0938323026e063c0518019064601a41198afe862301bc09b4127831e082400c8126831f0064191818f12aa0e94656412781fe0c444f380968157146431340a38146049a00cc1bd00320df41048a91097e02441d3820506ca02ac1ff88b2897f0c8c08185d111450ffe1918bb10de203ec23140ab86ca0df410483a71522081400c84bf015603ec1ff40ab86462ec40558136897f0d940de837d04120e9c548820503da006419184b701ca2ec465e80df0f4d12de26383cf0b62119e34a8bc086cb06f434a837d04120e9c0f6832308ce0d9407280ff0246255412385a9096e0f3c2638bc0896f0df41048365074e03ec233820507ff06f407084a501220ffc3cf436586fa08241d38a91040a0c8c09b8cbd00de0d9406f879e86cb0df4104832308ce06f41d38205098e209c1de855b06c9119e1be8209074e2a4410280190646119c09b8cbd00d2228c53b446786fa08241d3820501f6040c231c0e10f6d0e9e54883230a661c94099437d80320c8c1d3823d00d20df2210c51910450f4e26f850c86db045c4394019864600641b6823d024e0c3c09b43b581c21f9a1b6c01905ce0ba41918955034a03fc1b6812e807300e4536436d857a03843d14019803208cc53a401985d20b9c031806914be01bc3cf81bd0646049c00c8af30dd2224c41383950f6d0066191806914be049c1d782e905ce018c172884b00320db43d382b50e0a29143f3436d85d201bc17380630f3e06f42d6806914be0114347832306aa1edc081831b097e07b4289862686ab16b405783cf098e22020dec323041a23642df88d906461f54034823b115a18ea0c7c323047a049c0348afe82a7128c67e808d016204e4098892314720c84087415196ee0dca012c82b004a230c7208025118605441d180af05b223e448280d10eae2c0c5af888906aa2d720a8c025118602bc0a8815b0fea054c41583d31086066c50b88ff04ee063c40881bd0e3d063e10e85cf0aa622341ca84cd115e063c1e78c6d0e51063e5f5818f10860e7c1ca816702d631bc4574153804a230c0cd8a1711fe09dc0a988110e3e20ac0dec8211c81054e47f834d142e0a6c01288c302a620ac1e9897910861a341918b1b1305054e0f2882a82a316a40a9888d02a21fd4003836d105505460a884c303230364307415382a212941ef85bd0b620f6440882c90841054601288c302de22bc2448151111a36042d88811101e10820a8c8af078622f418485b3156e20442ff89c2804b00940c882ef03aa054440880250cb613fc0cd87f5154e223426686d1074223fc357815302d624520a8c3990d9600942948151111a13341e98843037a1a9c35486af118a21641c586fb0a26066c48a41bd948600920c8c67b14850546415815109e60f0c012865b0fea296423180d117a105460128309115e130c6a1414b891212da08bc1e70796) (ReplayFast.packedGroup 6 0x4c1c087090df6144c538860703a23a9c6c5881f09021224182882483a3004c172870912c61864646838114e21bec02c882d015e15840e8822f047609e665587de84d723e4482896b03aa0344279833884c71b0c4d4881884bf1c2435f8ca2845f1c2453886e31006101417d882510d2207a03fc01307021c2436086fb087a016441684eb091601fc522881880ff0e0438486fb05ca362c0e8853a80b3004c38486df0d6e258c31980f8802701644158013103601fc416889502de01943f8888909e6143c283819b162215ac753881f099a3132063c3cf0b15026e2e583c31192363c4e2894709161544588407f8d960d2a02cc01310362df42dc8059045e07645b5822d04fe2e5c5a689d10e461c5a02cc81b00261c64009881b169a026c5b5815d16fa16e417c807f06e609fc141822916ce075c02c8d63169e01543908afa80b3206c0098b7d0b722dac5a6809b02ba0be403f83730506194c2f7827f0452075c0ea8b67018e207c02c87330e420b7417880d1047b0f0c5e88584818f004c40d80af16fa16e45b58b4d0136057417c807f06e609fc11481d7050619545b38819105e0f8c1f0859513a21c843a680f301261b0c1728d8b158a1204257882480ff206c0098b4d01362dac0ae8b4911f2241427480d51a5d00ce2c78593050207f2009c0330fbe0d14172801309a2132c2698825103e122411e40138066004c40d87710fbd004e01987df068a0b943fd881b105e0e2c3618263002601fc0f3846d091a362c6ed8579018e2f8c12f82911baa02545718ce7020e33241e9841880ff1fec1a28033105e098c00986c307161f7c172807f1bb609ac0638be304be37540728107104a09e41488d2884f3132c05784ad0d02288a063c0090676031c0a08dfb16220bf41a5426b84c620ac3fd8345105e1b0c019880f0b56362c2b082e51bb6004c1c587df05f21e8c00d826b15c6339c13c825f1a6909e604a8e6d021a389421d800d0a52143c50a426b815e186424c859104e2358c6e382db18e901fe3fd8345006620bc131801305ca02bc3458481091a122403f87a3104a207c49483d907960b242c283cf060a144c2578ae301ca39b44ee4013802615b40ef820517ae362c03f82571baa12241ec810d059205f424c8ae284c70d1417287fb15ba0d2c07cc82f00ca18146d28d191621028e32d87de80670d1417287fb0646098c102826b0066028c417875b1abe1e8c1668cd481471fec05184a7103d028e13587fb04c6082410281ed068a098402f8323104e1564567856101f2276c3d1403384c607b43fd805f094a0d141308091015e20ac2d58033105e1884313859509522c8405140338ff6098c10281ed00be12941a2826101220c8c172875b1abe265c3d180e50066028a135c26303da1fec1a2826100be0c8c2e785cd103e028c41584c701ca265c2ad882e84c71fec1a2826100be0c8c1728e61105e098c2e785cd103e20ac26389fe84c71fec1a28323146e09e40348cb712fe079c3d142618646154c1068a3704f21ec465b425d8ada01fa11ec7cd061238f42028b1084770c8400c8a9104322bcc1ff82ba84730f5c2d2892702fa1492119c5ff1a0108c626483cf1c5e12bc2a7863f01d61e620e7c82f0c4206f45e6882482ff1b6c35c88570b3e174c37b817f04ba073c2e281c9103a12cc1e983a2837b040c5ec8489008a302c25c8cb9140e27bc450829302fe327a0c7cce1132d05d615a817482ef0ef40bac803075d05ce0838936827f05d4278413b863e0dfc52f895514b504be0da85ec822f059427440b7810613c2011c4f700461512056c6110bfe0052055c3b914d5028e02f84b7007901f63b2863680f30cbc33d833480bf003c03c834d11fe017a007c079001e040c191807d141227bc104820d0146255c04b831102fe011455d40a380d206b409b407d801e01e40818323197a338c0d6830b12ad01e60078103072a21aa02fc00f0646040c4b3801900be0dbc00780df00bf0c8c08189670032017c3dc82e9150d017e08183231671003e007806f0905003e1ec800f059100ce65d80b707f5003e0198019001e219a019c01910ce22cc5828853064600cc07d80df01f204d405680aa806722cc0578b0510a60c8c01980ff00be1edc0518063027214c41c3809680bf2c146cb885280670c8c019895b069a0e7c0c18137026601a406889050276214a019c7b701462ce2007c3950dbe02a401e81270646017c16c803310a6003c4cb405f8dbe02a403c803d024e1a5419182f101a20bbc0ea807d142e13340cd88ff00be0a6c1a686a70cee08f40f685910c321bfc37c8513183224540bb407d80f20c8c64d813e80bf1b7c054803d00be357c17387b70d121a3452782f101a20bbc0ea80790646285c521829b1162209411e807d061e025c097817315861bfc03289dd1c45017e17880d105de075402f885300f20c8c10e8099011a04fc5838a17033623fc521882504ee22c461986130e521edc6eb811680bf01e436f832305f20cb4172899707161b0c6af80ff013204fc50b84cd033623fc521829b04ee22c4123837302d630642a2818f004a13cc37c86591d5100ce03c869506460b5433d867f05b202e46af8853071639844fa81ed0f6e1644361838b0646186437f8ce70066066c38b83c10c460092019c51307420a6c0c781ad08d2)) (q (ReplayFast.packedGroup 6 0x205c04481c313be128411981f58d162a342c2408982de073c4128013102e070c10f882f01121d5c11981f50db9087e0e1849d07960ee403f882b0b6e073c41281210026205c246848b0f4608cc6d88973071a1c1422f881b07ca218c1e7881904b6174a050c5ef0af615dc050865083eb09a440d835b0026067c40b407f83d601fa0f8c513060901fe41681cf07be0f640e1864700fe010c251895307922734588407f8026205c0e7882502421a642d883cf00fe315c45381ef8b161a720f5c0650fe1071e0e184a2824313340f583a3105a04840e3882e83d7131c41281cf8912070c24e41c7899a13cc1d18b168387004c54f88168243131c41284d30fbe13341ef8013102e10ec4938045038620ac09082b500b1048621d81210b42167c2ac8505080a12d45884121891210ec25c8e1b0dee1afc588840517b6048428241c388760f045df82d10bba386c58841bf83aa004c40b8699037206fc0eb8a950b221fec2e6834d0c3234dc6e786f8831b155c41241838abe23e20bbc6ab0d5a13b20bac01d004e08aa0b2c2e31ab9041e32981070ca104ee2e7806f06222b2c12140f18e9a0a9c10f851d017e03c418340598ed6206a026c6990b6624aa00dc5bd16c9004e02c801b00260dd440c834d125e20ba017c20d0a2e04ea00dc01b105600bc416806500b220bc02680db8fe2172c1e1850f0a0e2714588404d8026207c02687fb01b60c843ef816f099e08ba06dc81f009a20ac009839901b60aec0b287df02de062c1174165802606942f040db8ff6019400980af067e0ebc40c818305b2036c3ef81af1522133413889d105de34bc0b287f109d213cc23040db89a6113a026c01300320cfc74b402f803620ac0098399005e253c009831f0d9601340bb83870691013613c8012805f00bc02c882f00360132064c4890471013641585ef0ff61aa436580c9031a01342e583c31d4e347c2c381c703d62fd44b8404d905617bc0ba86a9015e207c02280db104a12245ec87df09a601540e781ef0d3a17d426a87a9038620640268e3d03aa07646978db10172121c586858483df10bc21483ec839f122435480af0bae2b1c37241c395c223e206dc4c7079e1cec2c5869d0a3e38a2026c013130e1f7c2698055182a08ac0f681f103ea0c7407289f1023a036c0698723009906360498b430086195c2bf81d5081623e44d1881907b2385c56241758b7a16cc5a1881e805f01644db882e8037016400d882d019200ba083c0a50555032641682d50d1e0ba417382e50f4620641e58d8512d500be08380af105e05d4323802f0c4203240f68d650b2a16442b08691091a122c2448825079e207c1e18cf704d616143e8881913f6070a064c621020e004c1cc82f9062a0c7c3fd80c90be60742064c6a9015e238456f402f905e004c0498691158a12042468825005e0c7c19087fb0fbe132c0c6831d01ca0324086898d012a19042f585d5067620646d488f9120a06fc20b8742831b123404981ed042635943d183cb0b0a347c0ea84e50456015440f402f81262b144128691091a120400980af062a0c5c4bd81ed042603943fd87a307962a046b285851a3e075401b802f09ca08ac1d2881f00aa1f7a083c0130b7216ac3fd820d063e22fc18a401b80b220bc0ba8013015e07bc0ea822f00361a2c2458489046620942c08585098616a41e1876d103d006e009882f02ea08bc0f7801b05ca073c40c401b840202bc00981070f46006c34889850ac216ac310859103da06e418a831d063e0c8407287fb0fbe08840fa84d1023a31ac0c6870c820f004c1748691130a15842d586210b2207b418a831d06420394083882511961082100c2e71b35073e41786b505b2075400980af05f228943ef82f10642006406a87fb176e075c3af833102ca073c28e85c10402150440f422f874609a436e833f046620642458e9a83df004c47c833f103105d60b786a70d0e20b40ba82d918cd05d60ba87fb105a206436386c51622108c0e841758d12004c0578019063e1f7c4bd83150b5618840f680d91d2a164202cc013070201644158175045e08ec34486b703de344a11dc01300321f7c11d8d9483df20b435782d900260c7c4fa80190fbe0874057897b062a16ac36781ed05e217bc06880db01a623e44b581d50e3a13cc0df836d03de164c569881f04bf0f3c412423b80260e0418f89f500321f7c4cb833f105a32ac15a86e3019214ea117c17500b220ac00987fb045e206419f8773105908be4158013045e107c35f825f105a1abc36785ef0ad608ec47c83c30796075453685811bf6010424088410ace0ad212fc6bf05b2004c1c0870512c6215c2f385e305de075450282650b0108be16c86df00262c4424586c1045e1c142838d19144215dc1e58850845f122c16c882d0d5e319a0bac413082a05d435b86c3105a097c40c417580b2004c0ba826310320cfc416822f04f3006413c422f8026098c40c833f105a01644158423045d098e20a84130026097c41687051b49097e6d8823a82eb108c20a841300260ad46d28db1105a05d440c823b8d5e1b3c2f7826a82eb004c1c082b50df611244158175045f1fec0e8cc57024a30dc276417587020c7c1c3895502e901fe367867b05e2034406e80d901aa0f343ef405980fe004c12f8b1100b220b46d8860704c60744135881883a3) (ReplayFast.packedGroup 6 0x141a08a8d10920b64067856b10c20e8c26684f30d3216142c083b90b522b4451280d500fe12940af845f07ca35442a1415f90da089c2e6880103ee2edc3a680be80ff16a443084cd05f2219c1ec800310e201fc43682270b9a0934400407f899a01fa0aac135184623d209ec6d7152904d60898861021e05bc345868f091a122c09a86dd000a0d0471188490f720b6403289d105e206dc3c581e110da037458a872315922a2c0f68a950e3a150436b4135891a043c0678ccb0243299c0024113821e0f0c0fa83c3039e033c5468a04821f184c00240f99c0a11f2069c1331a1a04d203fc45f00fd032616c86b50665031e0ef825c8147108c58a4089832a1f5a011c48d0912043a009c80d0191001600280c7105e004c40b82d70046206c044882d0e0a0f0c6d288f501a2277c1778233162207545de4089800a004c40b82d705e2034417781d501121b542f7823c8113004c40b82d705e2034400284f31109016607686a2800b031c4178005011220b4009881705ae0bbc0ea815509e625ac36886d510321a9c2f7809319961a442c287c905da2e62002c81f0242031c4178013102e008c40d88f501a2028c07c82b5022600143ef805901a5044e40f80a30046206c063882f01f20ad422f8089105a004c40b81210b6230dc27986d10daa1f5c2a186770d5a17cc0af88d50c7e066428e40f9811220b40098817103e04842d880a3186e0b5c17788f5004e031c41780231036055427986d112d61b5435386ad103217cc31b84ed06f61ce43bc83bb02d204440bf81d10dc6097c37940d38d3216c447a80d305ae0bbc0138a030226015473983068147004c40b881f11ea028c063882f1056004c40b82d7103e0bbc47a802701f2101425a8b1101aa18cc35f802310361c2400988170b6206fc37c8a53069a1d6454c81da81f313cc011881b018e20bc41587090026205c16b881f02420bbc47a8027011220b44b586d10daa206435586ad06f6035434e818d0846209428884890a6a2ca2044c81f0242031c4178013102e0b5c011881b0d321c1435b80f905de23d406e80d5011213cc28383a30a1e2c4409e804502fe20ac319818d104a24dc47886f8831b004c40b824d1ce602ca0bfc013102e008c22f87d70a8606640c485130df61bdc1a68619152a2a6432a81fb055504f6283850f1622008c40d870502fd03e64178023103616f42db85b10ff620ac2d380f8818f004c40b82d705de23d4063882d05ae157c40c8023067e206a063c013102e0b5c4db88f50bde0bbc53481d509e6026c1e1881f0147001406c87de8137243c51040498ab2142a011c023105a08dc40c8013102e012405187df0136207c3b58a0b10560d341ad882f0d860f04371818d14e1028e02481c9004620b400988170136207c090800509e610143688a6916221aac356882f0ed61b54415869d078216bc41283d9018e18f204dc3c3038e01240e48023105a004c40b8405162215ac0518ea70135028e27980231a0a20b2024c049099a130c40f8825078612240e14049804620b4024881f027a0014051413d8026205c011882d09e62fac36a86d1027a176c356882b09ce17cc385413d8c8e13cc011882d03921b5436885db0d5a1a742118510818f16c40634049804620b40e483c3009213cc09e882b0b962714588842318ae290c08ec6d50d561a72024c023105a004c40b804901371dac41540498026205c011882d06122094001882f07861a640e485cb013627143ef8b110aaa068407686070c6a1fec6b6811d03ee0d5c02441c9804620b411d81c90bde278a0e1c1c3093d072611d813d09aa008c4168243103e04840e484f30da21b54355819b02b21a72121c13d1056004c40b85cb07862a342c3423b896a07243e6881e82ab072440f413d804620b4009876b102d036e46a81fb06ae19ca050c93d1aa901de1cd819e8047036c01180651055008e0098817033e036c05087df0026205c16b823706b60d641ab882f071a066c11d82f107422d344e880dd05521fec28e82ef11a21cf43aa81d500ee008c09e8aa702aa207c27981c884770e3409084c3103e209436c830884730ee443b40db846e206435e82391112036c0cd86dd09e61f5c40f85070a1e2c4467a8b4d0ff508e611c881f0112141c11942398466141c74740db8026205c06d8b5f1bc223d206dc013102e036c417835b046e206435e88ff1111036e415823710321af4009881717023aa444484f30336036c40f8121142e067c13b83590e3e33bc3944237865a0e641a2422f829201e2110c59f0dfd087e2b682eb0d21073e16b8a20839300140b4c7df0143004c520881680ff0ee41f283cf103a17240508553051a174a02cc3b9094500160e181c7000a254c6d84005838e01fc4158089105a070c1ef81cf07b220940908169044212741e581c30026205c1ec8825091a087c3d1800500b2000c41785d30392207202cc01300b21e1403a808d035a103a02cc82b00b20eac0d7815382a613ea02cc01300b2205a110c121039e20941ef83d900fe20ac044882d038e05a42b583cb0772004c2db81c3079e0fa402389230f0a087c3d18581008208dc1928bd7068d05a61dc8013102e1a642db8c370bde15ec4db86d50d9e20bc33b86790d5a172446a83cf0a9e0f9437684af02d2109c34f421f80262a3440b40898026))) (q (q (ReplayFast.packedGroup 6 0x6fe34c82df060e2c240df86fd087608ac512824284573a1c3fb422982ca1a640fb82df060e03944858b09050a013430c85b311ea0344114807f10dd08a6002834d03ee08740d789f7037e1bf421d8091038e049436b81310132011c11682a71186225413a825e837f250c15a886e82cb1a6402681f7161227cc3b986af18ae1b3c36885d70a0222620a2c34f133504de0fb81138d3203be16b822903ae0bba026c311009a129418740bd826e031409c40a185da01de1e182ef11ea0754068858510f2180414c404d809a05142d981f700ee08b415280ef013d01de0a28077062204440fb85b30d3202f42ca83410caa0f840508bbb1a8902f60268145054a089400280bd022621ba05ec005009a23e40df409f800a22c41a18866809b051403b8311022207dc2d98699013e01342ca891b0cfe059c0b283470e8e1d4419783cf017e02f4115432f813e07dc2d986991236059c1a085950622044403b8347053e17ec3cb804d0ac60d5c32885f3065d0d5e3278465084e30821a3c3410ca619542f983e108ca2eec0504341854e1152115c3e10caa08944774165862216cc0fb8111028a027c34c891b02ce013433f822d0e8e1d440b285b303ee051411680ef853e027c48d8167054e13a411580ef1a5d07ce5268004828b07cc048814506220c3e08881f70d3201342b2822985ae0bbc47a81d9061d051600283410452051212fc07500622f447114145862201dc34c85b303ee304c12f8861035e0d04304821d147a2a6402680e502ce03bc2b081451a5e0cf4711884d11ea1b5c06880991a81097e2d981f7013e0d6412f8346845301dc114434785ae0bc41ab86d1029e1c7a1a0c5b306221a640fb8c1300ee22341e187cd05da078600282a303c10bb63458c05087d07862c28e2303c211741b542a38c0218545c241f3812201dc0fb85b30d3207cc45888c31826223c114c4751a3507ce0f9802506be00120f9c1f70d3207cc630822916120d1c2d98c1310c20cfc426422980ee16cc0fb834083e70bb403b838f11e62222078ce93000901de0fb85b3123601dc261804d0cfe1a641888111099a16541e887830ea6059204fc5b311ad01de0fb85b30d32246c026859511ae059c2b280f106ae01dc12680ef0952027c15282a3073613bc1fb409f96ce08b43918c7f09d101de2d988d701e201342b2867f03ee246c34c8595062204441ab835b02ce07dc2d9869900ee027c2e1875102cb02fc05e88f480ef1a6403b8b6711060bc40b28722813f190c04f805302ea1e041e84175995e15220a2c229028a09dc0f940f1809a158c2b286770cfe15840fb85b311ae1a64188811111ea0bbc0b281751a5e1c843a680bf049a1c4c34c88f502ca0bbc0ea800501e222541ae835f91860d0c436435d86ba3a9c447435d8686323c430434b918e0d0c43840f18d320d2c13b80f086972fec11686530caa027c21480a10bee1ddc399434790ce0cfc4294345837e0012188ca4106210d060b7838f0c0a1fc42e584750cca100425d866f1cf61972197cc570e890c4618887f70ee60c443fb804d024a315c33b856308ee1ed434e431194aa0a145b9430f82ca2f9a12ac25500090b8e18887e4856f1174174869085132dcc52a82d906221fe435b8243015e066c187828907420e7c178834d04ee0d4c06e80d511f2001415b87f50e02183437c8d1905c618cc3b342b7800a0874121819b06221fe435b82a90bf61c744ba85650372164430c864d0c361bfc289854709ee13f431b428986221fe435b82890fea16ac2db820d0fd2170415b880e851316a418887f90e021adc1cc860505121fc2187c24303361f741d0839f053a0d4c38f4243861e0e3413487f9065e1f92017c02f04850c3e0e383a3061e1f9418888f30dba0cd63018004861f1f9418888f3066a043c36e429b87420a6c187433589760cd2144c28908e10ce6021860708690cd62008766866711cc0024331878210ec45c431186620c443fb43318d52290c197c3110fee0cbc354862906ba192a197c3110fee1aa434986d109f20cc41cf835f0e7e36bc3ee87f5136e10c42f780050d521a742fc8e7f058e0cbc3728045184a1fba198c3110fee1aa434986d109f226dc21885ef000a061c0cb873f0bf61a7c3fa87a10bae1b942918e3f065f39fc16388a70fd10cb630b8004863b043c444431b92ea001212ec489091a11741ec87b104b90c465828a54861f13cc36c8b9486170f3c51a427b86c22a5413d807885fb182400242ed8c1a0012175c80700090b8e2878ea885c30fac64383e4859b1f1c00242c58c8a292c3f842bf877a15d43378509088e0aea158c1e100090a6668588850d1e1234245844115510a4600b800d002a0eca13cc56f076d07960f2800484e319b421c80b188fa272404780b104d7262410d4265879e219a131c48b1c66332a12fc6951acd090e45f897a847b0f3c26386990cee19e45508ace84772ac400242379c420012119c409041a1f12113c0e501a507ee162800483eb0cf400241db8d521b3432886e509e6140a0e8c3410009073e46486d31349072631b81b70e59071e1a1800483870af400241bf867a0d0c42d418d8f1a0eea0bfc8890d721aec17088f282d3202c5ec87dc82bf152c26b854882ab0a0c5f2413580661bcc39b8762822723e41a0884880ff043c089813502aa) (ReplayFast.packedGroup 6 0x211c1cc833f144e0d0a03ec03f102a211c025c2c90aa60834049880f13b60972007c00f0ff21e3c025400f809605bc01f8815108e02bc0888019001e02e403e8b5d0b560e8c25381cd1122383426383cf0f4e06dc25581df11da12741dc80d107d20bdc178801f0cfe04d205cc323003204a203ec04b02de0c72025c03f00fa1fe41ab8347118e02bc12589a1186e358c448881501b2315c6be82f114b213b433d86810e9e02e43678cc7009617bc1638185023608c407b424b807e01f43fc88c7102a173c06c82f10cf60f0c367842b05ed01f601f881500fa049e253884680fb092c423803f102a003c46380af1122131c1788a590cf619fc16d82d90d9e21742188261024e0f3c45380331c5e01f2125c0d104962174423803f102a0c8c1c382028497211c01f8815094e00fc40a88c7108e006443886af001e1294057889107b2131c16486d109e61b3c2f78b03093a02a4255836c8407156409c813300d21c920dec20f04962b5a0b1c3b900eb130441d403f908e00fc4638075118a07ac1d18847007e231c03a88c50c0a04940f584f302c60d5c3fc80af1b9617542b58ea7112213344e88dad037a01145ec88b3079e295c51a84ed08b2150c1f583e50a36008439383a6837b181447482030ddd058e2d985bd112218145a14075908e00fc46389f9007e231c0928b4d0e2e2d24523403f8ee6087405788c506ae1fe403a88710642058c27984ff077a06bc17d834b037a00fa0b1c07510e204764b5830080eb231462b80af00ea0a745a48a17073a0e8442e8283023a328436881d50cee0de42d98154823b04942798501055a13b433f85d506b901d670a88c5024a11dc62b871709d20e7c583816310ba01d408e84ed09e613fc2fc85d50bb20d7617283570ff202bc1ae8e0d1bce248c44887a7050216f4116847905623aac2c840758a0210ca011c075011a008a134c26911110cee22e849e831f2bac3e8818f067612245698201127e086431c8ae28713117c26683ec86fb114c34f437b871a22221bcc2fd0cad0dd63498b3e86df2d2428e436b853a355a077c6951a5e01340fb8a990f5e03bc56a85df159d0d9e1ba87d2823b0474368436383ea21321b0c7db0cd10d5e1ab836310e10d5e0c9835681e30ac4078435786c236741b08357034703640d1860f10e10d962068e8a86c30d7444883570c8e0d8c43883a106c20e7a1b1c0d9120a0c021b0c0d906bf09dc500811f16ee0144394435d88ea172c1e18d1b0f9a1eac4e28cff0122181c31a43578222134426589a11166172c3d5434f85fa08ec2bf8d1d006e251a1a5c1af0bc20aec3748463097d0d2602f883c84d716d45ff424584d609121a3c0c910210d0e43887f900322052136c01704d909462b982510bd90d062e68d3685bf0b7c5e48b90867b01ec115426d802a0034136432f866a3942136c46d0f9501de1368580800b01dc00242a385460012188c34b0009098e131800485a70b4c002430f9c460012163c2c700090c1e3f9800485e72acc00242c38f820012160cc3300090af66bd800483c7078c00242b3984e0012153ca4900090a662978004850b39fc00242819526001213ccc2b000909d66cc800484df226c002426d96de0012133c78b0009097e159800484b32b6c002425393020012127c24f0009092e125800484a3094c002424d8c020012116c251000908ae13780048453185400242158bfa0012108c26d000907760ee800483d307a4002420384ce00120ffc2c1000905361618004819300140648025067a21b2064c0c910b2084410140c98192210c42c81d3003228943fa406380c60e92064c85903a6085406880d90fea0c942cb80e501920ad44d888c48193074c10a80d101b21fd40d7832503fe08a4461853310b20d2415e83af131623144b5814d019108a60d783a304d2054a10ac85905be0bc2108c1c703a5080e52288c283c715cc56441d3804a21b20e7c573040609640e941a5864a02540d28a7a837f12246088923142a0ec20b2c28105062a52080c16b15d1004e26184d1099a1f8441e88370912301400984cd106e13443f081010ffa04c62e78960820313443f084c3107a133441b8101026221141768309042a351a098c4c3107a1224266883709a21f841768d0b000e073c06881d505e5040610e84c3107a13443f0810102ca1eec07e80df0262252c1d4832682cb0404261883d0912133441b816507de0c2468584f301a200146158a591089059626688370786130c41e8489099a20dc1fc8d0b098620f424480d102ca138421b80170a2215cc3c38e6705e10596266883709860c2441e4101899a20dc00983f3098620f424484d10fc224dc0918d0a8027130c41e8489099a20dc26887e107ae16944ae8101180a1eec13c81650246327c108836708a20fd42d0801309450596266883709ca130c41e84cd106e0f5c1e183fc828b078c00240e99066017c40040a19812034a027c69902ca2914027811103ee0b7c142800501de130c12680d70142223a06bc1c700fd013e0b282df12160d8c1a6869903ee0c1c58489f3050a013430c85b3148a03a43f2814510de13440ca86b701ae1be40278b4681d3059452280e9144a1fda074ca2516e1013e0ca81f70c36013c46880e90d3e117c0af416585be242c1a681f716120a14026861902ca08a40df8a250ff1)) (q (ReplayFast.packedGroup 6 0x9403e811101b2064c3b880051ac62894520860f05ee0bc408f885b1c9a21140d1801f05aa0b6c0ef818f043a1c720ceca0b0326289403e825704ba0e84150819d0dbe29041b9425d80fa03645bb425b822205460b7811c826732ac099807d01b2064c50583a102a20d7a099c0d90265095e3b88004826702bc178867b0d9e17bc12b88f5106e0bdc0ea8905109a19fc0998de704ba264c251849d12a616041e483cb173a16a422e825b17ae17b40f689590425097603e813304ae24144268de705e219ec36785ef05ee075416a825d142a126c348856d1bf60ec4249877104e710f4002425d8d16125c2c2425782662324442868b01a216640abc2f10bde329a03ec11109a61344265807d00710426084846b09710546520819301b20e840ce877114160bc415082d902a101f63e6815b00fa101413680d902ad056e114824d04d904760ad810f03a204720adc2890fc2074443187e2823b056c1bd8005144a04743b8424f871a0012125c0dd01aa1cba11bc4150aa108862b28e58841f1b2461b8c5917d60df20f3c5ef055d077e31e833107b104be12a812e83770f0400241b38d3a17d435687a90da21c8c26c8bb283471f341e184750b96346c4e282910aa21a2c0b841a1887600120c7c6c3071607d4195818e81f303e43324183891612d424e417b8a0e07aa0a9c24d061d02160428c1a82970ef441485a30ae2200c6d884b5057e11ec04b84470a0904561438361042d042e14685ec818b2d7c57888c2800722c40018844815b0b9471b40a187860efc24589c51b71017644486110bfe284a018c031035618ec34789c080630384190805d027218ec0188a3080df01bc41b836301370b5c0c1890480df00e43f486df015e07d4426896b05b2238448288f90bde03440ea89bd069a13cc19080190136383458184dd0142127449184ff08ba03fc037828103c60944107828f042500e6268803902f612d45ce84f3015a223c0888929022203145348004818b122421d814b09721afc6ed80450216088201cc111007229044dc40398072044449484890402126c06c8e1704e500e6088892902f612242688a39142a126c01c879f183613d45ce81531bf502b60888929091213441d18a39142a126c0b780ad106e29b41008dfb13fa13d424940ad89a2044449483a302de122450a8a39034227f406284b9087613d400280ad04d2045443041a1874628e4088831283230c7c451417b89a20444494848902e310144f0415389a61b1409dca251099042e0bd830d0196042a099c4f3195104b62b28df082570f1c11b407d91920c2403e868b091a0c3c3db411d8996134c2688111109a214c3e68309080a09b40c9856b049a3a9c67a8859169a1ffa07ec24f0bd902d628280b5036503be1c783a30fe102f651287fe81770f3c5e040b981f6034a054c4891a1501f61e187cd01e101be15d86e880c7213c002403f80d202f4681400f83ca1702002c00f000a03643fc400f91ea003a003c7af09d218bc54e4005800a231c00781d100fa0c42002c00f05ae001c44882ed0009001e0038815001e0b5c17781d5022200fc462837913a203ba01fc0070ee62052003c0fd116601bc01f80a90c8e1c5419280b9118e001c00782d7015e0bbc47a81d501a204ec099823511220f6407284c700c602ec24084af079e1efa05dc00f05ae319c24e86af0f262f5c42e4063807e003c16b82ef00de02a43238715064a02e447a80d10266039451e81b9000e018c013821d0f4e02ec38e40fd80de00fc05486470e2a0c9405c88c7000e003c16b80af0912270417788f518ce075406886af147204cc11a885d0f2603f472540a9843a0d1c2e6803f118e001c00782d705de23d40ea802701a203541e683410bde1e4c740406f807e231c054821d068e001c00782d7017204ac03782f101a204b4438811d09e6054a096c76b001d04ae10e80a9068e02e401f88c7001e0b5c17880d102720c9444b41298786182c06f848d093d02e601f88c7000e003c0d788968153001c00780a9034e0ae4094812b151a02e2094c0070152003c54681a70572173405c812d048d049e14a82408153001c00782d705de23d40ea80d106821e4c20880a8817317341b283410f2602a64a98cfe807f043c054803f000e003c16b81cd1c1a1e9c0ef8b9b1b62378417840a982de00fc00386dd1286003c16b80af0ad6073470687a703be0bc443180d110ba095c2b48bd680fb218c42e403f8746001e00388c7001e00fc43881d11202217201fc9f7000f1b2c10e800f05ae0bbc0ea803f068e1734003807d0a5a0d042e6826f03fe0bf413a82b30fd6199a03ec00f007e0b5c17781d5043a0d1c2e682f9064a0b2c66a8247047e01a413782fd04ea016e262833c807f00fc43884ff023900fe0078c5908a638445f58c370d923332007c07d118e003c0548871007e2054423805b0ff2017c26180b91122290c0cd8a1711fe13fc355815904ee06ea05cc03f102a211c02d84a70ff1016e054887100fa231c007803f06ae06844818347033a0e8462c827716fe30dc02d40a980fa231c007803f108e205400c8cab0ff101f603e87f9001e13440d1407d80fa00fc093881480fb02e4438889102de01f4007803f102a211c266828b03221fe419180a902e21e9c0f380e1079628144ef8dcb19fe184436e40b9807e) (ReplayFast.packedGroup 6 0xbec3c4435f85460cfc1ab41ad880a104201ac1af056a0ce4162847b035a068401a4335868606020d3c8f3049e2224196833503a2284c13981a7106906b60d687ec834f0e8c0e681a68473082411c413f83a21ffa05acc57049501e60d080790912177418b826d055a12d409f80b4862f0a8c17d837a862b0bec1a1838485cf0f64035424384861fda15fc2a3070d0ade1a683888367066c27f80af099a1f5c4e886d114b2152c33d86ab01ba116417781b30da90aae0c485268353066c27f89e30986312c62c86d10a961aac2148740821b0c7c08681c30111043618682b5063e00640d488030412257c18a8abf05d20a4c0d0810c84b30c8437440bb85ca0afc12c831501ca07b405d41a78a0a069c0a142a18d76345a14fc273052500d601a84fa84fb0b24284427b8a120e3c3354259857e0c5a11cc313062908be151835c83570c341ab4199892a0f2c5368dfa832b15ac158830f056e0482073c2d1058a0954073414d83420d7209cc02510cd01ae19f82a302161142033c111064200c40fa81ab029a216c04482d905e2019c068806b0271052616782b9075d039e16882b906ad00c631d82e705d200c43f34089861a0ad41d740678fee223c22f800f00ce06240cc819b10de0064409812509d20a7c32a828304fa07d442d822f1209019e3fb888f08be13342a485130112146c0c980671026034407080df169a0e5c48287e706ce216a033c88f0fae13cc26688d108be057c0078193102604945a6839709da019c274809900a618ec11c83ec811322c46e8892c80cf187c60f4051911e117c266805104b20d7c43784530336285c47f8549054205ac0334051911e003c42282d700a221bc229819b01b60bc45f580d100cd0146422888f043a003c1cc805103ea216c47c82d705e2007406889d1015e039c0c48199029209ec274871d0e9e15940fc808881cf0b5c05784cd08be057c468844d072a1c743ba81f90e96022656780be80cf17ec3bd839480a302bc2668089032a03646bf806709fa13dc663811f01ce113402888d50e060aac34f81f90442175c22d439588be133400787d711a213cc1708a39079e22c212cc0d1111e13341af886f004a24143fb80e101be216c12c87e686bf006418f87f7144a35fc44e885a801f16dc44785ab0b72003c4094035871e00d433584df06be0b2201dc03b1001064616a819087230ab41518b9c871f12d448c8af086f7068400243198342249a14bc813009a2112122c2970116091403482c586720cc404b417d83760954031817c858306ec002426d84da2c52149c30d06b9095634282ad054605f61488376827f05f409f420581de05bc16286050086273c2b880f8838b138c5fb4123864603842ce8cd1040a0c6407f8123058101e624481a1097100ee0e2821d00760cac3f280790b76218402a8d8301260c3c06c809302360bdc47a82f101ca075441982d5120e16143dc845d1c2e09246fd41c585fa043c1cb886c80f31f9401c84cb09ca219c1eb80708077087403c886d04aa0a4c0e2837b05a20e3c1c8804301262d0c1bb83dd046e195c2bf83d9022a00ec6688ac4838b0a4c03c825510de21b40dd86a9124a01e443680930086087411b865703aa30fc0c18b15038a38c2149c07904aa21bc436838f072a010c1cd82930d52024c36884f3061e0de415889230f710a4e168800506ae018c1a181a1052619921cdc09310da010c11b8029196a0b42149c47508f610341ec8097162a0a4c3de439580f20e3c342886d0086195c2bf81d51c2e38c21c8c6a704aa290c437438f80f20bf4436425590da01943f8886d00ca03bc2878507019e2e2c2b881b50053010c75380f8803b00a400e825a80f30e540928397071e0344049816f072213cc06785ff0b76218426687d7088a06240a484e9053e2fec30c828304fa17b403c825510910e464918390872b0e541cbc77310dd0e561c780d1039a0e8c1c8c49d09ba0e440e88e30872307541358e0d00fe1ee4419821303c50e3e17882d910921dcc0e8886e871b0f3c26483e8871717bc0f2858084c712340908262871318641ab4387836a0cfc002845103420f621c2c46f0707085417543818c320a04433437d8dbe14aa1bdc6df0a590db636f8714851f1b7c147408b8dbe022a1b0c6df0c810d7e36f853e800b1bdc002435d8df600121abc6f900090d2e37e80048687112400242b5856a001219fc59f00090cf629b800486730e14002433187060012189c39100090c4629a8004861b0e0400243018c72001217dc63300090b46168800485931bd400242bf8716001215cc70900090ace3808004855b1b0400242a38d7e001214dc6c300090a3614d80ee84631a84118428b85ae10920c5c4c70ab902161748084817300940c54009801202e2050c68b014102ee35080ba8467064c11942878d2e1cea140c6a110d1071602181c480cf1344033426b891a0a0202ec16f00b90976350826a84b716dc1c442038646080a12bc093067101de158807682c31aa437341198cea0462060c0c102c1092636388fc825f1b1409741bd856206f2017c31f005d029e2e680a683cf07fc15941538ad6054a0efc2fd0545067619083fe8073134c01c412985da04a20c9c05f059212941ec40b981be02e20c7c2ef0daa07540f3413388ba2a3a03ec27d04910096099825b033a)))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc0ef8082813709cc25a8504810721640318e6705e2034404140999cce1ffc35782f10d9e03442f78083830623e40ea806a80e301c404781f50ee60206522885880e300c4047806307261ff4402834700d3117c00d8111151623d462c8c370d92009c31f818d0e661eb412d8057010202745e240638036024c27285c102160fc415881e909160ecc06f8d0a8063006c04983250aa6276c0f281c30782091c11f848b055a01a410582070d220b1404b8a9108360334065833d0301005600d812903250026004809b003600544378b0510b6098438c8812802b006c04d800901261aa465a801503a600c40c9803b136e17bc2f985f1061e047454180170d2212746f38c6701a22c1462b82db05ba0bdc3ff81d90e5d00c66b285ba802b006c021801505fa0de4081848902120ac425c81f3037e1064237866e8013026c00d801900c6204c01880990d2600240fa801510b6230c1ba82d9024a045a031cd650136006c00480150b760f64049830f03ea0c8408e8cb5073603e4041401b80c6006c1448025038e012e0b7804b007500be196832e8053024c15c82d105fa095c014401b80361fdc017807101cd00be031802f01cf018c04982d30fba018c049830f023a0b3c163401b804a006c01d807180e2018c049820d0aa6012c0f281b5055a08ca00dc07100c60c3401782b3042e039c15a835f003608a40ef8b3d0ee62e3a00dcdb101e2024c2dd830f0b0a07541098813111e2e3c3f3801b080a0ba46648a3e842736c42c281d501e20c3c22e88f9023a0abc348829b03c71dcc3ff41c98126204c0e4830f023a005c34882a3055a0a6c6d889a90ffd005e245845d04ce084c15881e3002d07262f78229049a238459e80ad0ffd01c60318071051205bc025810f004a0724134803a839300940b7804b0126043c2dd897d039207ac0e3837d0db90726087816f0a0e143c0cc84cf0b0a06545ce407180c6072403887f705c600bc3ee80e7058f1dcc3fa4085812616ec2bf808507b101c603881db804a0b244374071804a0724057806300e20b9c430803b043a100c13782c7068e18641b685ef0b6e076a173cd65005e0b9c5128773070d0b9e0738093068e32a406c8125144a315c17b850109da21640ea85d5015a0afe6d8858480e30f0c2dd84e5060e08a412682bf00e107260e48cb50fed0b4e2f78229049a23843b380ad0fc50b3e049830f00860de42bf81d5056223e422e87e31c2e1a420e4c02503920ace031802f042232ac40984cf111d020e0498585076206f41098082810b02146d8411d85d229b4172858501f324cc60e4063823a018a062c2b30409018e03183be800b024c46182b905a2010c12b825501f200141bb80c506220f62047c2b905a20b4c04741c580fe20ca08ec16f023a035e06b890c80c71b2c031418f8b9a03220bec093046e0b440dd81c502fa0c5c1ec4063859e07540c7809b03ca018c54583ab1085018e0498043046e0b440dd810b04aa018a167c18f01360b9c1c2883306f2210c16783aa85cf063c04d837905ce0ca40e9833f0ed600ea19fc5c10126154c4ed8cf30782081c156848b016e12d41398d4908350b9e1bc8361059e23d406c87730fb90b3e15a80930aa6276c1e082ad091602dc25a827310fe0d7427883391b75063e0c78cab0fc10af6708820e831f0b5c484818e821707a415881e501260fc41d982bd0afe36c4151833f021606d2157c859157a0a6c348429f8b0a127c43c824d0789063e1bc82d706c232ac27f8773031e154c3ee40f58126128c24e8db10af61224173409b813603d4422866310dd03d604d80f5106626dc38c85ef058e1ff207ac0f505ae24246b282ae81eb154c07a803a839332ac437409b8392211404d834483930a7c0e482ce87571dcc3fe42cf90861dcc1d587fc83930b5c65a890905ae1aa404982cf079623d406880dd01aa060c5348c5718ce36c4280845d0baa07221c9cd8107260d1a1e0c583054e36c21dfc84514821fda1ddc6c7043d0e4e6c0839286c3210c52087f4859f35942c242118b7608442e042bf852232d43e6429f996a039a119cdb104da08a42c240fb8bc2097a041c1e306c2114200ac093008608dc16682fd0afe0f6418789a314da273406f80fb128a020c00a4217856a0ab414f40ad891602b2017c02f063e08ca08ac09300860bf41688379046e04541ee406b812616141578db100d6217c15f40b7855a09cc25a848b016d07160498043046e0b444e6817c82970a8c00b40e7877a010c17e81fb0296199a047c093008608dc16882b901ce09541ee8377000a023c16781c5042e0f6418887d88757024c2a9838b136d002600c8321123e040c0048907137d02e665a80b88753186417543a78032071c40943a590de2894597439b81be03ec2cb438783ea1ffa0d5c5130b1106760e38844817302e43fb414981720b8a04ac149033a02540d5838706950e561808666816702cc05f41b5836a0cfc1ee4331869a0ce41988875193e335a1c3c689055a281c286419d86020526190830d152205240ce8096870b00943f0438382d61ca2097c33f025d0dee1cb88008667235434f41b1808a0c64494403f836200fa0a1c2ad096a122c0c18493028613c201fc325007d0b265128344817b07d405e421988f609cc164833307062c920cec0ff033a29f410c43679086) (ReplayFast.packedGroup 6 0xc0078399011202442668057000a16ac32384ff0ee61b2461b8c59148600c422287fd0cee04041994057800a211414b88130c46015c0024091801e223c047c773100902260078089011b0014266869508be16ac02884ff0d9230dc62c8a43088a152c33b81890d3e0f9c6174089801e223c0078a4506c5020e267808680af07dc02786a31532150402b4037838e000c01b80830112230c5228a2e81130014186832100320ae404a40838006020c0028399068e210c47a804d0d462a640278dad13a203740b382830e461dbc1b84083800a000c01b8111001e020c2e38089111e211440984cd05ae07dc0fa885b12160494089830b0dad022600184ff148a296436889ad01aa1aac17781f510621ffc042c0051a5e01343d781650c59020e00282b9001e0c940c782cb010609c41808a908107001415c800f064a063c16583af04e20bec1224037806e28cc4614037801e000c01b80710572022417e800f063e063c0f281e711f609d423e4037801e000c0418037057207ec0428089810e133c3fb8a45134d021e4098cab0fb9021617e818f03ca079c13a86670b0211f41808c5b0e91020e0078071911e32ac3f4406d800a153c33e825c8007071c00180b9000a003c190804517b232d44478827116101861728e3c808715b41588580806f0d1c3fa84cf1119000e0e38003000a32d44228813009e030a001c037017203240c7800505960c9434d800f196a211400182d711ea2a2c06881d5147214cc0d2823f0446025c11a80b1052a0eb43364037800a003c65a8050801f071c007402d8fde2894429400f806e00b40074037805200b60168037008500ee0d78321061a085c01d404380861f3403081af06420c3401dc39b011207d401d406180860f0c3e681a305da078415a81af0ee6001434a813107861ff447a8d7d186e315c068824b10f20cc40fc8389044100de0168a8300e100b600280610122010c3e683c300da00b4279840514b2328406881d517a20a7a016c043056a1f341e188c9110a1a2c343848d01c600b401b808707f2161416283db164e0d5a040c3c311922214345848d01a2038c01b81570b0901b635489c70d520f0c46488850d1612340718037124a1612030c04300c22a0c1844061891205c43e682b5063206840308291058a08ba021c06d0086003e17683c303ea216c48288f901a2075424f85850916003a038c3c31192363c74780f108b901ae1e1806a80db010c17683c309fe1b542f7858503aa3282035c5cb069d01a61588b9a808700a402183c309fe32ac3ee877319421fd40ea85cb0475010e2e78043078613fc65587e105ae0bbc21586d480cf034470f406385760e5404b405782ce1c1a029c6851cf5012e25088770d161a1c245845d061e054c1148e5080870c7c06385cf0386079465d823f12d201b41db8209020900ee12f814701fe0cd2018c80519620d1a014c0290fed00be121802983ea36d2011c2e90242161200dc16f065a20e200bc16f005d00564268863106d0026706849d1752008c0694005800a00a4004804b0636043c2dd8031003604440e983931a6200540d3801703362da447f87ff100a0d441a982d9120a133422f84e901ba23443bc877f0e6a0bd402b83d4802b00a4002800900960c6c00a8b0510ca1ffa014c005021e16ec00d80090052031400a81a70636074c0218b690075010e3fe880110c61ffa014c009002a00140148b05038900c60328204805320c43318848803b200458287fe802b07440024009838e0012003ce670ffa07043ff4005800a001c00a8009002e007401d81d30052204c42d82a5120a0b641d080d5032e061c5db836e8053078c01482a5120a0e840a7896a80531abc16c801b0126241436780d101aa03742f786d105de1c7418784f3036e248c439401d81260b44021823705fa0de4318837704aa0c3c0ca80850765005e04982e5015a0a6c348801702a60c3c114800c800b001c004801b06420c3400282b5035e0ebc00d8321002a084407d4005800e002400d8211003a019c002401d800e002401481f501021b2400a81c909fe290c4e88ca11a5e05da003c0090036024c0348845000e0234031801d10b6218c43782b5035e026c007830f00d6042c158857d02661f9a00ec01b01260274065800f845209345c7400780d20024038885b0106230c007884510c621bc0188063111e204c05788f5003a13346d682d705de27cc09289d1176e1cb43af877b00a6096c17a8407085a0b7c0034053815e27cc02987cf027901c603480090106230c422829b011e204c031888f03ea21bc294819f056e37ca034c009012601c4034808d00c602640e980cd1cce264417881d501a2060c1e080f51572078a066c01b0126027406585ef0452093448b8e908197024c00d809d061e04bc6d8858501e2075422e8a8b02e22c9204ec48b04920eec4e0841a8133010c0be408d8036024c094855303ca09bc04782750782122c1568273096a050c278808d02da11fc2854069801201c404181d3042201a4733809906f6114c62c8c370d9202743ff8831054a1c2a04ec17909b5026604985530716238442482bd106101a6038808303a6023c1bd839316d21ff40348804811f024c2a989db03ca0c1c16183c104920ec2041c26f059a0452038c01b011e00c40318071056a06bc0fa80990136)) (q (ReplayFast.packedGroup 6 0x60018001000e00ec00280030002003c022800b001a00bc18c802c805f002c0ce402d856a003c0e38005111e0a5c40988b10c3207dc016400d8006000401780068017001400180070002003c0058647005e010401783ab035e0ad416b82ef0136075415383c104ea00346d88946805f001419281af056a003c02281c3075e00bc162400b835e0ad40058339058a097c01a8843043211ec026827a806b0014005833904be0d3454c8035068d002e00781af056a002c01b8837108607ec01f8619009a144c0d0883d098e01b2026c3670a0900fe17e834b0cd609cc1a1847b081a2c9401f8096806f00140fb804d0c320d2c13981a10686077c01b888d005a22ba01bc2eb08f6103404b8037005a36e401fc56b054603f201bc391173a15ac07e400b801606bc15a834705fa026c0d68b3d05f60a8c0a9825106961e9418a8922801706bc15a818f064a03240058a64805f0c6401f402d800a16c434a83cf098e119c08c8303159e0d3433e81f10695001e0178003000200b40868005000e003c0018001186e35f40228319011e1dcc00287dd1016036401b402d800a001c2d5800f0006000434a80451afa30dc18c802d009e1f843f788f515160f3c09680b4809f001452080d9107a00de1788a590d0208c2016c7e9148220da003c005001e000c0008011056a01140038037061a00b444687f503ea013a016c005001e00446d68695042e0c3417c82b5008a077c0fa8073009e1f8c18c82d90d5e23e4482802d03aa076406a83cf00aa144c03684b100fa030419b4055861a0d2c14982fb0d0a0afa027c00501b20154178804f0cf6315c52c86cf005a1404143869c809f06840a680d90d0e2caa01bc0030002001c002800f008a07d4733899105e2036406a87e90fc2021418c81f70ac62b3c016401183620012005c2cb056a0b1423d80110cda0e3c13e4007868e000c0008007017a1f72003c2fd056a063c0f381e508f60b14031834306ba1a142c04001800600040058037000a001c310821d0d2a003c0228399038e223c14b832103ea216c35a83550dca027c2898aba800f071c461800503f6071c34a804f108a07d412c885b0d6a001a027c005009e0d1201bc00b0002000c3b9803680af00141aa8028806f001435485b30d2a003c4db8c5714d2140401b888d024a17e41b4879b02c21b941e7816b0a4500de00289b70d521a540fd81f50d3a175401b8a6909e6399c17880d104d6127201bc00704b1002e005802f8006071c017400b80021dcc002800f0016129449480010b661aa434a89b70da2315c218869d06d217e414385d902c21b943f48155024a14842548d3b09d1002e00180290015006606c8e6b126d002e002800f0d521a5402281f518ae00b44db8a690bf23094372400785fa0ef41a6837f14be1b9c23d83a88003000c003800b000a071c02d8037000a16ac3108695001e1aa40008805098e0f3c56c8cfb0b2a0bfc3fe83210ab500060078001098e01ba000c00500321aa42d586210222003c59b851f0a4207d461b8d7d1cce13b43bc87350e9e1d7417a8057106e0f3c67d86f3000203ca02dc1c7068e016c4098005001e0d1c02d8805079e131c2e386950d5207d43ff896b1c5e0da202dc00503f60bf41de818f03ce006419281e519aa0d9423d805b047d002e002800f000e129449486950732071c00586210b5601c440988050fba05841e78c3b19f60a0466c859501da03ac2b2827f03fa041c3af85f30c7d01c6002800f000e1294494800b0d2a000c0e385ab0c4201c4121888f079e33ec572859501ca03b41a681ed10122112038c005000e002c00786210d522cdc28f8c371afa13b43ae805700e2001400784a512520c7c0fa855b00e704ec3f44071800a1f8441b80d91d2a0a0202bc0050d2a0a2c0fc822080170014001800f000e1294494834700ae002c4028a69136e0a1c27c85010d39002e0fd82fd00060ef4007818f0532079c0f2866708f600141e5834100e6049c04540078006001c0058005038e00a401bc3a7108a2bd41a2403184a2073c1474029800a1aa4310858915b229a40b584f90a02148c61b844a8017002c0fa802c8017071c0038029000a003c02280050d52122431085890da2144c27984bd1b2228e2003c00500060d1c1de82fd03f6002c0d780071016063c0f28019064a199c01883ae800f00140d78111068e0ef434a800f008a00dc0b481f5000d00de00281fb05fa003c022818f0532079400c83250cce335424883af047e09141d884890bd2072a005c005068e07ec00183bd001e0114005803912521f740c781e506ca249c1a084f50ecd002e00283470006003c01b88870016202a02bc005068e03bc007888f1026002e2d8800a806f0014001834701de003c02280370b62002c40986a914d226dc62b85f90356249a005c00503f60bf41de818f0532079c0f2866706ca0ee422b847b07da011c1298241063e131414a821b0456002c03d4037877a003c3f4880501b2079c47a82f108f6064441b403186820912001c1c7000a000c01b800f008a00c402b809103ea00142d584cd08be01c4409885b11f224144e8802703ae294c5ec877511620f3c03a8c2905c208945c94071948a078a02bc031006e003c043807101061dcc3fb4031800a000c01b800f003201440fa8a4519561f8a001c1c7006e) (ReplayFast.packedGroup 6 0x5600180011002005400c8123038900660018001001a0e8c0e68e0d0f720774476818309ba36c40e78203038900560018001100200ac0008003000a00340c1886f0052200434a8019002a30dc6be8c5709da1d3c3ae8539003620cc07482030646131c1e7820900ae2944189849d093e2afc0cc401b800a004434a82d711ea0a2c06e80d503f202ca00ac00103a6063c00a40198002000c006886f100207740a287b9124613cc546883319a2080c1918a6904710056006818306821f646d88bd08027000c1a781e5068236c2006c00d002a2da40018005000200343238015043a00b40878013003e0104430804308be1674616801909e61f5c222818910f5006600080051472006c0b1886680270004001810f07860bb409582790b3a0cea006c0010006001400681d3002a1a54035819b07420e7c14e8013003207ac279854502d61c7a00cc003000a066c0228019111e1c7c5f5816b02ce21145ec8c6f1161006e034804a801b000400681d2802b0014010801d003600540128045100a13340088005033616ac34a83a105520e7c13b88d100461ff40b48c19079e336428a40258006043c1e182ed0b3204ac13c80d1067500560028003003600740108131004a130c266805f03a20052012c00300020014098819b07420aa41cf8277021e05bc32388d1004600bc22f87d71832057c279816b0d3e1b742fd85630c360df43d0828102e9008e008800513a2066c2d5869507420aa41cf827705ae2a2c5f588f5004e1c742e181f9025a1d441108a3d017e186c25488ce8043000c002801b0032204c0988050803b006c0028001100200644378029099a16ac34a81e500fe000c00280010052117c00c886f100220cc0748123079e30a403a8a5719b20ee4010818d13be2814051401b8002074c00c88950066066c00d81eb03a201940bd84f30a1e008c2a5828d08ae079c00e82fb1679008e00180230049006e00280030002074c035804500322254409888f031e0a640f284cd0b020f24029801b091e22c2019c001001b0064437806500190066033801880572a7c09188328033006401586cb16d200b600083968057001400c85ab0056130c266802d0052201401780db041d00ae00c802b09fe066c4f18a170c9e152a017c003000a00f441b402d800602a4094880a8057000400180050d96200401481310119008e07080228033019c000802b0032074c26180131a1602a42e580a08027000c0028011099a130c022888717b204dc009402b8032000400181d300d6350c00080050b66218427f8cb51486049436a8c5902ee1e6c22c858b02b2150c1e782aa8033009400c40298002000c002880102622182012c34705fa002c011c00500060d1c035804505fa130c2668941110e0d3c02184910761007e00084cd10c1006600c84ff033623fc1d0854b014a09dc1c18914803700141e785b105fa063c0ff829903ca0ee42c083e50ac2115c5e38280803300041a3880100060004002813110c216c40c782fd0532079413a82a700860f2c2c08b150f721a3426a84ff148a290c36a88490d56050434e887d04ca162a008c1110005002e1e58bd1061d001e1e7823d06d1000e0008003003e001c005824f0036043c0bf4007800a007c34a80070006009400885ab0ed61dcc3ee8c57186e35f427687610a72006402287e906321fbc1e7812d016a3a540194019800e1f340ad8022802300040028025003e1a5400181d3034606ec00887e900f216c43f783cf0032315c3ee8369024a05dc2c58476804b0094003401f800e007c0a8800a804707941e18022803f001c36584ff0cb606cc3f483c3003e2da436a80870bde0794011c5cf0b0d007e00080070cb606cc3f481d3050a1f7470f81a901a202a43f74019853202ac0f3400b83b61fda003c0010016001c001801f10de1dcc00c401f82de250c18e4019800200143f280d9000e16ac47a82f105b60b7452c82f7186e315c6be84f30e3a18dc040801f00561d4c01c8861023e046c1c6818501ed003e17d82a30581003600082fd02de035c3f882a1019e06642b582630046244a003c001000e21b43f28003001606ec0d1807900722184433800500021f944008c65106616cc001832b144a02ec424400b80021f941d2800119561f92003c001000a21b40ff81e5031e0bf43f28003050a09d41538581008a21841368561000e21bc65581bb06320e043334007800205ec436400380020b8c012800105c62894424800303a2076a001c001000a0b8c003886d01b218846558ca909e600a417880810cfe0a04001400780020b8c00381db029203ba003c001000e0b8c005800d06560094000800503461a6c00185b1008a1aa4400801902720f3c0c5851f000a191c1b4400d80020b8c005800700020014323818f0346000c2d8804505fa0a640f281ff00860ee41e58581076215840b98139071a2a14567400b800232ac171400780020b8c00381db01de0004171800703b6035c1c2835b1205001e000800505c632d40d180390006001c0058139079e00341c2835b11b90036000800510660164400400b80020b8c35480250002122441982d718cd001e002800105c632d40d180030b620ca40038139000a0a6412983b9008e0e32003ccb5000a12240b88647031e068c02282fd03ca160460b818300a5000e000802510c1))) (q (q (ReplayFast.packedGroup 5 0x260008011000a001c0688695001a074c0d180450012171c409880505e22a7c33d87fd18ae05a4007c3cf06d10026000800303a6001c06f80d100120ed40538e568013000c0c7800701be038453c80d105e219ec3678c9505ed001e0028003001a060c003821d003e001400385b300161a540068009054a34c41d0839d02ba04943ca84e90c4630b42a6836b07c23512004c001000e00340c1800b03a60024202800f0e32006c5c7400f800200340e9838f09e6060c54181bb19420754665849f001e36c2004c001000600340e981a3000e08740c189231c1a2c0c25184dd132621cc6d880090006085400681bd00ee09442ac865f0cc213ea004c001064e0022003c001000a00340c1800701de0e8c02e81d3110a28e426e8993049e005c3108013008220144058581050207547004013800a000c00683a30306128c6d880ef00ba093c26e8017039a3834439816f03ba00c2003c00d0306002c00386470026204c3b587fd002a101455c8a83122e2cf43ff82a30bde01840ca8cca802b000c002800d03060072009c003000a001c2d58695001a060c0988013005e00542028019171e211402f82030646131c1e7820906aa29441518199093d00660018011000a00342798131005e01142d58695186e2a0c52c89ad0da2315c06e8d7d06320bbc33b818d06922b3c26383cf037204d200ac005000604c4017800d0306248c7068a390946127426e887306920ee46d8848103ba131c1e783e5060a073c22b85130091004e00180050262011400580070b561a5400680db151623d40138013111e198c0cf831906b222c426383cf025a37d43908d310a39004e005876b000f00040028011001a074c0d180450026204c2e38805000e1ff40b48001000a0f3c26381d30032245c62b828703dd001e0008005001600340e981a30b8e1a5440280450cc6067c18c880b18ae001a009c001001a074c0c1818f0025002e00180050002003400a821d0016038406f859d187e29e401080ef074623b41e18041021e1602010c003000200140058c3f0b3a038406880150b661a54006886f0ee6074c0d1804510c22a7c4198bd919a2219c1e782f1120a19fc4248593045a3aaa005c003000a005410e800d0306002c00fc0ef074600764428e0d093a264c020807708b9002e000801510de1dcc0028003000200344378183002a16cc0e981a3008a2184005883317b2219c00c84f3080a29a458a801b8376003e18a800e803300141e7800d03061a54251849d1b6212041828513001e1aa428f83688017000400681a3002a087417c832700120e3c0028003043a1a8c00582268013000c4918a390011) (ReplayFast.packedGroup 3 0xbc416a867b05ee0754179858502e20ec40098015108a315c0074015801a05c405b814b0401003e002800f1079004e1c8869080232a7c0034009800e03440048905027e000400180050262001c068800d001203bc0e988f5005e0bc433f81d1034e399c310828100bd00260018005000e034400485ab120a2a7c008881310b62114098802f00be0c8c2638355017500460018005000e034400482f703aa16ac178867f0cf62a7c32380df01c229e452c86cf05e613cc2f788c9093616041dc8041005e004402f84c7079e192414040118006001c0688a5909e60bdc0ea80e105e62a7c06f849b076224144188de7043d)) (q (ReplayFast.packedGroup 1 0xbc447a83a10cfe061c0cb8b6b02aa1c641b9400180060004002800d03a6068c022800b000e034407080df001203bc38c831905fa00442d98a790d2a) (ReplayFast.packedGroup 0 0x50d2a002c00380d1001216cc00082a5120a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470909 : (runProg 6 (evenMask 217) (s2470909,get4 s2470909 0) p2470909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h26 h28 h33 h58 h60 h64 h94 h106 h108 h114 h123 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470909 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z943 u3 3),(R Z1870 u108 108),(R u114 Z2786 114)⟩,⟨⟨(R u7 Z305 7),Z4102,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1148 7),Z2064,(R u57 Z2928 57)⟩,⟨Z526,(R (R Z1362 u28 28) u155 155),(R u14 Z2349 14),Z3292⟩,⟨Z754,Z1586,(R (R u114 Z2589 114) u122 122),Z3647⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4006 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z973,(R u101 (R Z1904 u69 69) 101),Z2811⟩,⟨⟨(R u7 Z342 7),Z4125,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1191,(R (R u106 Z2168 106) u122 122),(R u57 Z3013 57)⟩,⟨Z573,Z1426,Z2401,Z3319⟩,⟨Z777,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2642 u123 123),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4045,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1019,(R u101 Z1939 101),Z2856⟩,⟨⟨(R u1 Z398 1),Z4161,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1221,Z2228,(R u121 Z3143 121)⟩,⟨Z644,(R u94 Z1535 94),Z2435,Z3384⟩,⟨(R u1 Z823 1),Z1751,(R u114 Z2676 114),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z180,Z4067,Z180,Z180⟩,(R Z1073 u69 69),Z2029,Z2891⟩,⟨(R u106 Z481 106),(R u57 Z1250 57),(R u101 Z2307 101),Z3226⟩,⟨(R u7 Z716 7),Z1564,Z2488,Z3501⟩,⟨(R u114 Z897 114),Z1825,(R u37 Z2716 37),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3989,(R u65 Z21 65),(R u65 Z21 65)⟩,Z948,(R u37 Z1879 37),(R u114 Z2792 114)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4107,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1163 71),(R u121 (R u106 Z2093 106) 121),(R u121 Z2941 121)⟩,⟨Z538,(R (R Z1366 u28 28) u155 155),(R u106 Z2366 106),Z3299⟩,⟨(R u14 Z762 14),Z1591,Z2594,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4012 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1908 37),Z2824⟩,⟨⟨(R u71 Z363 71),Z4131,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1202,Z2188,(R u57 Z3106 57)⟩,⟨Z580,(R (R Z1443 u90 90) u124 124),Z2409,Z3324⟩,⟨Z794,(R u94 Z1644 94),Z2647,Z3813⟩⟩,⟨⟨⟨Z155,Z4050,Z155,Z155⟩,(R (R Z1046 u5 5) u22 22),(R u37 (R u7 Z1971 7) 37),Z2862⟩,⟨(R u65 Z424 65),Z1225,Z2232,Z3155⟩,⟨(R u14 Z653 14),(R u94 (R (R Z1551 u78 78) u90 90) 94),(R (R Z2460 u64 64) u176 176),Z3390⟩,⟨(R u65 Z849 65),(R u114 (R u106 Z1755 106) 114),Z2683,Z3914⟩⟩,⟨⟨⟨Z184,Z4072,Z184,Z184⟩,(R u94 Z1117 94),Z2035,Z2908⟩,⟨Z499,(R u121 Z1277 121),(R u101 Z2316 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z723 7),Z1569,(R u121 (R u114 Z2516 114) 121),Z3545⟩,⟨(R u114 Z909 114),(R Z1842 u164 164),(R u101 Z2740 101),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,Z956,(R u101 Z1890 101),(R u114 Z2796 114)⟩,⟨⟨(R u71 Z327 71),Z4113,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1171 71),(R u121 Z2106 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z546,Z1384,(R Z2379 u78 78),Z3306⟩,⟨(R u14 Z769 14),Z1597,(R Z2616 u179 179),Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,Z999,(R u37 Z1913 37),Z2833⟩,⟨⟨(R u71 Z367 71),Z4145,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1209,(R Z2195 u171 171),(R u57 Z3116 57)⟩,⟨(R Z594 u108 108),(R (R Z1469 u30 30) u157 157),Z2415,Z3351⟩,⟨Z804,(R u101 (R u65 Z1692 65) 101),(R u60 Z2655 60),Z3823⟩⟩,⟨⟨⟨Z159,Z4055,Z159,Z159⟩,Z1054,(R u101 (R u71 Z1997 71) 101),(R (R Z2880 u64 64) u184 184)⟩,⟨Z440,Z1231,(R u60 Z2242 60),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1555,Z2469,Z3427⟩,⟨(R u65 Z856 65),(R (R Z1787 u3 3) u33 33),Z2692,Z3924⟩⟩,⟨⟨⟨Z188,Z4078,Z188,Z188⟩,Z1129,Z2052,(R u57 Z2919 57)⟩,⟨Z512,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2325,Z3247⟩,⟨(R u71 Z739 71),Z1577,(R u121 Z2529 121),Z3610⟩,⟨Z921,Z1848,Z2755,Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4001 u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z966,(R u101 Z1896 101),Z2806⟩,⟨⟨Z334,Z4119,Z334,Z334⟩,Z1177,(R u106 Z2161 106),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z569 u28 28) u140 140),(R Z1391 u123 123),Z2388,(R Z3315 u124 124)⟩,⟨(R u14 Z773 14),Z1606,Z2626,Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4039,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1008,(R u101 Z1934 101),Z2841⟩,⟨⟨Z386,Z4151,Z386,Z386⟩,Z1215,(R (R Z2219 u108 108) u123 123),(R u121 Z3136 121)⟩,⟨(R Z598 u108 108),(R u94 Z1475 94),Z2427,Z3359⟩,⟨(R u1 Z814 1),Z1712,(R u60 Z2665 60),Z3866⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4061,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1062,Z2022,Z2886⟩,⟨(R u26 (R u14 Z452 14) 26),(R u57 (R u26 Z1242 26) 57),(R u37 Z2281 37),(R u94 Z3200 94)⟩,⟨(R u7 Z707 7),Z1559,(R Z2484 u108 108),Z3488⟩,⟨(R u26 Z878 26),Z1813,(R u37 Z2706 37),Z3936⟩⟩,⟨⟨⟨Z285,Z4090,Z285,Z285⟩,(R u7 Z1139 7),Z2056,(R u57 Z2924 57)⟩,⟨Z520,Z1341,(R u14 Z2339 14),(R Z3259 u123 123)⟩,⟨(R u71 Z746 71),Z1582,(R u114 Z2577 114),Z3635⟩,⟨Z932,(R Z1866 u108 108),(R u114 Z2780 114),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3986,(R u1 Z6 1),(R u1 Z6 1)⟩,Z944,(R u37 Z1873 37),Z2788⟩,⟨⟨(R u7 Z306 7),Z4103,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1149 7),(R u57 Z2076 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z529,(R (R Z1363 u28 28) u155 155),(R u106 Z2356 106),Z3293⟩,⟨Z758,Z1588,(R (R u114 Z2591 114) u122 122),Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4007 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,Z976,Z1905,Z2813⟩,⟨⟨(R u7 Z343 7),Z4128,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1199,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z3014 57)⟩,⟨Z574,Z1428,Z2404,Z3321⟩,⟨Z778,(R u94 Z1633 94),(R Z2644 u123 123),Z3773⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4046,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1020,(R u101 Z1941 101),Z2857⟩,⟨⟨(R u1 Z401 1),Z4163,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1222,(R u60 Z2229 60),(R u121 Z3144 121)⟩,⟨(R (R Z646 u69 69) u78 78),(R u94 Z1541 94),(R (R Z2456 u64 64) u176 176),Z3385⟩,⟨(R u65 Z840 65),(R u114 (R u106 Z1752 106) 114),(R u114 Z2677 114),Z3906⟩⟩,⟨⟨⟨Z181,Z4068,Z181,Z181⟩,(R Z1074 u69 69),Z2031,Z2892⟩,⟨(R (R Z487 u78 78) u90 90),(R u57 Z1251 57),(R u101 Z2310 101),Z3231⟩,⟨(R u7 Z719 7),Z1565,(R u57 Z2499 57),Z3505⟩,⟨Z902,Z1836,(R u101 Z2729 101),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3991,(R u65 Z22 65),(R u65 Z22 65)⟩,Z950,(R u37 Z1880 37),Z2793⟩,⟨⟨(R u71 Z319 71),Z4109,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1165 71),(R u121 (R u106 Z2096 106) 121),(R u121 Z2942 121)⟩,⟨Z540,Z1378,(R u106 Z2367 106),Z3300⟩,⟨Z764,Z1592,Z2606,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4013 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1909 37),Z2829⟩,⟨⟨(R u71 Z364 71),Z4140,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1203 u22 22),(R Z2191 u171 171),(R u57 Z3110 57)⟩,⟨Z583,(R (R Z1446 u90 90) u124 124),Z2411,Z3325⟩,⟨Z801,(R u94 Z1645 94),(R u60 Z2652 60),Z3816⟩⟩,⟨⟨⟨Z156,Z4052,Z156,Z156⟩,Z1050,(R u37 (R u7 Z1973 7) 37),Z2863⟩,⟨(R u65 Z427 65),Z1226,(R u60 Z2233 60),Z3158⟩,⟨(R u14 Z656 14),(R u94 (R (R Z1552 u78 78) u90 90) 94),(R (R Z2461 u64 64) u176 176),Z3422⟩,⟨(R u65 Z851 65),(R u114 (R u106 Z1758 106) 114),(R u114 Z2685 114),Z3916⟩⟩,⟨⟨⟨Z185,Z4074,Z185,Z185⟩,Z1118,Z2048,Z2909⟩,⟨Z500,(R u121 Z1279 121),(R u101 Z2317 101),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z725 7),Z1571,(R u121 (R u114 Z2519 114) 121),Z3547⟩,⟨(R Z911 u90 90),(R Z1843 u164 164),(R u101 Z2742 101),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,Z958,(R u101 Z1891 101),(R u114 Z2797 114)⟩,⟨⟨(R u71 Z328 71),Z4116,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1172 71),(R u121 Z2109 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z548,Z1388,Z2382,Z3310⟩,⟨(R u14 Z770 14),Z1598,(R Z2618 u179 179),Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4035,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1002,(R u37 Z1915 37),Z2834⟩,⟨⟨(R u71 Z368 71),Z4146,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1210,Z2207,(R u57 Z3117 57)⟩,⟨(R Z595 u108 108),(R (R Z1470 u30 30) u157 157),Z2418,Z3352⟩,⟨(R Z805 u78 78),(R u101 (R u65 Z1698 65) 101),(R u60 Z2656 60),Z3824⟩⟩,⟨⟨⟨Z160,Z4057,Z160,Z160⟩,Z1056,(R u101 (R u71 Z1999 71) 101),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u26 Z443 26),Z1232,(R u60 Z2243 60),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1556,Z2471,Z3430⟩,⟨Z859,(R (R Z1788 u3 3) u33 33),(R Z2698 u124 124),Z3926⟩⟩,⟨⟨⟨Z189,Z4080,Z189,Z189⟩,(R u7 Z1132 7),Z2053,(R u57 Z2920 57)⟩,⟨(R Z514 u3 3),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2329,Z3253⟩,⟨(R u71 Z740 71),Z1579,(R u121 Z2532 121),Z3613⟩,⟨Z922,Z1854,Z2767,Z3955⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4002 u22 22),Z35,Z35⟩,Z969,(R u101 Z1898 101),Z2807⟩,⟨⟨(R u7 Z339 7),Z4122,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1182,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3010 57)⟩,⟨(R (R Z570 u28 28) u140 140),(R Z1392 u123 123),Z2389,(R Z3316 u124 124)⟩,⟨(R u14 Z774 14),Z1614,Z2630,Z3753⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1012,(R u101 Z1936 101),Z2843⟩,⟨⟨Z387,Z4152,Z387,Z387⟩,Z1217,(R (R Z2220 u108 108) u123 123),(R u121 Z3137 121)⟩,⟨Z599,Z1499,Z2430,Z3372⟩,⟨(R u1 Z817 1),(R (R (R Z1737 u33 33) u42 42) u50 50),Z2666,Z3868⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4063,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1067,Z2025,Z2887⟩,⟨(R u26 Z454 26),(R u57 (R u26 Z1244 26) 57),(R u37 Z2285 37),(R u94 Z3204 94)⟩,⟨(R u7 Z710 7),Z1560,Z2485,Z3489⟩,⟨(R (R Z887 u22 22) u50 50),Z1814,(R u37 Z2708 37),Z3938⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4094,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u7 Z1141 7),Z2057,(R u57 Z2925 57)⟩,⟨Z522,Z1353,Z2343,(R Z3260 u123 123)⟩,⟨(R u71 Z748 71),Z1583,(R u114 Z2579 114),Z3641⟩,⟨Z935,Z1867,Z2781,(R Z3980 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3987,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z945,(R u37 Z1875 37),(R u114 Z2790 114)⟩,⟨⟨(R u7 Z315 7),Z4104,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1158 71),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨Z531,(R (R Z1364 u28 28) u155 155),Z2358,Z3294⟩,⟨(R u14 Z759 14),Z1589,(R (R u114 Z2592 114) u122 122),Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4009 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,Z982,(R u37 Z1906 37),Z2815⟩,⟨⟨(R u7 Z344 7),Z4129,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1200,Z2170,(R u57 Z3015 57)⟩,⟨Z575,Z1437,Z2406,Z3322⟩,⟨Z790,(R u94 Z1634 94),(R Z2645 u123 123),Z3774⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4048,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1021,Z1958,Z2858⟩,⟨⟨(R u65 Z415 65),Z4164,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1223,Z2230,(R u121 Z3149 121)⟩,⟨(R (R Z647 u69 69) u78 78),(R u94 (R (R Z1547 u78 78) u90 90) 94),(R (R Z2458 u64 64) u176 176),Z3386⟩,⟨(R u65 Z843 65),(R u106 Z1753 106),Z2679,Z3908⟩⟩,⟨⟨⟨Z182,Z4069,Z182,Z182⟩,(R Z1075 u69 69),Z2033,Z2906⟩,⟨Z493,(R u121 Z1274 121),(R u101 Z2311 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z720 7),Z1566,(R u57 Z2503 57),Z3506⟩,⟨(R u114 Z903 114),(R Z1839 u164 164),(R u101 Z2736 101),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R u65 Z23 65),(R u65 Z23 65)⟩,Z952,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2794⟩,⟨⟨(R u71 Z320 71),Z4110,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1167 71),(R u121 (R u106 Z2100 106) 121),(R u121 Z2943 121)⟩,⟨Z541,Z1379,Z2369,Z3304⟩,⟨Z765,Z1594,Z2613,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4015 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1910 37),Z2830⟩,⟨⟨(R u71 Z365 71),Z4142,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1205 u22 22),(R Z2193 u171 171),(R u57 Z3111 57)⟩,⟨Z584,Z1447,Z2412,Z3327⟩,⟨Z802,(R u94 Z1648 94),Z2653,Z3820⟩⟩,⟨⟨⟨Z157,Z4053,Z157,Z157⟩,Z1051,(R u37 (R u7 Z1974 7) 37),Z2869⟩,⟨(R u65 Z430 65),Z1227,(R u60 Z2240 60),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z659 14),Z1553,Z2463,Z3424⟩,⟨(R u65 Z853 65),Z1765,(R u114 Z2686 114),Z3919⟩⟩,⟨⟨⟨Z186,Z4075,Z186,Z186⟩,(R u94 Z1120 94),Z2050,Z2910⟩,⟨Z503,(R u121 Z1280 121),(R u101 Z2320 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z733 71),Z1572,(R u121 (R u114 Z2523 114) 121),Z3550⟩,⟨Z917,(R Z1844 u164 164),Z2748,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,Z961,(R u101 Z1892 101),(R u114 Z2798 114)⟩,⟨⟨(R u71 Z330 71),Z4117,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1174 71),(R u106 Z2148 106),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z553,(R Z1389 u123 123),Z2383,(R Z3312 u124 124)⟩,⟨(R u14 Z771 14),Z1600,(R Z2619 u179 179),Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4037,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1004,(R u101 Z1932 101),Z2837⟩,⟨⟨(R u71 Z369 71),Z4148,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1212,Z2214,(R u57 Z3118 57)⟩,⟨(R Z596 u108 108),(R (R Z1471 u30 30) u157 157),Z2420,Z3353⟩,⟨(R Z808 u78 78),(R u101 (R u65 Z1703 65) 101),Z2657,Z3825⟩⟩,⟨⟨⟨Z161,Z4058,Z161,Z161⟩,Z1058,(R u101 (R u71 Z2000 71) 101),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u26 (R u14 Z446 14) 26),Z1235,Z2276,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1557,(R Z2482 u108 108),Z3443⟩,⟨Z864,(R (R Z1791 u3 3) u33 33),Z2700,Z3930⟩⟩,⟨⟨⟨Z190,Z4083,Z190,Z190⟩,(R u7 Z1135 7),Z2054,(R u57 Z2922 57)⟩,⟨(R Z515 u3 3),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2332,Z3257⟩,⟨(R u71 Z742 71),Z1580,(R u114 Z2570 114),Z3632⟩,⟨Z924,Z1860,(R (R Z2776 u22 22) u50 50),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4004 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,Z970,(R u101 Z1899 101),Z2808⟩,⟨⟨(R u7 Z340 7),Z4123,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1187,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z3011 57)⟩,⟨(R (R Z571 u28 28) u140 140),(R Z1393 u123 123),Z2392,Z3317⟩,⟨Z775,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2636,Z3754⟩⟩,⟨⟨⟨Z87,Z4042,Z87,Z87⟩,Z1017,(R u101 Z1937 101),Z2850⟩,⟨⟨(R u1 Z389 1),Z4158,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1219,(R (R Z2221 u108 108) u123 123),(R u121 Z3138 121)⟩,⟨(R Z625 u5 5),(R u94 Z1528 94),Z2432,Z3373⟩,⟨(R u1 Z819 1),(R u106 Z1749 106),(R u60 Z2667 60),Z3896⟩⟩,⟨⟨⟨Z178,Z4064,Z178,Z178⟩,(R Z1070 u69 69),Z2026,Z2889⟩,⟨(R u26 (R u14 Z457 14) 26),(R u57 (R u26 Z1245 26) 57),(R u37 Z2291 37),(R Z3205 u122 122)⟩,⟨(R u7 Z713 7),Z1562,(R Z2486 u108 108),Z3491⟩,⟨Z891,Z1817,(R u37 Z2710 37),Z3940⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z4096,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u7 Z1145 7),Z2059,(R u57 Z2926 57)⟩,⟨Z523,Z1355,(R u14 Z2344 14),(R Z3262 u123 123)⟩,⟨(R u71 Z749 71),Z1584,(R u114 Z2583 114),Z3644⟩,⟨(R Z938 u3 3),(R Z1868 u108 108),Z2783,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3988,(R u65 Z19 65),(R u65 Z19 65)⟩,Z947,(R u37 Z1876 37),(R u114 Z2791 114)⟩,⟨⟨(R u7 Z316 7),Z4106,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1161 71),(R u57 Z2083 57),(R u121 Z2940 121)⟩,⟨Z535,(R (R Z1365 u28 28) u155 155),(R u106 Z2361 106),Z3298⟩,⟨(R u14 Z761 14),Z1590,(R (R u114 Z2593 114) u122 122),Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4010 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1907 37),Z2817⟩,⟨⟨(R u71 Z361 71),Z4130,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1201,Z2185,Z3105⟩,⟨Z577,(R (R Z1442 u90 90) u124 124),Z2408,Z3323⟩,⟨Z791,Z1641,(R Z2646 u123 123),Z3811⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,Z1022,(R u37 (R u7 Z1962 7) 37),Z2859⟩,⟨⟨(R u65 Z418 65),Z4167,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1224,(R u60 Z2231 60),(R u121 Z3150 121)⟩,⟨(R (R Z650 u69 69) u78 78),(R u94 (R Z1548 u90 90) 94),(R (R Z2459 u64 64) u176 176),Z3388⟩,⟨(R u65 Z847 65),(R u114 Z1754 114),Z2680,Z3910⟩⟩,⟨⟨⟨Z183,Z4071,Z183,Z183⟩,(R u94 Z1107 94),Z2034,Z2907⟩,⟨Z496,(R u121 Z1276 121),(R u101 Z2313 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z722 7),Z1568,(R (R Z2511 u33 33) u50 50),Z3524⟩,⟨(R u114 Z906 114),(R Z1841 u164 164),(R u101 Z2738 101),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3994,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R u101 Z1889 101),Z2795⟩,⟨⟨(R u71 Z321 71),Z4112,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1169 71),(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨Z545,Z1381,(R u106 Z2372 106),Z3305⟩,⟨Z768,Z1595,(R Z2615 u179 179),Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4016 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1911 37),Z2832⟩,⟨⟨(R u71 Z366 71),Z4143,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1206 u22 22),(R Z2194 u171 171),(R u57 Z3112 57)⟩,⟨Z593,(R (R Z1468 u30 30) u157 157),Z2414,Z3328⟩,⟨Z803,Z1657,Z2654,Z3821⟩⟩,⟨⟨⟨Z158,Z4054,Z158,Z158⟩,Z1053,(R u101 (R u71 Z1988 71) 101),Z2875⟩,⟨Z436,Z1228,Z2241,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z665 14),Z1554,Z2464,Z3425⟩,⟨(R u65 Z854 65),Z1773,(R u114 Z2689 114),Z3920⟩⟩,⟨⟨⟨Z187,Z4077,Z187,Z187⟩,Z1125,Z2051,Z2911⟩,⟨Z509,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2322 101),Z3240⟩,⟨(R u71 Z736 71),Z1574,(R u121 Z2525 121),Z3609⟩,⟨Z919,Z1847,Z2753,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4000 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,Z964,(R u101 Z1895 101),Z2799⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4118,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1175 71),(R u106 Z2152 106),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R Z567 u28 28) u140 140),(R Z1390 u123 123),Z2385,(R Z3313 u124 124)⟩,⟨(R u14 Z772 14),Z1603,(R Z2620 u179 179),Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4038,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1005,(R u101 Z1933 101),Z2839⟩,⟨⟨(R u71 Z370 71),Z4149,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1213,(R (R Z2217 u108 108) u123 123),(R u121 Z3132 121)⟩,⟨(R Z597 u108 108),(R (R Z1472 u30 30) u157 157),Z2424,Z3357⟩,⟨Z811,(R u101 (R u65 Z1704 65) 101),(R u60 Z2664 60),Z3854⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4060,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1060,Z2011,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u14 Z451 14),(R u57 (R u26 Z1239 26) 57),(R u37 Z2278 37),(R u94 Z3194 94)⟩,⟨Z705,Z1558,(R Z2483 u108 108),Z3446⟩,⟨(R u26 Z866 26),Z1799,(R u37 Z2703 37),Z3932⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4088,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u7 Z1137 7),Z2055,(R u57 Z2923 57)⟩,⟨(R Z519 u3 3),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u14 Z2333 14),(R Z3258 u123 123)⟩,⟨(R u71 Z745 71),Z1581,(R u114 Z2573 114),Z3633⟩,⟨Z926,(R Z1865 u108 108),(R (R Z2778 u22 22) u50 50),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4005 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,(R u101 Z1901 101),Z2810⟩,⟨⟨(R u7 Z341 7),Z4124,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1189,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3012 57)⟩,⟨(R (R Z572 u28 28) u140 140),Z1425,Z2394,Z3318⟩,⟨Z776,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2641 u123 123),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4043,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1018,(R u101 Z1938 101),Z2855⟩,⟨⟨(R u1 Z392 1),Z4160,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1220,(R Z2222 u123 123),(R u121 Z3142 121)⟩,⟨Z637,(R u94 Z1530 94),Z2434,Z3382⟩,⟨(R u1 Z821 1),(R u114 Z1750 114),(R u114 Z2674 114),Z3900⟩⟩,⟨⟨⟨Z179,Z4066,Z179,Z179⟩,(R Z1072 u69 69),Z2028,Z2890⟩,⟨(R u106 Z470 106),(R u57 Z1248 57),(R u101 Z2304 101),Z3211⟩,⟨(R u7 Z714 7),Z1563,(R Z2487 u108 108),Z3500⟩,⟨(R u114 Z894 114),Z1818,(R u37 Z2712 37),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4100,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1146 7),Z2060,(R u57 Z2927 57)⟩,⟨Z525,Z1358,(R u14 Z2345 14),(R Z3263 u123 123)⟩,⟨(R u71 Z751 71),Z1585,(R (R u114 Z2588 114) u122 122),Z3645⟩,⟨(R Z940 u3 3),(R Z1869 u108 108),(R u114 Z2784 114),Z3983⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470909 ok2470909)
