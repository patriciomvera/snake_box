import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2425682 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362894422) (lf 155653) (lf 155653)) (lf 127004935774371) (lf 6510223433) (lf 60480388137040)) (node (lf 9887797121270329483268) (lf 7449468971) (lf 5973286937) (lf 69827243663423)) (node (lf 117108525670533) (lf 1024061) (lf 15101272273) (lf 3342667)) (node (lf 12819095703) (lf 98530627489893313900199942) (lf 860233) (lf 139648178307096))) (node (node (node (lf 4630585349) (lf 125357748158536) (lf 4630585349) (lf 4630585349)) (lf 468400752277372964) (lf 14430150867) (lf 2056419)) (node (lf 1695903) (lf 3288703017) (lf 1794259) (lf 17249067261)) (node (lf 7895918115861830975622) (lf 140200551833759) (lf 15504007331) (lf 10200743943)) (node (lf 15100813471) (lf 128107668906183) (lf 7449960491) (lf 94569274638376))) (node (node (node (lf 73735) (lf 17046683727) (lf 73735) (lf 73735)) (lf 6789194545579406164104) (lf 14295802005) (lf 17114783927)) (node (lf 14027202705) (lf 491556) (lf 14295867549) (lf 3244303)) (node (lf 6789122479188201341064) (lf 565315) (lf 1892455) (lf 1695751)) (node (lf 8338730055520019054755) (lf 1695949) (lf 7315693613) (lf 13087637548))) (node (node (node (lf 79791760533807327459983364) (lf 139653010145376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 33538393350181) (lf 48934106603545) (lf 16980599019)) (node (lf 1946329107) (lf 9076653869361651925142) (lf 140202833862871) (lf 3326247)) (node (lf 270233571774595084) (lf 97926090784102505085681668) (lf 7047274597) (lf 17046757502)) (node (lf 125905424130211) (lf 13758931085) (lf 7449960551) (lf 14228570196)))) (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (lf 100617059360931) (lf 101553310987325458780586000) (lf 59380607877168)) (node (lf 918820095555379332) (lf 11879702699) (lf 123709622509769) (lf 572024230804963390)) (node (lf 47830836387863) (lf 8389107757) (lf 9445746397715736690848) (lf 3277151)) (node (lf 1318945) (lf 7896134315035445444742) (lf 128108608659657) (lf 10469531676))) (node (node (node (lf 9463472261) (lf 14227767375) (lf 9463472261) (lf 9463472261)) (lf 97318121824421) (lf 14430134419) (lf 1859763)) (node (lf 2214731785) (lf 97318524526761) (lf 16980386011) (lf 3162371)) (node (lf 18143619751945) (lf 17248542897) (lf 59930162274341) (lf 11274616839)) (node (lf 10805780625) (lf 128106595131529) (lf 16040943843) (lf 109962437656616))) (node (node (node (lf 1122439) (lf 125358553464916) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 4353854988144777773078) (lf 1144050110474928310)) (node (lf 5570207763) (lf 4026826772) (lf 1008926177527169180) (lf 3211543)) (node (lf 7969822190145161576584) (lf 1614019) (lf 4353900032388126785574) (lf 14228185172)) (node (lf 3020202019) (lf 1925327) (lf 68726792429645) (lf 116559775957036))) (node (node (node (lf 110511187370117) (lf 138553901154406) (lf 110511187370117) (lf 110511187370117)) (lf 3984766962290204639244) (lf 5973401673) (lf 2072701)) (node (lf 46731190542357) (lf 12416639145) (lf 140202699612319) (lf 3178821)) (node (lf 720662262378037388) (lf 125907840344261) (lf 860263) (lf 12215058456)) (node (lf 125905424130181) (lf 663631) (lf 7449927727) (lf 15436529766)))) (node (node (node (node (lf 1335431) (lf 16913031292) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 1008921229322190992) (lf 1007715)) (node (lf 253959) (lf 11745452199) (lf 123709622493337) (lf 140204578824415)) (node (lf 118207768879251) (lf 8523341871) (lf 6778806307) (lf 3178861)) (node (lf 53328528777233) (lf 44535120453701) (lf 128108541542600) (lf 13892812828))) (node (node (node (lf 10000375941) (lf 15033172047) (lf 10000375941) (lf 10000375941)) (lf 97318121824393) (lf 48384216547348) (lf 1040503)) (node (lf 5436088337) (lf 97318390276241) (lf 16980336797) (lf 3252619)) (node (lf 396334361072533512) (lf 17248428193) (lf 486445941139210276) (lf 1490951)) (node (lf 8264866511433774596240) (lf 8560226109437932765320) (lf 7315742821) (lf 117659019165736))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 7181017131) (lf 8191327264458147414166) (lf 8389615707)) (node (lf 12013723795) (lf 105015642841255) (lf 69825498701915) (lf 3277083)) (node (lf 1946378259) (lf 1613893) (lf 131407143297191) (lf 15033491552)) (node (lf 2751766533) (lf 1053962173398220994) (lf 130307900350637) (lf 126455380754476))) (node (node (lf 110512261177481) (lf 1062946280693907620) (lf 6510288981) (lf 68727664902204)) (node (lf 5704491029) (lf 101717040758936) (lf 9371950412022486253726) (lf 3342661)) (node (lf 6375596059) (lf 125907571875973) (lf 7047274537) (lf 10201194520)) (node (lf 1026915284114751620) (lf 1712335) (lf 140203773452463) (lf 13423370312)))) (node (node (node (node (lf 873787397950718084) (lf 13893173320) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663461) (lf 5704933395) (lf 2056439)) (node (lf 1302673) (lf 8781505959783715651750) (lf 1008925627771322520) (lf 9445881521099197104318)) (node (lf 100615985488019) (lf 17114325175) (lf 15504023779) (lf 3342703)) (node (lf 10625756950164884619280) (lf 3837319124235667931144) (lf 1925227) (lf 125354795368476))) (node (node (node (lf 13221666949) (lf 15435874383) (lf 13221666949) (lf 13221666949)) (lf 128104984289445) (lf 14295916741) (lf 8523800663)) (node (lf 10805715081) (lf 12282388643) (lf 16980385997) (lf 3326217)) (node (lf 119307280507029) (lf 140750240481440) (lf 1062977070778040484) (lf 1597575)) (node (lf 11208532131) (lf 745549) (lf 59930565189677) (lf 138549740404776))) (node (node (node (lf 40133852274697) (lf 139652339056726) (lf 40133852274697) (lf 40133852274697)) (lf 129204227498147) (lf 9076798001593970114710) (lf 1040507)) (node (lf 7748434236364146507923) (lf 135802505322663) (lf 69825364451415) (lf 3178789)) (node (lf 1286173) (lf 46734143692805) (lf 9076843046387410583718) (lf 15436144742)) (node (lf 6778363941) (lf 14027432133) (lf 130307497500845) (lf 1597622))) (node (node (lf 7379454313395251101828) (lf 1433647) (lf 5973385241) (lf 16980599021)) (node (lf 117108525670547) (lf 67074236170266) (lf 53332622835744) (lf 3162443)) (node (lf 12819112095) (lf 8412634141899923931268) (lf 7047258153) (lf 123155503644696)) (node (lf 56628003282983) (lf 1712209) (lf 1144045712428351662) (lf 1695939))))) (node (node (node (node (node (lf 286739) (lf 15033172035) (lf 286739) (lf 286739)) (lf 100617059377319) (lf 53331750363153) (lf 60480388137008)) (node (lf 95118293082253) (lf 4228243495) (lf 123709622509781) (lf 69826438225983)) (node (lf 702645114753925252) (lf 4094009373) (lf 17248821465) (lf 3244369)) (node (lf 14966579351) (lf 98531217785703672605851654) (lf 860201) (lf 92369446043676))) (node (node (node (lf 1409392645) (lf 126457259802696) (lf 1409392645) (lf 1409392645)) (lf 468396903785332744) (lf 14698586323) (lf 2056403)) (node (lf 1695919) (lf 3288702993) (lf 2056411) (lf 17249067233)) (node (lf 1253401) (lf 1144019320927797406) (lf 15772442787) (lf 10201653272)) (node (lf 10805813401) (lf 128106595147913) (lf 4501501009324950700074) (lf 12215189544))) (node (node (node (lf 188423) (lf 17047347326) (lf 188423) (lf 188423)) (lf 8560118009301034123428) (lf 972894631594852500) (lf 16577781975)) (node (lf 7674638256168252833928) (lf 491540) (lf 16980287645) (lf 3260687)) (node (lf 7969714099905612644488) (lf 581699) (lf 61029808365639) (lf 1105999)) (node (lf 1351717) (lf 1679555) (lf 8389501005) (lf 109962706092076))) (node (node (node (lf 84122371432581) (lf 126459138850916) (lf 84122371432581) (lf 84122371432581)) (lf 59926672416805) (lf 53332287348809) (lf 16980599003)) (node (lf 46731190509587) (lf 9076626847213796245654) (lf 123710025162911) (lf 3309867)) (node (lf 10537361549) (lf 97926681079912863791333380) (lf 7047274597) (lf 85772107743256)) (node (lf 125905692565667) (lf 1941709) (lf 8523735147) (lf 14362787926)))) (node (node (node (node (lf 1335429) (lf 15435874371) (lf 1335429) (lf 1335429)) (lf 127005338427555) (lf 123709085524113) (lf 1007735)) (node (lf 918828891648401540) (lf 11879702695) (lf 123709622509721) (lf 572024230268092478)) (node (lf 10256524826167014998022) (lf 8389107741) (lf 1859683) (lf 3318163)) (node (lf 53328528793629) (lf 8486430125394151096454) (lf 128108608659625) (lf 13087506460))) (node (node (node (lf 10000343173) (lf 14228774996) (lf 10000343173) (lf 10000343173)) (lf 92919941079177) (lf 1744981) (lf 1728691)) (node (lf 3288473609) (lf 11879702701) (lf 15101288605) (lf 3187075)) (node (lf 396334361072549908) (lf 17248542881) (lf 486445941139456068) (lf 11275395112)) (node (lf 123705863905425) (lf 128107668971721) (lf 16846282987) (lf 11274936360))) (node (node (node (lf 1237127) (lf 126458065109076) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 4353827965996922093590) (lf 2056315)) (node (lf 10134659219) (lf 105015777091763) (lf 1135030266031079580) (lf 3227927)) (node (lf 7969822190145161560200) (lf 1630403) (lf 4353927054535982366758) (lf 14362001415)) (node (lf 6778298403) (lf 1794243) (lf 68726792233005) (lf 117659287601196))) (node (node (node (lf 110512261111941) (lf 139653412798566) (lf 110512261111941) (lf 110512261111941)) (lf 97318390292645) (lf 48934106505241) (lf 8389607532)) (node (lf 1677893637) (lf 12416639129) (lf 140202699579551) (lf 3195205)) (node (lf 2214846487) (lf 112713432342661) (lf 7047274569) (lf 10201096216)) (node (lf 125905692565637) (lf 647239) (lf 8523735087) (lf 16912924796)))) (node (node (node (node (lf 1335443) (lf 17046683715) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 1728595) (lf 1007699)) (node (lf 647199) (lf 12819226791) (lf 119311307448473) (lf 9445881521099734106334)) (node (lf 100615985504407) (lf 8523341855) (lf 7181492323) (lf 3244397)) (node (lf 53328528744465) (lf 40136939708425) (lf 128108541542568) (lf 116558702215196))) (node (node (node (lf 11074117765) (lf 15034081376) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 396363501956268052) (lf 974951)) (node (lf 5436219409) (lf 11879686289) (lf 15101239501) (lf 3293443)) (node (lf 88520954929301) (lf 104465954111648) (lf 130307497681093) (lf 1491079)) (node (lf 1335331) (lf 8560262138234951729288) (lf 8389501035) (lf 123156577386536))) (node (node (node (lf 22541666164741) (lf 125358687682646) (lf 22541666164741) (lf 22541666164741)) (lf 10994736874783114616866) (lf 9076798002144061571222) (lf 1024123)) (node (lf 14161207443) (lf 105015642841239) (lf 69825498701911) (lf 3178785)) (node (lf 6107144219) (lf 46734412161093) (lf 9076870068535266394310) (lf 15301640199)) (node (lf 6778331173) (lf 5436448837) (lf 139104127639725) (lf 138550008840236))) (node (node (lf 110512261243017) (lf 1062946280693907596) (lf 53332287332377) (lf 8389492796)) (node (lf 5704425477) (lf 34088887336986) (lf 1843297) (lf 3211591)) (node (lf 4228112407) (lf 125908377247941) (lf 57731273269289) (lf 13892780056)) (node (lf 1026915284316102788) (lf 1695943) (lf 1144045712696983758) (lf 647235)))) (node (node (node (node (lf 1089541) (lf 116561655005256) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 6107619411) (lf 2023651)) (node (lf 1433745) (lf 1450033) (lf 6376087579) (lf 9445881518900173848766)) (node (lf 118209782145171) (lf 17114325167) (lf 15772459235) (lf 3252619)) (node (lf 10805829789) (lf 3837319128084159971336) (lf 7449976939) (lf 126454307012636))) (node (node (node (lf 13221798021) (lf 15436734566) (lf 13221798021) (lf 13221798021)) (lf 128105521160357) (lf 14295916693) (lf 7986798679)) (node (lf 11879456905) (lf 12282388627) (lf 15101173917) (lf 3244301)) (node (lf 88520954929289) (lf 1153025970560958624) (lf 1044961022799544484) (lf 13422362631)) (node (lf 11476967587) (lf 745551) (lf 68726792478765) (lf 139649252048936))) (node (node (node (lf 40134926016521) (lf 125359358771296) (lf 40134926016521) (lf 40134926016521)) (lf 128654538793122) (lf 1777753) (lf 1007723)) (node (lf 1220629) (lf 135802505322647) (lf 69825364418591) (lf 3211559)) (node (lf 18143888236565) (lf 55530236715013) (lf 9076870068535266164902) (lf 16912449543)) (node (lf 6778298373) (lf 1712333) (lf 139104127393965) (lf 13423263816))) (node (node (lf 1155085) (lf 3288719399) (lf 6510288969) (lf 17249050861)) (node (lf 86321931657349) (lf 67074370387994) (lf 436900846807679008) (lf 3195211)) (node (lf 14966595743) (lf 8412670172895966150788) (lf 7047258185) (lf 125354526933016)) (node (lf 10846892702916925472774) (lf 53331750395977) (lf 7449976913) (lf 14227767363))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 5436416017) (lf 495455339618631728)) (node (lf 112711552868493) (lf 7449468967) (lf 119311441764553) (lf 572024230805094494)) (node (lf 954848892909928580) (lf 8389107741) (lf 17248821457) (lf 3227987)) (node (lf 14966841503) (lf 98531217821735768159698950) (lf 7047028777) (lf 94568469331996))) (node (node (node (lf 2483200005) (lf 138551887888456) (lf 2483200005) (lf 2483200005)) (lf 468400752277372936) (lf 14295916691) (lf 2056371)) (node (lf 927837191354318982) (lf 3288670225) (lf 1794203) (lf 17249050849)) (node (lf 18143619768341) (lf 12819308705) (lf 1876069) (lf 10469212167)) (node (lf 10805813393) (lf 128107132035269) (lf 16040960235) (lf 11274838056))) (node (node (node (lf 319495) (lf 117661971955796) (lf 319495) (lf 319495)) (lf 8560118005452542083208) (lf 1761367) (lf 16577781943)) (node (lf 1204243) (lf 294932) (lf 16980222109) (lf 3326223)) (node (lf 7969822190145161576596) (lf 680003) (lf 4353927054535982596166) (lf 1695879)) (node (lf 2751766563) (lf 1925325) (lf 8389500973) (lf 11543371820))) (node (node (node (lf 92918464454789) (lf 138553766936676) (lf 92918464454789) (lf 92918464454789)) (lf 59927477755949) (lf 6510288983) (lf 17114816747)) (node (lf 5704425491) (lf 9076653869361651826838) (lf 140202833862815) (lf 3178801)) (node (lf 10805813389) (lf 97926681115943859833552900) (lf 57731273498697) (lf 92369177608216)) (node (lf 95119098552453) (lf 1679501) (lf 7449960495) (lf 15033876576)))) (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 1008921229322191048) (lf 974947)) (node (lf 918828892453707908) (lf 12819243183) (lf 119311441666201) (lf 572022031244836926)) (node (lf 10256777031044682629126) (lf 68723570745373) (lf 6913040483) (lf 3342687)) (node (lf 53328528793625) (lf 8486466157489704943750) (lf 128108608430249) (lf 109961632350236))) (node (node (node (lf 11074084997) (lf 14362001487) (lf 11074084997) (lf 11074084997)) (lf 128104447402149) (lf 46734814781461) (lf 1126035161941164210)) (node (lf 5435957257) (lf 11879702697) (lf 16980336853) (lf 3195139)) (node (lf 396330512580509704) (lf 17248493745) (lf 486445941139456036) (lf 11543085063)) (node (lf 15100813465) (lf 8560262142083443769540) (lf 9224444023324234498218) (lf 13892911144))) (node (node (node (lf 1368199) (lf 138552693194836) (lf 1368199) (lf 1368199)) (lf 3154485291) (lf 4353854988144777674774) (lf 8523849851)) (node (lf 14161191059) (lf 101717107957927) (lf 1826911) (lf 3277079)) (node (lf 1269787) (lf 1728707) (lf 131407277777095) (lf 14362402902)) (node (lf 3020234789) (lf 1925315) (lf 110016824868412175078228012) (lf 123156845821996))) (node (node (node (lf 92919001391241) (lf 139654889193596) (lf 92919001391241) (lf 92919001391241)) (lf 95119232770189) (lf 5973401625) (lf 68727664902204)) (node (lf 5704458261) (lf 101717107875993) (lf 8265145767599913156766) (lf 3227973)) (node (lf 4228128799) (lf 125908377215173) (lf 7047274537) (lf 13087473688)) (node (lf 774711505958748292) (lf 778319) (lf 110621361574202983892762670) (lf 17047142526)))) (node (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 5839167571) (lf 811091)) (node (lf 647215) (lf 16040452263) (lf 123709622395033) (lf 9445881521099734106302)) (node (lf 118208171548823) (lf 12819292335) (lf 6913024035) (lf 3309933)) (node (lf 10625473221738958618640) (lf 44535120437257) (lf 128108541313192) (lf 117658213859356))) (node (node (node (lf 13221601413) (lf 15301640271) (lf 13221601413) (lf 13221601413)) (lf 128104447402121) (lf 48384216432660) (lf 974935)) (node (lf 9731940489) (lf 11879653521) (lf 16980386005) (lf 3326211)) (node (lf 84122774184073) (lf 140750240546992) (lf 130307766132933) (lf 1597447)) (node (lf 2617548835) (lf 8560262142083443769480) (lf 7315742765) (lf 125355600674856))) (node (node (node (lf 40134925950981) (lf 126458199326806) (lf 40134925950981) (lf 40134925950981)) (lf 96218878664867) (lf 9076770979996205891734) (lf 8523833451)) (node (lf 12013756563) (lf 100617327796375) (lf 53332690001951) (lf 3277089)) (node (lf 10404368998033204142098) (lf 55530505183301) (lf 9076870068535266394278) (lf 15301927012)) (node (lf 55528088969221) (lf 7315529805) (lf 139104127590605) (lf 139649520484396))) (node (node (lf 6198790635083801870468) (lf 1062944631225090188) (lf 5973385289) (lf 141304224768237)) (node (lf 86321931657363) (lf 67074370535466) (lf 53332622901328) (lf 3227975)) (node (lf 6375596055) (lf 125908377182341) (lf 860261) (lf 116558433779736)) (node (lf 1368103) (lf 1827023) (lf 1076488969238724782) (lf 1695811)))) (node (node (node (node (lf 1409359877) (lf 117661166649416) (lf 1409359877) (lf 1409359877)) (lf 26940786663433) (lf 5839151123) (lf 2023635)) (node (lf 1695889) (lf 3288719405) (lf 549490837693284378) (lf 9408965512754617893054)) (node (lf 118209782210711) (lf 17114325151) (lf 15369789603) (lf 3187075)) (node (lf 10805829785) (lf 3837319128084159954952) (lf 7315742819) (lf 138548935098396))) (node (node (node (lf 7231862348606289805445) (lf 16912449615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447385737) (lf 14564368581) (lf 17114783975)) (node (lf 14026940553) (lf 100067571941522) (lf 16980385949) (lf 3162383)) (node (lf 119307817394327) (lf 140749837828256) (lf 1062975421309026468) (lf 13422878792)) (node (lf 12013838499) (lf 876623) (lf 8389501029) (lf 12215222316))) (node (node (node (lf 40134926082057) (lf 126458870415456) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 53332287348821) (lf 1007707)) (node (lf 1677893651) (lf 7010591510958326464662) (lf 105784551419033653416149022) (lf 3227943)) (node (lf 270233571774644244) (lf 55531042086981) (lf 9076870067985174806694) (lf 16912539772)) (node (lf 88255274378863047984037892) (lf 1679557) (lf 1135037413930401964) (lf 1491023))) (node (node (lf 24740957888517) (lf 4228259887) (lf 53332287234073) (lf 140754468946156)) (node (lf 117108525703317) (lf 499757) (lf 53332220182560) (lf 3244363)) (node (lf 10671579287) (lf 1630279) (lf 7047258153) (lf 126454038577176)) (node (lf 10847144907794593103878) (lf 5436448841) (lf 7449976881) (lf 14228676692))))) (node (node (node (node (node (lf 1106053) (lf 15301640259) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 6510223377) (lf 60480119504944)) (node (lf 95118293049477) (lf 7449600047) (lf 119311441764505) (lf 572024230805094462)) (node (lf 1237015) (lf 4094009373) (lf 141302345441489) (lf 3277139)) (node (lf 8191210140627843104918) (lf 127008023060679) (lf 7047028777) (lf 12215091228))) (node (node (node (lf 4630683653) (lf 139651399532616) (lf 4630683653) (lf 4630683653)) (lf 468400752277356552) (lf 14698602707) (lf 1859795)) (node (lf 1187857) (lf 11215841098488869093392) (lf 15101288661) (lf 141304291885280)) (node (lf 13745439023113) (lf 17248542905) (lf 55531981545509) (lf 10470088732)) (node (lf 15100813469) (lf 128107668906181) (lf 16846266603) (lf 13087604776))) (node (node (node (lf 581639) (lf 123159530176596) (lf 581639) (lf 581639)) (lf 8560118009301034123400) (lf 4353854988144777773126) (lf 16577650871)) (node (lf 1812111379) (lf 4026826772) (lf 1135030266031145164) (lf 3162391)) (node (lf 7969822186296669536392) (lf 811075) (lf 4353927054535982596134) (lf 14227767303)) (node (lf 55528088969251) (lf 1794255) (lf 7315497005) (lf 13892943916))) (node (node (node (lf 92919001325701) (lf 139653278580836) (lf 92919001325701) (lf 92919001325701)) (lf 59927477723173) (lf 53332287348761) (lf 17114816731)) (node (lf 1946361877) (lf 9076653868811560468630) (lf 140202699612375) (lf 3350935)) (node (lf 10537312397) (lf 117111747322053) (lf 57731273498665) (lf 94568200896536)) (node (lf 125905692598437) (lf 1695823) (lf 8523735143) (lf 15302312036)))) (node (node (node (node (lf 1204359) (lf 16912449603) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 941365585509941392) (lf 974931)) (node (lf 647185) (lf 16040468655) (lf 123709622493385) (lf 141304358887647)) (node (lf 100615582834835) (lf 1564735) (lf 7181475939) (lf 3309923)) (node (lf 53328528777241) (lf 1646665) (lf 128108474212521) (lf 10469629980))) (node (node (node (lf 13221568645) (lf 14362992726) (lf 13221568645) (lf 13221568645)) (lf 101716705222823) (lf 48384216547396) (lf 2023543)) (node (lf 3288604689) (lf 11879686313) (lf 14698586269) (lf 3227907)) (node (lf 396334361072549896) (lf 17248493729) (lf 468429893160960036) (lf 11543830572)) (node (lf 15100813457) (lf 7969930299079227113608) (lf 1941613) (lf 116559507521576))) (node (node (node (lf 1630343) (lf 139652204838996) (lf 1630343) (lf 1630343)) (lf 3020251171) (lf 9076798002144061571270) (lf 8389615723)) (node (lf 10403111059) (lf 101717107859607) (lf 53332690034775) (lf 3244315)) (node (lf 2080612379) (lf 1859779) (lf 131407277777063) (lf 15033171975)) (node (lf 55528357437477) (lf 1925339) (lf 139104127639781) (lf 125355869110316))) (node (node (lf 110511187435657) (lf 792728653582860428) (lf 53332287332425) (lf 8389607484)) (node (lf 1946329093) (lf 12416524441) (lf 9371954918371161129118) (lf 3293509)) (node (lf 6375612447) (lf 117111478853765) (lf 7047274569) (lf 109961363914776)) (node (lf 1026915284316102818) (lf 909391) (lf 140203773485287) (lf 13422362691)))) (node (node (node (node (lf 1597603) (lf 13422420040) (lf 1597603) (lf 1597603)) (lf 1384489) (lf 6107603027) (lf 67078128943186)) (node (lf 9961593105864873607174) (lf 16040583343) (lf 1008925627905638600) (lf 9445881521099733975230)) (node (lf 118209782161559) (lf 12819292319) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 10625756950164884652048) (lf 3837319128084159971396) (lf 128108407095464) (lf 123155772080156))) (node (node (node (lf 11074183301) (lf 15302516836) (lf 11074183301) (lf 11074183301)) (lf 97318121808009) (lf 14564368595) (lf 8523800679)) (node (lf 14026940557) (lf 797232803100295312) (lf 15101239453) (lf 3350935)) (node (lf 101715094462613) (lf 140750240546976) (lf 1062977070778040516) (lf 1105987)) (node (lf 2885984291) (lf 647245) (lf 68726792478821) (lf 126455112319016))) (node (node (node (lf 22541666230281) (lf 138552827412566) (lf 22541666230281) (lf 22541666230281)) (lf 129204361732267) (lf 9076798002144061472918) (lf 8523833435)) (node (lf 14161240211) (lf 105015642742935) (lf 69825498701855) (lf 3326241)) (node (lf 119857371898002) (lf 55531042054213) (lf 8781695141208057757862) (lf 15435874311)) (node (lf 3020201989) (lf 7315497029) (lf 139104127590573) (lf 1491011))) (node (node (lf 7379382255801213173892) (lf 1062946280693858444) (lf 48933972287513) (lf 17249050875)) (node (lf 117108257235091) (lf 67074370535450) (lf 53332622901280) (lf 3342663)) (node (lf 10805829783) (lf 7822338331541218279556) (lf 7047258185) (lf 117657945423896)) (node (lf 56627600613411) (lf 1958095) (lf 1144045712696787118) (lf 1597519)))) (node (node (node (node (lf 2483101701) (lf 123158724870216) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 102157552558725185994768402) (lf 2023603)) (node (lf 1433759) (lf 3288719401) (lf 1827035) (lf 141304359002337)) (node (lf 6715326495144419672198) (lf 140200551833775) (lf 15772475619) (lf 3219847)) (node (lf 123705863954585) (lf 128106595147973) (lf 7449960547) (lf 139648446742556))) (node (node (node (lf 1105927) (lf 16913129596) (lf 1105927) (lf 1105927)) (lf 128105521225897) (lf 14564368533) (lf 17114783959)) (node (lf 11879587985) (lf 4093943829) (lf 16980287693) (lf 3211535)) (node (lf 119307280507017) (lf 1597507) (lf 1062977070777794724) (lf 647175)) (node (lf 11476983971) (lf 12175328519692063703106) (lf 7315693645) (lf 11543273516))) (node (node (node (lf 79790579942186610048679940) (lf 138553498501216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 59926403964965) (lf 5973401685) (lf 17114833147)) (node (lf 46730922074131) (lf 9076653869361651925158) (lf 140202833862875) (lf 3309863)) (node (lf 270233571774644236) (lf 55531042021381) (lf 1908841) (lf 17046683655)) (node (lf 95119098552483) (lf 15906480325) (lf 1957999) (lf 1695926))) (node (node (lf 42334217805837) (lf 7449485359) (lf 6510288921) (lf 2089087)) (node (lf 117108257235077) (lf 499741) (lf 15101321377) (lf 3293515)) (node (lf 12819095707) (lf 56630687899719) (lf 57731139051561) (lf 138548666662936)) (node (lf 100616656707747) (lf 6510223437) (lf 7315529777) (lf 14362001475))))))
set_option maxRecDepth 524288 in
private def p2425682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd2c1c54a2d87f2181a515c5e70a1a151a514c9870cdd262632183870aa524061c389888d871b0c04b46c9800a24043644a278832185a4e9c58b13a5289630d853c8d5b1ab40024a2380ca0902510c5af1179287e2f38686943b0d1c30b4a1b8c0218242f182a51141286612c8270917b194c180866c8d4f13cc35340bf817e22f20e0c51d0381285e18089aa942b046c17048d391a60b9a509c25903811abe0aa80050d5e1b3a508c4cd089d283e1758336941b191c08e82e09417189434b49b7936e1a5c1018a098c4a0b7a503c11708a12816039814a940719343354a018eca074c3bd49ff81da0b0a4fec0ed1309136e26d84d9114127ee4eb842e93f3133427a49f78a3a14f2369c6d3012d0e4627a8391088d27d623a8471103d065604b81950da71af438e86d293e717bc34a445787ea0fc4284445188a2187422b49f1861626aa4f7c643070e115a4f6c0ed08611c5e2c485368d871c5c36149eb8c621fb24f4c47108f21de24f3c1d30f9d2796238845f10a1278e1fc837d0761278631a87e286f70d241bd49df8616250a4eec2ef0679276e20a845f085d2766076843493af1854216852e93ab079c4e9c5190a75237e17082df0226237a4e8c10f0281273e10182de939b043c07a8140939715a42c0882293930c3c4e3c5df0d0d27160c080a49387128424f844e92a318c44a849c1862e0c5405249bf83b207343da49bd8c461a4a4ddc2c9137307343d148b5856a22d24dbc6410d321a5c1fb86250b560b7c10385f486430c7c19080a4936b045c0a449b386fe26c234dc06d01851a6634d86190d3126c620a844a935b0c244d649af8612224248dc06b123526b62e286729357193433749a9820e133422949a786ae160423a895c934b01c412346a98e3a1aa400246ed8e361bb24d1c207134301cc123499f8ce619ac15f893091870ba4461499d88aa115c21384ee93370abc19a499987ca02224cbc0e702611c0638083be91770b8c17082931175265618088d49327189c2ae49918c56110a4c7c0ed02612636083812a9317186416f498980e60eca4bfc05112fd261e3098430930b0c04161496386ae258a4c1c40107392606266845892ff07d4112497d85660aac052487d854e21f404b497b88fa259a4abc47d12ad25e6352886092ef1e7c4bac2ff05851afe35f80969103197c4218661102a21e4440884e92e714342a248d183b223424b8c351073125be06d82c292db074c07382c492d7081c16f495f8ac6257a4b4c415086103a6074895692cf100427e496582360b8a37ec6fd077d258e286852a8aef045c22a417d86ae15dc29840cf819e05f24b0c0f112b5257e28685c10a59257629786150865256e23783570869256608b82e092af063c4a3495586a210d24a9c477128f017409848798cbe2054421866110f2251a4a8c63310d5253e06d894d83860b124a5c58b0a7125260768432928f197c3cf894585fe250e07882c2928303b4162493f85360cca49ec13b048124ee17e82c2927307fc16f493786e614f249ac291037e096a0bec17d02ad24ce02e8481025924c6308852c925f181c1cb85df06fa1572496c2fd112124ae48a81e9048a14e429d83df005e0dda494c58508020e6a493c11705c5249628c8643070e16242ac49238b16090a0f9c0ed059107be0f7800b03e5248618482c0923f06a415a82ef067524762de866c923707a4122491982f602fc05249178a320db42c4853a922b07a41ba853a9227109c227491182260292487c1c30581036630f80d8921b146c29b490b81fe110a484c06906de0eca37cc0bf051e0292355c6ab0df20efa483c117070e1152482c5e709a61a2a481c50d0a59240638f86ac91ff101c30448fd871a16341c448fb8c9a19b247cc301058d1a3620a84488d171a34305868a91ef196417a48cf835a233a47ac2ad06660a4c12348f386da14da478c5e70c01227e350889e91df0e1c22c46fb8df60efa476c64105c123ae17e87bc91d3138431f869691cf0bfc16348e589a61a22471c31b063a0292470c2470372092246fc2030149237628c853691b7175c29c48d9840e091246bc3870c86115246ac6530cdd234e2a8869c91a3170429848cf8d4a0cf2466c36d0a75232e0ff82b905c5232618c86410d29231e18b8332918b00641a4834b0765230e10188b991720c54460c61f05c922fe0ff82b905b922f614688bb82f2029245cc31505b922de1568203048d22d615680a4916714342b1852e828706b40a148a78c4e14744538442916318fc22948af870e1562456c5c10aea14c2455c5d70cf922a624980f7028d1ff63fe8018914f03dc00c48a5882a117c21946c78dd21c7436348a38bd21784450c097077e1afc38f86fa913f197c33e489d8842115244dc5190b16155244cc5af0cf9225e236881c912b10842274893810609da362c6f70d6f025c35b86c491230734160488f83b20b02446c1bf0429222e0d081af014922261a88432910f074c160488584ee09cc0dd825a80fb05840ae807d02a2053c441c005012e1ab438f86be8d630014357c6b10d5d220625684bf07a121fe00283bf0d5e1c6c37e487d8d7a1c74372487b834e0ce21e6c3cd003121e625884c507a121de1ff84fc90eb21d4232847b103921d64288469103d21ce232847f0eed21c64228465108d21be2ba856910c5) (q (ReplayFast.packedGroup 6 0xaec1a44ad586da14ec313844295a7134c27a4ad18c72134c3424a538c72111c5298684959f0a541084acd8a5618542174acb823610a446b446188c225a2451c6090c06101c1ff88a291270acc4494ac9883210ca0bac50f14a105ae0b5817509ed2b1e142827f04412b16287852a92a724cc0b58952958718542a44ac18dfa14443584abf8e4a1e244504aa195420cca55ec35f03aa257255dc6530b6619b21ccc05d07312ae6240881a956f178c3434ab5866628344be48ed863223b2559c05d07352ac62e1866a955f0fa4556c3ed09e92aae1a28341085d2aa61f483ef0c01071e28881c6954f14642c485389113036c4444aa5863223a2477c64311dd2a8e2f085449543224c4e04a9f844e06d41124a9d83fa089254dc3d70c11058652f81610b7e1baa06fc5bf0b6214a438086b50832037c2194a99907e005c00680150e852a5e07382c28db320ac36c488d8cc619843b9800d11192a560fa8546952718d43464a9185360ce2547c1d30589071e0e3852c951b05cc095488d8ee61984331888c9517064427e4a418c12290420386be951301741114a878086010409749798d4225e2542c3e907de181a541c34d069e18b2540c7010d561ad43748a7f8ea20d8a53ec3ff09e9137652e86c30e1225a426e4a7b94ba137253cc30f143d29de1a28341086529d632c8a6f14b204aa24ec41709a21272539c41508321b26364810c94b319640ba8a5894e31afc4b386ac94df05b40b786888da71b4c0cb4a6d87de0fb43424a1d868a2872535c65909ae2962534c1c70a22275c30b4a418c12180c1ff8a4094cf196418885eb0d0d058652f853106ba1baa03dc161086a01ec1a8803c94c71eb45314a658b7e1bf2531c00d002e00543854a618bce18dc3424a5f8b62143c2964a5d882e10c252dc2e3064e0b9a52cc3130d111c5e1b487168db3003436c4a57867a0cdc18b897c902b003440a49e7839a279a52ac043008204b2529c37d0bbe154a2b3c50d0ace14b2528c1cf0a59293e3ef8017001a005439b4a4d8cb228f2525c659143d29262a98559052a17da523c3510a5d0a3e14785f4948b0d5c2974a438bbe180a1fdc40307f628e2520c5e30dd528fe1be8396947b18e44724a1f8c6e287a51dc6b30dea0e0a51cc4d109ae228251bc057032604c251ac05d0b0a089a4c9c99308b1014e029822291fb003447e4a33854a089a518c2a1044d259e20c8430925317040be46e387fe2282129c45108a6013c2138429002e0d32002c0050dc6094a47ec015002e1c1a44bc5af0c11223600b80150e79220e02e8928902b005c00a871c9023017423e89288db3005c36c46af89361aba126c24d110520361f586c507090f7e29d853907be0dda15bc099056d202631e85ef0aa520162f7851f0b59200615782ef06651ff6419847f0ee51fde3fb88328ff31e0423f88608fef119441747f18fb612043b447d98fb2225c3b747d988d212043bb47c18f4e1de4240881e8f4f11fc23d876e8f171144229864307151db628d862c818718c44a8820d0e1d019603280c28ea3144430b47498f06074c3cc45578aae186c2ad46d9802a1cd22e4c0350111077635486b10db21bf42e481dc8e8b11ec4b340198ea200623a1c75d0f4d1cf6391876c8e6f1ccc3c547358e921ff2393c74d0e691c7e3ac871e8e3b1c9c38e471b8eaa1c6a387c7610e1d1c2e395870a8e0f1cbc38347058e7a1c1237dc3f311f90f463a283d08dcf1d0c37d403f807e1b9a1a5c04f06950cfe39b833e8e730134446438d87e60e321c4c3f307110e2e1f9838a8dff1d1437f438587d60e121c1c3eb07050e061f58380870b0d0c1c2438386860e0a1c0c34307010f4639c83d0802f005c1e8400d801a0f4200ac01507a1006640280188f4f204400c476d8eda00623c5c7d900311cd640080188e3f203400c471d8f16006238dc80900311c3e40a80188e171e9c00c47078f820062382c7f100311bfe3fc80188df71fdc00c46e78e6a00621e5c3cb00310d2e1a58018867f0cfc00c434d869a00621e1c3c300310d261a48018869f0d3c00c46b58dce1ad2370c6e70dc11b5e37386d68d731b9c35c43bf8e160efa002c70b00091bbe38586ee883f1c6c20f46dd8e361b72365c71b0d951bd638d86f48dd71c7c37d46ad8e3e1ab2360c71f0dd5025e38e80968a2f1c3c28b441f8e0a107a35ec707083d0efe37f83be812f1af404b46b38d82025a002c6b300091ad635a800480fb0c0c03e439188c60e4246fc2ed11bd24ae006892a934f03b44d340e988de03a2517c45f12d1229e1a788a6931f11e44c74909892624224f2c563120523f61a588fc916f0ba445b41fd808a07f20fdc04503f5042e021810a883f0d1420f4517868e145a1b1c34106c517b61f785ec89bb0fb426e436586820d921b0c34106c10186020806080bf010402f4385808e0e121c1c04707050e06023838088130fa4204410d8086043237cc3f70df124661fa891886ef0d241bb4079809201e203ac04900e901de0248076881f0fc4207441187e21042206c3f1081904860258120823f012c08f488d85222232109c04d042517d61fb85f4842301341084215809a0852438c9e510e113be1fa84ee86f30d241bc45f387ee17ca2fbc3f70bed17e61fb85f889e30fd427844ed87ea13b21c6c34b07190e261a583888717) (ReplayFast.packedGroup 6 0x29ce1a28a72920f191c4834a8187e60fdc2ab4a7786822a02538ca7714e1286e5548a1a89bb0fb426e48a3950a228a573c61515cd0fee1f683fa965b0fbc59646e387d21b8a267c3ed099d136e1f684da94730fb451c428986520a22225c63b089522be17488ae95bb0fb456e4119801e046257bc2e915ed240e2b68902957f0d045b144d98cae1362539c04314e524ae3c78abe91772f0445d491b923624aa483c48d120d2c8e2c58b8a860b0c1446a4a23853e2c8a0b1c5d102c50ac61588a2292c7187c5e845658aca258a5ddc58f17752ece2c78bb2977f19045df45778c8e15da24ec65709391c5e28c87169527117c549480d808e2032061c0c313d5259632389649433191c5e648058cca2012404c51f101123f63e388fc8b930f842e446fb809e1bea1c6c04f07190e2e027838a82c7078c50c414d829a058c17d824b04e52f76421800d17b92a8e20b84190d6a2a8a144c32d05120b740df821295471bdc3808381154513c624f84f097d714342b28a4497d3186c1ef4be7817201e25f2c0bd00e92f8e1b6844297c3174c33e4bdf880215ac1cb435b86b6076c2974bdd9086005c00a870e961b15ac1bf844b961a112a5d4c2070c8a05725cdc2b517352e3e2eb82769447079451148af8b1a19141038387115e156415a82ad171d0e8622c83a108a522be103858d175222ba56ec4d309a22b7248dc58f12352ea6314861b040e16345d44bdb84520cca5ecc58f0a6d2f3e1b6890d8b1e243257bcbcf15ee27025ebc3750a7a146c25684bf001905762c5815c97ab173c33e4bd3861e29325bac1cb16e92f4631582d508b12e3e3148a0c8713013c1c44a0d938228340524245971e01dc1224a95952a0b7a5e7c335066e0ab45a54b898ad6179c5c44bcd8852046c22c440388060e725e5c03906ed2f2632686848b47041c4d842518bc209442d14bad878a2eb25e3c02f04812f162e081d913c92f0e15d812086f3110c1ee83789783012c02682e2977f080c18f82de977b090c016824692730ae449c4ac39586112a5ddc06b06e20ec25dcc30105fa1f4a5dbc1c90d612ed62e288fa97532ea416f824700e22702363c5e715a1042e218842f02d603cc07283630d8e042a5d9c06b176307a41244baf8c9a287a5d6c3cf09912eae1c383b2975301240268246974f16f44f24ba58b7a280a5d1c6371455046615d8118974316f43354119938204640524b9f87ee0fd43494b9d8a1a15842a3411982320b825cdc07104912e6626f86670d2d2e5e15c820d05c52e5603c814897270514015814897230ae41a54b8f848602ec1224b8d81e2039c3ba4965857625925c5c51903d207841a585589183219c4138961109d20563c8881485bb230416e4b8986fe18e426985450c221a122adc6430b1a0e1c2ad413180ba11f40984b878bae227a4dec3f307ea0fdc31f89bd08b12e1618182f6857b005c15e4b83802a003408149b993721ef215ec015001a0f4415e8a82970303c45174b7f930e19aa5becb7b058a009c5b14b7b83a603741624b798612223a5bbc4330c2a14aa5bac52901be105c2194b73880213d2560c50f15812dc62f3854685cb0bbc15a82ad1382029408982e496df043c4544b6d822e191c243889c96d70ad41994b6986162a5a5aec63d16b9233e17782af119d2d9e26884f48b7319142dc4b6581b60b125b1c6a90dd20d825b0c30b11f52d7e18582c096bb17c418d869491b30bb446c4b5b85da044c0a44b59829605dc0a34b578dba1aca5aac0e105852d4e0e586b096a303c4452c35711492d3e0e98530969706945a54b4d81b610d25a5c19b014902b605580ad0c112d260d189dc82f70c643208337066a05ec37c4b47831204aa5a2c02106c92b661c38ad8968702b405484fa968306d41604b3f8c9e16ec3364b3d83120cea59dc193025d2ce630e8442966f19443374b35861e2cce0c48332899f135426788a096631afc3568a0b81ba0b0a481c5bd03a6240a0bdc17702f6282a56fc1a50336270456f4b2f8af2074c11044d989b218e42f38684964715b45914b2d8bd6178c4504b2b805600dc1224b29880215ac4784b2783ea152a592c05b080a2c82591c5e90c0d2c862b5837f07351b2e20e86cb02152c7e2b086370bce25ca515c5611455282e50582e0963b0ae4322820d05cd2b7e4be8334934f12042c08357134e072c4a48615082e2b7a58dc40109f52c6622a844f0306032c08f4b17943e18442a2499d88a211544ce862b030a283257fcaff0a6d2c4632a8b10962b10542234a658b622992589c5e7143e1a2c32a8a389623195c4504b0f86aa0e5a586c6150a892c2e28f862c961303fc2218b07805e051a582c6570d092c0e1b7890a8dc7101c3714b0181ce255a2b3c1d30acd2bfe01d837695fb0dfc2a24afb8d6a1bc22c2c4010b0a181a57cc5c10c052bde0d28af5856a0cf2579c6610cf92bc61508a3495df03b45474aed87ba14fa0afc1e303d60f320aec5190ab1020624984428047126c0af815d00460202575c6530fd52ba614982950d292b9e3078415083215243568ae58de60e02571c1db05892b862fd839695bf037c2954add87021bd437e4adb83a614ba362c5470a8a07e436249a9825626a427b46c58d8a0e02488c0e712e916e617589c105be0b84107891082eb16e40ba4ad98c8e045c44e4ad78572))) (q (ReplayFast.packedGroup 6 0x18446f446d80c222ea230c0611115029603080a486d722ac443886680d701ac1b58baa82af05a4252815688af074c1fbc5bd0a590fd63f38aef0fc10cbe5918922848b162c122432b80c222d4194811d05b9091628c8b2312360912170c32f06560b821f9c1cd14610e4e306839287cf0d444a443c986e223721c9c5c10af229421adc3cf095a08ba191c7eb04b71f842618786847f214c2eb87ca845f21343ce84c1095e2a62085c4c3095a12fc40a40a386ae2522030c061132a20fc4de86310d42210a050c37f17bd0186117806110860c643ef409d880e2a2a030c22f061e265441f80610fea1d041f983e7014602841fb867f047e20bc1918a4b0c8e20ec4c985c3040e042c41b855f0b1a157408b88190a161dcc1ad8911134e02743c8423f845e0c3c030823f0fbe292c41d86450b86264c2c688371032265441f84bd0f221a944888b510ee62a04415423f845e0c3c5268832845f265441f825b079208bc352823f105e1f7c1c9884300c20ba432283f5107508fe11f825a845f1dcc117823f8c8e1f7a117c82f08da115c4198393108620bc269806107e60fdc27b8189066e0ce4174823f045e155c3244457932a20fc25e879108da0e4c42180e708c10f261c9884304b6265441f806105de1f7c3238645105e20ec1fa86a507910fd62f3856910661fdc2698ad10c22184c2a3844903ea0fc608382dc8793018417780788727265441f83f507ee301a12dc25b0fbd09ce0d1880084b7265441f806107e60fc41fa8c1105d2210c49c8c0d107615a42f3825b0c4a188c32582df14c207d45ce854b106e09cc3b983c91432113c48886ff0f222eec25e84c30931096e4ca883f1822210c03082e9181a20ec2f3856912720fcc1f883f504b607d45ce85470a9620dc28586110c2a29841398773173e0f2450c89630dfe0b843168bbb020e108440c882b01da25241c9812c87931dcc4ca883f105e134c41984bd12221e42139c06105d2303441d8995107e30444218273105e134c1bf883310321a9424a845684e70fcc1fa811712c62f3212dc995107e3044421806105d2303441d85e70ad224e41f980a307920fc416f825b05761bfc1398837177607a440c8995107e1f0414d86030c0e16bc200867d0d4a20ca3e0c06105d20b740838995107e090419a833300a2019c35281890ee61f04097427380c214345e287c7055e079413980290481303603083f307ee081c16f86290ab93016180866e9807037407586b49503124422b499380c20fcc1fb85190b16154a3d6c30b1239018603087ac8b8701843d6820715010f1e1bf844680c3265403043c18b8619ca1c8c6531741018603087de82170fcc1fa83f71325018641f87f50e82018431286230c32192c32f88430c62042c17583c1105e0e4441987f709a62934187831106260b84083844915a2106c2f186e309e90e460858391107d0f061f983f51819042e41f80610c420f1c1e483c10ee62e7c488892d102a1f1c08582c50386074c41b85d70a7a0d4426184351055042e076809c80c301843208843021630143b9410b8c82210c322883b0c8e20bc41f82eb02150e461e383c9078212f460d88148217179c32c8a4b15a20c3c41986a500f306b419b4061907e085c1e383c90782300c421865918321dcc1758c1f102a12f40d188330fee308406d8079105e018404ec4c3105501862c1863115a2179c26980f3082a29f430b863109a62a4c20a89db166a0e4414d80610216149c113407987e60f1c050809d07ea286408b8c1302ae05042468169005201e2610c3f307ea130c4158a2f086220bc2098c0c983f30643b9883f1806210c60d88330fee25d431887f50e820fcc1f382ff01e2038407782c1105607145b686ad105e299c53586bf09a63076203819109f5306e41f86a508ae116c248848b105620bc20a80f10861306641f8c03108630163188b9f14ce20fc3fa874107ce0f1c1e483c11222205425e883314d6130c602882b083225040768bd1146e1aca60bc2eb03460cca230c461105612d441984d3182b063c27b4b5796ae07f2609c3f307ea281a608c3f507ee197c320869c8423184c53041bf837e08424cbc18f132d303e083844c92b3073416447fd8c8e25623fbc7f70ff9303608b845897db07945f64c0b83ca00c413b4b9f87e60fd422d846d08f2302a59ac4d3147a2cd427b47f787e60fd422d87f6937b0fcc1fa83f70c5e18c43198635108620ec3ef882f0d322e7c4de862105ae15723fbca070fed115e0d68456981720bc415864711292e7e3208b9e9327190c4c94c09898a12c400b4c078d421a62602c4c313da20aa601c6a1173d0a5e14b85f898032124076877a963b074c43141378c8a083458e813705bd2ffe1ab87da94232c7c530837d142109ce139826f0b5e070c2964bfd83c62fe413a493783c6176449b4bf98ba22fe25fdc5db0ba6005a5fcc5d9002d0dbe1b7810108852fde1f1867c97eb12b425f8a4e96eb03b45718b7505892fce152829f14712fc632b84d10d0a17ec27a4bef8af60d5c23a8b7697db021c13b49c58d120a1c34246cd80ba1f6a146c049067a0cdc14680bb1389043636186cd02192f460e881c50d610186269844716860e0c03086b98d721bda5e6c2eb05c12e2e313853696c70bbc036814095cf015c59d4add868a2b9a542c34315b9) (q (ReplayFast.packedGroup 6 0xb7402584570d422d7434b8183107e029419d80b9121e090222bc06b0c5e04c43fc863508fe2d1c22b87e0968f081c18c82e905ba0b7c083804b0c4a05ec3508bab01da2eec1958b4706652eee180885697570c044264b9f924a24744244b9989621314527406b80d618cc3fc87e917320dbc4344b9982620ba418c86a10986266c3cd87d11723039c5c1c30705852b2e2e7853c8d2318cc31a885480d71fe409881230c5e1a4456587e5040e01ac1748965048a2d441b7885e95970dbc3fc8acb0fd61a8432f84c30f0e039c1618b7d860e19f43de85d317e92b2e31781310ff21a44103831900d60ba416e804b023a20fc5654b5185d2081c18c82dd0096047441f82df0c4a24e435084c313360fd434b833b0362139c05c8241097e00340f84b4b8c52081c2ac8bbd12d92b2e19a83330d4206244e0c74510491a463fc81310246182c317863513c2081c18c82e905be0b74312862b05762bdc090885303061a5c3508ba110ad01ae1038421090a2b2c1c3858d0ab6270422785591012139c34886290a422a0c035800c95ef162c28c8915154a18b256fc4bf132d2ad62c0857510412a96103896d02b9295e215810b045d292610180a48ff318c452b884f02461fe422b49e7923a219a4dec4bf095a2f724d4c4290c5925b615d8b9091d30b0c07687ae826326540984819870a0e5a098c1310c621eec3d186330f6e1ee435083f50c6a1ec431783190cbe1a5c2738bf714c504c64ca813087eb19944f3436b896612dc24183931032110a08fc48309c222c435188e906320c7408f80d1094e1db425982bc826304c4317836b12da1a8c31a83f50fd6215c18c88e91732199454c84b313790fd6351865f135212d4474831907e926a631a885303a612d44a0884492db04c41b5863110da219c0e984b51282213a1b5c36b135203b4524865f0cca199c54c84bb12d92a8617f879c94931a8c31a8a490d4618cc31784b915421384474869306321fa42f784a9149d2a8635186350c6618bc4f08855063223245cc85ef079126a64d4865f0cca199c42684b3153126a63518635135229263f58aa510ad26a635189a9096a23a418c87e0935318d425a88448793003400a80170e4d0dae318886d0d4a220425e879f0792209c2c3805d13520dac1f987d49353220418388ab0fa90f264a885190c6a21644f5862f0912162449283871596292406185cf0791265e00a800d002e00624b6c9750f3903a60748824916b07345784883839a2502098c13108f2115e30789ec82632a84098865f11762a84098865f0c6622d4441896d08ae2a84098865f116a26a2441c88310d125b655081310cca199c1c988b50cbe0dbc31a885f10ae1e7423f899700a201744128589090a2eaa45acaa10262199432f89951169255e00681ec916b05641174131954204c4319884b0fc218d4422862f116a22ee4ca884c916b0c6435088c90d2e2fdc2f784e70db1220e5b4879a88af160c5b484570f310e4e1ba837307a2005400b834886df0c0445a4131932a2a84098836f10be21941c98a8f01ce1e721c9c15910ca15f40e9863510ae1fac23f863310d2183454780db072614bc29687d307ae22ec412859711060df4404822e9177074c0ac84210eba1d6c407862f071e12141c38b7d11ae225456581b3099a139c11783cd09ee021c0c480cf02d10dbe261836f0f2e25b442d436f89860dbc2c188bb01ce2a3c4ab88209177183445d87990a5a16bc44f436f898618cc1b7886312da1e6a506c015002e003438f436f898618bc1b78421090a0e1c46b88950b06041c27384c306de11fc3508a0d031e12fc55a436f8c6a1e544b6885282632a841b78131135324443ce41318c6a18cc3178adf08fe26a40984adf8d4212fc42e88510fca14642108319119218b434b85ef05760ae4273800d003104c63508633097e12b456f879b031e04c256fc911156b20543c389e78bde23224d4c6350c66048c4d4885d10a212b44f349a98c6a18cc3178ab510aa1e6c210848501ce063c4d44ab58a32245c2c481c311e60b142e785d501ce12b440a436f8c6a18cc091862f02b2130c42f87eb10d2215c18c836f104a100411785ef0d3a11fc4fc4aa18c62295c4274a8b86020b0252bc63114ae2a064ca886c88af183422b4a578c622444261879e94a314743164a4786e6176429f436f88420db42c48485070e0ecc1d6836f17c928c600b8704941b1084306812b01b6039c26184430f321d2452349e7870e1214210836d0b12110c25f84c3101220624e0c04b009e11524dec9bd0f7105ee0bd88c8937b2194577884c934f012c02682dc8147183c42380a310b5267625886d8932712c42e98a6292fb05cc09748e3820e237e0fa8477861e0b72051c477014522ee0e987490986219245ac60b0cdd04c6411879b01ce04c2457c9bf13ce1e82445c627087214f2030c06118110a36030828c90870184457483f80c222d241dc06117f520de0308bf8906701845fe482f80c22a82415c06117ad0b9603082e4903301845c142bd80c20af208cc06102311fde0308a0c8feb018457b47df80c22b7a3e3c06113391f060308b4a8b7301842dc479180c22ad23b9c06114ad0036030800c802b018400a474180c225f2129c06104a5005e03080168dff01844e040bf80c202fa190c0610641170e03088e2894b) (ReplayFast.packedGroup 6 0x74c061417b8c8a2e5a061c35713f6256a03cc661161501ae03c86910c661fa4035877d022e2544305862f06320bac5e689a70c4a05ec46180c304d105ee31980790fd201ac3be8691022e18bc4a88319179a0bac15c862505ba182c1098ae901871a84602886880f301ac31780c300f205ec1b589e10ed21e8c270848b07b20bbc35181ad0a120f6c57a840e86d718bc061817b0c1a22c427086a306d522c6306817b018618d4035862f0eee0bb418c86a31836247c4d38113168d18360bd8079018618d4035862f0eca1ec408b84e109161144458862b0c460c64469417b920e18340bd4907920e1834061806b0c1618bc489820706320ba416e89a7022e279c3bf8ba10ef5244e30680790c1630143dc49078c1a01e4061863500d6182c317877710ae1ec4176820706320b7c5dd86b9123a214a306c60d0c5e030c4f0806b0ed201e43d187330cbe1a845ae82ef17fa09a418e883f067909a648f82690d2d0f66246838700e616344808809076a0f6452784e71225183606188790c19201608b848716da2c241a546b98c52081c1958aa48c1b030c03c863500d618bc3bb87650d420c6417489a71336279c42187670ef62d443b785c103b205f43ba40a3897e1a7a02fc397073a0e1435c805e80f301e405180bb932a1faa03cc0c3063201ac05d80a30d460dbc175807886df26543bf40bb814602ec0bdc36f0fd502ee05d80c306320bac4d3817b0c1a045c16e813103ea160c16180db0282014449f82248c1b18d405188570c1619bc0bdc0bb0c6a028c061831905d6269c5dd862f022e2f3431589070262047c5d589f506660a6c16e81f50c1e160c11082bf0861047e08b848716da2e4c4b640bb80d6028c1b7877e817300e429d40a382f602e405180bb023e221c3f3411f8186197c3508217058222ac4dc40bb81861a8432f8b5d0c5e0c6408b82eb134e2ff405d896f028102e60bd80c30d42197c5ae82170c1a18bc051887911721f9c2be81d312ee1f8454780f10f0e047c29687db0b5e0e1c5cc8805037e02e24bbc4c316fa1e1a45cc8ab0cfa173c3de8b99060e1e1a43cc31905d6269c22b40a382f6030c350865f00d618bc3b4831907ea028c5fb869f801a005c5fc417b81861a8432f863500d627843bb831905d6269c0bd425389c21a7c2f782528f8f1994333801684a713844588427097200341294433808a2d5a1f9c1890e89030e31a863100d627ac3c0876110b2045c061813185d62ff410788b8818718c403587810c6a21644f581170ec218bc17580c30f76081c60c8c1b12ca0b8c37f82b900da2d8c098870e818718c403587810c6a2164061848d104e121c42783f317f6219a1f9c63100d61e0431a885913d60bac0618487109e1234413848b08b614642c3863110c201ac3c0863510b227ac08b862f080210cc49683510faa2a0443c85d70a7a078c0f5870f02bb0aec4d440c393d618c4035878105d618d442c81170ec2052406187bb183601b437f40c393d618c403587810c6a216408b82eb17260514061863100d61e044f582eb0c6a216408b814900a21d840ae87d515021a943b9415d8b060fca061c0db0c6201ac3c0863510b227ac08b862f05d61f1c4b682e3018603d44bb40bf85da081c05f815d12da0b8a60dc2ed040e0b72485c3751215306610382e49827020c0ab40a38cce028a4f9c66513e502ee19d8697017609a627580a480ff171c03f82689823081c1728246981b06a40ce813d014a083c16e4c0986ea301e0f5853c8867183c1ce843300a2036c0a04bfd835206740524bfb83a6047a46dc1e711b52fe600a873c97cb05140a5811500da02925e0c00d002a005c38d49938f06264c3d04b47840e0bb419080a50c522ae62f886fa948b175c29e432197820c842524a098eda0e4a031c0630295246e03780a4817f019c176820705ba0b8c5a58b2b017e0502195c58b123504c601b8240823f18342bf8a448147139c34b406b8c5e04c4035863301461a8c08f86910fd2138418c82e90d2e1a6431286651571047e03580a30d4604c4091862f065613841b58a09168e18bc09880a300d61a8c091832b09c20dac5f287eb1412182c210811f123a1f9a5f2c62f024604c403580a30656282435184e106d612d45a34a098d4613841b58a0917af0c043f54a098d4613841b584bd05fe1e1a195c6a30c5e28244f040a38c6a01ac09886310246182c317876113d6254442c832b13ce219c5eb80a3123a21b2051c63117ca028c4274be58c6204c44f5806b065627fc5ebc76105fe1fd43cf49e785d2081c4b2884304890cae4f582e90c5e2544103863510b225943b084f30c1625e4195886d065e0c044f34ab9977e17d2504c20706320ba41b582dd05be13945e1436b840e0c641748a090d2d047e08f86650cce0daa34fc65f0d3e1a4a3fcc47915711bee2ae86fb0aa902e62f7851f0ab9028e25a806b826218bc3fc806b0c66028c42587e901da0b0c18c82e9127202e422b8b9f860221a222bc6a10cbe05ea05cc00f000e1c7a051c63500d61fe409881230c5e02e442887e5040e0c6417482dd12ca012c421881f048a028a05cc06b08ae02e45a3c9ff0fc102e622b806b0ff204c4091862f040e0c6417482df057602e44ff86350c1618bc4268845173e24741228848817318bc09882070ff20c6417482df0c4a)))) (q (q (ReplayFast.packedGroup 6 0x52a4cfc5bd133e2dfa63ac6b318ea2282522c1e7148904f65fe813d11852a4e2498a9298f724b43e849cd939a1fa263cc23d0a6d2cfe05e8b3e939b31e40d187590282052c0898497107e163c4e64c798eb2191c08b8ab51196230c5fe81190282019c38f4c7780e60bbc1244c7596a6297a639c0db12e931c617487e8936b12344da4c4f853e16124acc30712b12736627824903d2273438f4bb180ce2ec2627c1ff189d2486075892097f30db42498bf898df0d445654b7f8b7a2dfa636c6510cd5316e25c84a918822f545064c4990ba1a9425c8c410cfa12a42e98a0c9883198c3308a0c861b0c3447d4c1f867a0cdc18b883e8f5b194c3d649f7897a24364ca88688c93192426284b1141919262c187b700e6157c3ac86610b9e146c486853903c2304407a82ef0346227c0a58141091a043c06880d30c9218b241bc83713ed2e560c9805709fa02cc113459d8b3a185a31ac45f0c6911ce2ba80ed08e625040ed81cb18920d742378c1e929714644a5444980e6121c1768647022e2db44658449028d2cfe59f8c41189923de03586590c2d0bde14f82a50d850936214811108a9053e32c82f711ee053c0a8824c8b432e4c5ca41b798b6009447b82f70d0e16840db80c7000931ae619858f152624540f0834a95430c0455041ef83de06e437d46ef86da30f429e46df83fa0d8437786de842318e41084c698bd207e42a54c67854a0892632c1cd04412cee02c8b3a98c716bc5f64c618b8a0c3433945b78c9e16dc33547038dda1c0a516c4d3089905c618982f702e21a221d8ca2d076130ee1318606814712b405145e18bc230ea62fc1d918bb0bf41604c5b86220bd4140868698b317642e88014988b0a846224c578d0a1a2c13e8b109573081455c4c5583a6089a4bec16d12f90326064861694e317445384c538c4a1a7250ac2bb14293146266844c9303260458d4c4f83c2090a5efc34306821fbc5ef880a989b2cdc37e4b5383b62d4a625c4590e9931260768b7516ed0e8622c83a1071505f63e6881f10b607640be4c478ad2151a5b1c3d1002a2d8a622c579039e088225dc79d0976217a58ac3ed16292a360b68a8c8fff20b43ff4b1587d62c5441646358c6a2c523ffc7ff0e962282621c641127131062e58672987f29b4326883c849f093c47b4c278c62261c26e868887c30f846134aff95fe14e256ac0f31243075c16440bd8d6207244904075801e001c39e402d805a07b2015c36d07660eb405e8075005a00ac56a4c3d83860b222ddc5cb0b761c0261dc5130a8930e62b5856d0f5130de0fa8ba2986b011c020839a98670db42c78bf9919a2fe456a4c198bce15ac2a24c1180760d22031c0ff00c50de6039806706f13036017814a97f7011c02285488e3302a411346e18dc21c625ddc857022e1dfa5cbc341068e2eec4034b63801a005c5414b518b1630ca307c4150c1d094e3218252954719145b140bf8c8a02fa128c5b504a10c8632083209203163448048d383c6234a307c60f1545259e5cb8966803f010400f457f95562d421b5c57f06d509a631f826884a7122c1294b6385d230423c8c9a70f2122a631b88a8962f18dc58b4ac1868e2b0257bc64515ed20162108804961b0bac60640bf8b1602fa32dc63b1619094632d825086430bb41904b4b8c8a30624c9c3e313252c0e30f8b4a92031234480432b8a320caa305c0470c152b7e2498b0295b3121456c46b98c3e1ae24eac58b13a904de15c8136956b06a45b149378a3a24da4f9c4f317f5268e25a8ade86b718f44f9429188560d6a0dfc291037d21be176855f10de268c55a4c338a32236a618c5830ec930be07282c2924f191c4934c2d8baa23f2518c015001a28c2615c6610cc6205254fc5db149d2a7654f8a9c98530ff426d496b80da052a4afc343068e151241dc8df0ade0dfc341854a84eb073c4af41678c8a25aa030c1670962018441d825904e9309e01a8376821b010c0864c2580ba207a611c2830a8d30861ae8434983f297443f4c0f898a12c434f4a718a3614e200fc01f01da015c0e28a70980b195c268868892930d141a087fb12921daa5fdc47f13d21dd25fcc0ff114d2c5e2f38b169597146c5654bdd8fc62e243ed4bbb8aea14ba4b9c56312e5030e238857b01852e660798ae2959303945644b9787de0fb43454b5d83d22d725bec1e503be1cda5aec1e10e6d2d5e269846316e522a62f388a892cf2cb4588868688df03944b3436b88de0daa574c1d515d12b7e2568ade96a303c4162843108322f425a3c2c3004e0d925a1c18916352c2e1ae89da959f15642a981b9159d27ae05789ea95d30d7c2974aa586f200ec22143a387460e2a454c5470c222982224c8a901fe0d2a108c2110891237e2b7837f11bd236610386450b162c8c46c4a9380e60db42c783b2951f2e243824a498a3616b246fcc0f11bd28ee0b984488c1b2d5430649fb89a611224f5c0b309f51bde37b838093cf134427b49e18c5625b42bb49b9978a1f524d4c203048125de32c868692a303ec4a8496f8d5a1b6c0fd495181ea006246fc4470c26185434488df0a9124fe4d38a4905b924765a1822692370d0c1a287ff09a6111a489c4c517b9241e024891a91a7175c4fb48b182ae05fc0b4469189a62a4a306cbd10581182e1f58a3a881f010c02389b10e950f66277845886d7) (q (ReplayFast.packedGroup 6 0x4a38ccb2300251c5e4c480128da32374009464994a6004a2dcc5b90025191638b80128c872a9c009463d9012004a317c917002517e649180128beb24bc00945f3924a004a2f8c8d70025082e1058012841f083c0094205840a004a2a8c551002508061008012841b08340094387870e004a2a7c54f002517be2f880128b2b17bc00945218a42004a103c207002515362a680128b2718f400945918c86004a2c5c58b002516362c680128b131914009455d8b12004a2acc5410e71084e2a082128aaf15042fa42158a8208522aac55d0025154e2ab80128a3f155400945198ab2004a1e8c55300250e362a085f2871715042fc43278a3e004a146c519002509ce2a0838c815715042c940758a821642027c541071501362a0859480970ce419b82af05e1012611080ab044500462ba8606801f03ac57140078e6601243208761000e285c3ae400780961ccc02486410ec21964323874d0c5e0044003800f097a006426982728097001c00780110e3a1ccc024804b009a013c16e830f0c821d8432c8645143e004a027c73300220bac488807480931ccc0088007001e01243878319134e0bac03a804f12221c72027c73300920044003800f0e1e0c644d3828d0d42197c26183d10e6a1cbc17e8648809301ac1468733009e013400880070096003c32c804905fa0bfc383871d064e0b8c16e8629061e287c3ac89c70ab90f462628be109620f42193c011001e001c261873500d60ba4175872b00ea03b416281d30eaa175c2588273064e19f4262866107a10c9e266804f009a0044003804b001e1a94193801905ce134c3158c4a8093196414687330022001c00786d100920bac03a8a9709861c72024c04b009a0b74035804f00920044003800f09861c7454b872316da1d3438c8141087e052238cc30f0022001c00781ad11ca0062368c7330096004400780070e6a192402486d10e460b0c06d80f10282068c38e46d18022003c00389ff0e69192600882eb13fe01d2146c9950eb909ce027804d0096298434486850eb20c3c2ef86450aba18a417340138026036c36882c2802709cc00982eb0fd1004e486801310ba1a9413981ad0c92052c14681448dc308c416e46d1973e004c42e84bd18fd1926139801310ba122c2488855109619241808869097a2e043cd464984e6004c42e84911096235443482c301e212f43cd45ed8dc217b2239c2c301e6039459f427384e611cc63887b684e709cc3db847388e621a463d8013189111ce3348b9f11a909ce139801310ba11cc25a8b9e88e711cc3be87590586039c3cd87f50fd111ce3be801310ba1a945cf8473152e1e6a239c01313ee2172139c01310ba09cc352890c88c30c245da427390961184239827310d111ce4fe877c88c31184431801310ba1a943518869174a21aa230c8630efa03b423082af18f911863be80ed002621743ac833d066a0b140c484610386263c1498051048109ce0098c5b10b903660398117136a230c5fe405f8c82197c18c86a10d2d004e48687e901b2218c02f87b70b06004c239877d04e631ea2e1c46513f509ce175806b10161d643ab825d170e21ac32c82c10586070c0db80db061e0a5c0ce82730e820cd214bc2eb06660a6c3a08113028225fc16e42738bae0cc40d181a904ee1e6c4cc80f11056212a06cc05f0f6e004c443405f802611cc3be899510d2017c43180d910960b0c4a1879b111e1f44035880b0eae0abc1398b49061e1a8443582c1051319640db40d9932a21a425684bf141a017c431801308e61df4035880b0eb21d5c177888f0fa20abc2e9889f10d6196416082c3038606dc138830f04ae2ff4199405f932a21a402f84ad097e28342e78bcf1046100428d801308e61df44e5874508f6062417780d900a20e741a88c791595036625684bf141a018456581c303c207a4164871f01b627443f44061887a11040a5405f932a21a4009884b12861e6c25884c5141a173c28d805f1046163c487853880bf26544348013109611c44a1879b09621314506851b0b9e11cc3be8649058603cc10b838f08021d1457f805f06a22b2c11d806080bf0e744ed80a900bd01864ca88690026212c4a1879b0962131450685cf0a362bfc239877d0586036c279823d1399004e5cf8c8505fe11cc3be8c4100d61e6c0d184b1141a0bf43e885d305120c3c009806105de0abc5f6833d0e3e1a8407a886b0cb22934344814d10aa13345bf842902220e2c06c845880c31e6c261884b08e20c3c2e9846f0b3211cc3be883910161d5c3db8583052e170c2d6824b0da2018443546d180d619645358a670d120bec26881550dc61b3c36884fd17a21b0c17b87188b87142c28d889f10c62c74435852f058a10b447b429788e61df414b806190f21fa2009c5d308e61df40d187590026148c12c80610b5a22c414b80830b850a263cd84b1141a0bf43e885d308e61df40d18c410eb209cc3f482eb10f21dcc60b87410556044c2fc82dd051216b4291821280c3036c07d82c50e3e070c03046498c92272a620cc85188111ce2398c81121911ce161883910161d5c5cf8c8108fe321c4258941086a070c1a882ff0f3612c42628a0d0b322b2c2398862990f2e7c2618c7e990b131463f4c83880e0a943044c8181ce03b442584c30f3531fe17f879a98fb1f440ec82c496ff068c1778073091a) (ReplayFast.packedGroup 6 0xe9c2618797060e268c3a7880310620c3c18c86ff10c2029c55a82db021e0b4c31685230032006c127814e88770e9c4d182ef088603dc07f80190a460ae4316843b062a1bfc16d886b09bb01b40a4443b85de22fc0898133086f20fc19943a785de18ac30e843708760e9c0a5806d07cf1bfc25243a78c3a18ac43581a9062a1292195c493114d0bee435814885eb19844d1414d90be007c0a689a284cf1e5c4888778849714842c482b90c5905363308be112f2130c3cb814d0f66196412542578892013c5b6424b8ba60bfc157891102fa1de40e182710496095c4358801061e0bd20a6c21700d61d3c4018831029a227c43089a309861e5c133865914ce0bfc488817d02e218343bc81c30d6620ac5658a710fca029c1b68863009a16e2133c4c30f2e216c112c1d302fb0bfc160414d8ba6176c2568996803f05f442380ed058a05343d9884702fa03b442f81d3039a216c3e68b87003e21820dbc92d0f9905363f2817d108e03b4091814d04ce0c640db822484cf218413382c2844b0ba419a41b78fea1e5c1578b830f9905f60a6884710be1de40db87b305de05f441f82ad0fca1fd41128761062e044c16e82fb11de218217dc65f11922eb42ab417d8fca0bbc5a4879705fe211c07882fb06760c3c18c8861149605f217dc2ef10d6230c101813b187a0902112c2ef10e203644fa41b7908e217c11281d3039a216c3e68b87036e2182112c779029a211c49682c50f9a1f9407882eb0f2e1f7c3b9414d908e217c4bc832b0b06196449687cd0fca06dc16280db01da03c43bc879703460a5c18783290dfe020c33d814d02d106de3f2892d0f9a19642c1806b0e9e200c11280db01da0afc0788779036e1e5c0d1830f052d089642f892d0f9a074c42d85d703861f942c1821705860bfc3cb88930dfe1abc17d801f0ef2068c1758c17052e0a6c3a08951044a044c28e88d3041a01440a48539074e013200fc6af10be24b43e681d310b6175c0e881c5038601ac0918479003e179c14689190a7a296453983e685f71abc3f2892d0f9a217c0e9885b0bae070c16182ff0f2e224c37f858312461de400f85e705f6190c612401f93d21de40358a670cb2160c3a788310d0a1a1c189801f18ce1372357c7e5125a1f3442f81d310b6175c0e182c305fe1e5c44986ff00d6299c32c85830e9e07d410c821b0d5e0c4c17d86850c0e248c3bc89e9131e02c426e492385d6305c16e81130e810bee2ef85e70b120a3432182fa8d5f287c3438589051a190c2ef82fb8aaa14f440f89f506fa25c2002c0f301e2039400286af05f524662c189170f9a03b4499881f1282070c0e9885b0bae190a48bc2a118c90cae42f8979108e1ecc19587790fca27fc133c77900d627a40768267025604b44c380a914de01ac3a788311222299c369426785d201ac076874f020e230c4888a6705fa29643cb87cd0f820abc199830f0dfe029c613426184ce0984301432b8fca217c4bc817d05de211c035832b10a221c420a84db103e01cc477890d048e163c42d850d11ed24361778329107e240608982dc91df01ac177832b10a2136c40f8073082a179c2b481f50406151c4358611143e0c3c21882ef01b603c40a08797022620fc60b44db8bce15a41bf8b2708ed0cae17780d9022e013c32c8a4b14c20c3c26687fd12c60b720bec84706561f9417786b905720aec103876100321d64033858d048207940be432b921a2404035832b10b6136c3f2417d90b61f342e0817c89b70bbc423874f100616e42c48761014e01b41718241020e045c0e1885110e2299c52f8b0b09b61a32195c2ef051a162c477890d06560f7c0f080190fca043c05f490d840e1f92477c58b11dd24062af8581103e23be039872f0fc92396176816691bb044c05248d98132304a46bc9c905bd1a6e15a869a800f001c60f40d9800e036214bc007052d04f6003813c918b001c5fc48b1800e3042453c00718d5226e0038c3288af001c22b4761800e1d82435c00717f921a60038be48263001c0984269800e09a23a6c0070e991cbe003872e817f001c05f4723800e1c8a41fc007107d20be003882e85cb001c17247f7800e1fda3fac0070fe91f7e00387de8f83001c3e04863800e2b5a0afc00702bd16e600385b890bb001c5414773800e1dca3a0c0070e810d260038348869f001c1a743cb800e0f2a42ac00711890f3600383cc869b001c1a643c3800e0f0a3c5c0070f151bfe00386fe894b001c25246f9800e1be2425c0071231210e00388a6814b001c052414f8606053a41cc9e1022e0bac5c946c980861b2232dc4d714de13da2bbc485089d1506150860287b3191c2bb811709160f6223bc37f0ade179c32d810708ee2c5a147c541051d004e55c801283df07bc00948239296004a1d0c5410741202e2a08bde82cf059c00948099752004a3f4cb5100251f464e98012874715041d147b791b2004a3cdcacf00251df656c801282f705ec009407980f2004a3b0cb4b00251d7644d80128d731ae400947599606004a129c25300251d5e60d8012826304c4009435b86b6004a1fac3f500251d5657b80128e9b2c34009473993aa004a399c90100251cbe5518012817f02fc009432b8656004a37dc6fb002504de09b80128e5727bc009432f865e004a122c24500251c8e42180128e3f23bc009455b8ab6))) (q (q (ReplayFast.packedGroup 6 0x198c3308621002a005c006834905fa14f42eb88fc889b0fb433186610c42113436c8015002e00341a4853d0bae19d447e8a4f0913198c33082c301e220543fa892d14c51136310843b8baa0f7429e441d8c3218941f343ef8f2627fc3b142b7813e0ada081c15902050fb61f6866102150fb617f86610cc60e4c31082c1038619e429e43eb838605f21f4c01712ad0ef63ba85e70fc20bac50f8ad1061e1ff442243bb8cc619840be8814876f102c1d740958bd20a74303409388e228a2047c48b140d0156370844d0e7e01543d583bd07760edc04a8093011e0fb421d87fe80ab107439783bd011e025404983b707760fac3b883ed0ffe0e1c2c88055105211e42ae83ef07d218f42c18aaf0c02122427085af089e2e2c21383690c090fb602a86e710510fae02a882907da0fac27186351059138e02a88290aba0e1c2f9828d0e2e0a54395874f091a138c052890708160ed2395c48d070e015441483ed07d21cac08a80a5120e0ed4205847109e9015602a844d889a20d202ac055102e1b8431781c3083a1e5a397c72f1081113620e883d07de0fa42de844c8fa306b40a247c58aba0a34479472f907a0fb41f7864d0e5d15de1c385768e7f015440b46e787da0fac31a441d8dce10743a786a4883b10743d586e700d60fbc1f485830e7e181c14d82a10f8a22ac41a81d30e9e25043b881ad067a0bac3ee47cd8c6e20ea3d9c63711bd136e31b84da82e319640b847038c761c0a3c7c04512dd1876177861c85eb124c17a43c78c760f1a3bcc56d18d118e631c8a2c88fb11f459d469b8c6e3062239c2ef08e50536246814c8a1306a434d40d985d60362003c2e9000d13ce04d886a892f13cc24b449989e612620d8c4f30361132e27984ca899313cc26444c789e6131a208c4f308211036279840c89df13cc27744ed89e613b200cc509003106ae0d58018835f06bc00c419f833e00620d0c1a1003112ae2558018895312a400c44a7894e00620d6c1ad0031120e24180188917122c00c44898912006224ac4950031141628280188a03140400c45078a0e0062205c40b003113fe27f801889c7138c00c44e589ca006226fc4df003113862708018896712cc00c44b98972006225bc4b7003112f625e80188a07140c00c44918922006225ac4b500311a8e3518018834f069c00c46a58d4a0062247c48f00310f8e1f18aec8dcf20a420e87ab00aa205c37086e70aba20d40e984c302fa1e3a373c055102e1b8437383270f161de441a478b8b9e23ca3bcc4c30f1e107411287aa8dcf12fc373473f87da0fbc325865f0d0a2102373c4ad0c0919162ea86448c0b005c00a800d0dcd10ee39187dc883b1f7420e80190dc2015440b858d07da0fa421d872310e613d220ec6a5083a1dc43ee87f512221e3a226c5750c0110763708055102e163421d87dc828716441c3851880ab1ecc00c80550f5611343b88995107a233c3e2841d105211d42c086e107d60fa40a185af0b8220d42c5839706a21b42226c41d105203b4226898510791136370841d105211d41f483eb0b020e5c1ab8835051a0d4407680550f5629143e887c503860bf4164441d883a16bc0a1441d8b021ecc00c80550f561b84554844d106a094c3e285c5083911362de841d896a20f2129c1e71045050e2c08aa880ab0e3c2c3806b07d20fac3e687710fca0e6c1cb835100a201540a18829162a0d5c41a8253155a0062129c06b083a094c32c8a6c84a71b8442087df04a5107641e8a8b0dc2070c10f828d07de0fa429e85af0c09050e03587f3076e1cfc1f683eb0856200c4208aaf003212443c58447089a1074083814303a607143bc4143858a036c0a1480387da0fa40358c3f096a13d400c47e580d60fa41f587cd0ee20e3c22d847b08d211d400c88290f16210425a8c3e8f1720b421084e10f161f7e08b87dc8f9b161c2408ab28ef32bec1b246e18ef2006437088170f6711ec55746e18dc220a43bc80190e9f11c455746e18e9e2104370850d106a142c1f783e906da15a430386010b5e2f6429e87ab03860a843e28b870f2f2a2c41e47798ad21d3c42086e10a1a20d428a83ef07d60fa403586a30ef21dc42a587dd06321e5c3e28b87107a181c14d887b16d21e3a3cbc7f3012a1cfc17e88910582282c0eb896e8ef31f740d6874f10821a8c18c8a0e8e9f1b8430883ed07de1cbe03586848dc301ac2b486e08e0711a41e346e187d60fbc2a244cf89fa13dc05984ce8d5f0db4249884288d711ac5904157821e055a30ec86b040624f446145a18b220e1c58c4019932a0062204c1c315150d861e983610e061022239c1a912d510fe12f82f8887b163421dc0730e5d0cbe184847285eb0db4039889b152607840f4827310aa108407b844285b70bbc4d04267851a18b2127c1130b4106de3148554829b0e1c126401f890a17c200cc85f003e12b400f885f0032130c1334019829a217c00f8019036e1eca00cc7cd00320d44127839305b6216a127c01906a20bbc3e68661049e1f943b082f510b621bc46842f58b12081c3aa8425065d0b6e0ec88ac849f00643e687e50cc201ac1278439087a095c139885105de146c549890b103e21d4431862d0c82136c430424f86a2216c0ec88b2803300643e6414f8b9e2f3a00cc2f50fca0bbc21d843f027a0064199883f02261b840a04019887e) (ReplayFast.packedGroup 6 0x116c3e4823d04d309a434b869504e613942ef83b1092d08f6350899f0fa507be41f819d027e0bb4089814101b6187c1728233055e18a400981ef003603fc07d80390a760b1c31b823c858f26e4433423d8c3e0b940fa82af053608f442487990f9e0bf432c8753100e004c2f382c703920b4c410856b0c06171c2da825f05c7054417c42d381b22e04429423d9456004a0f7c61f05ca08cc0fa82b505720aec314801310c60f9c29d806b0bce2e7438d413f8c3e04fc11882e4827f0bb405fc06d0dfe1874199407986fe11a4225401385da10f41038761002609042fc806700da16e437f862b05760ae43ab871b079a1c141e583c3022e04d409f83c906f211a439a8357082a10ba009c76105da004c036823d0eb216e2009c0130352026c05f81c3040e162417682d311ca249c187831905c6077c29081ef0bbe17dc2808079074d214647c8864874f001c03582ed0d4e12440a580db12ee23e443640798b120e9c03c4501887a01ac42d42e3840e0bb4169892711ca0c642c482e3021e004c0d4809b0ec2214401b80330a02019242dc85b12ee219a42dc06b12ee209c42789290fa914060d482ed029610f41ed840d0a010fde1fb886d1776213432c84150c2d21461e6834f0bee1bea169c01303520264176862b05760ae416981170eae050418c803712da0f2c1ec42d385720aec31480130352026c103858905da1bec428831905a617dc0a080370799214600981a90ec2211e176833280271d842c482ed0b721bfc314862b05760ae43ab88b10226045c05280130666045c08380bf087a06b40d18133027a110c42388c10f3d211e423881b16ae2112423c6910f2a20744b0885290870f5c1ea8396833f06ac0cf80a4908310941a640198356102c00c41438a4208040a1483d892a2812340c4b909522f5440a459f8162065427b43838b3e0e0c56886f30caa10ea2cfc6810c2e150c2cf83830dea08ea41dc2ad10d520d6269844701622dcc30540b1816213da418c28d0a7120a62698465105224722a1c4d30c2a111c308854315a120b60398493029502c605884f48aa7177c2a9482989a627aa224c6590c62112451e87950d12134434385df14d61c943c48a1f040e299c2f18967101a1b8c2ad8b0f0f191126238847f08f611943c987630f1a11243ca439585d21a940038395034220fc19a4675825619d40964219843218220eac30913fd014e0ea8052903f12c4489481780e6209a401c58f11991fde32386ff139e1fda145c28b042913ce1bf850d06ae1514570856488db26d408b84f308d90f9e3f983e68fff03ec07a870e8fe70ae415d870e8897179c2258b1711c6152a3dbc22103ea147a05fc0bf021e1eda3f2c5c50c050c362e2830c8fbf02145ea47dd895212e436c47b387b600623d5c1f5124d109e32384a9093e109c4e18459022e12623cbc46909a61eca1cac6ff035e001a0a8c15102a61b4a1b0c5750b82073c15082270a6218240568021072a0d823b8c591070e270a3aec1a1035e0292311c06b01920b0a28bc5890c4503261df86d30a2e0322127c099049d1d3e08b82eb035a052441c806f0dfe1ff239fc78b095a0052397c25d11d60b0a05ac0b5048115de2c884210aed1cae376823a8e03174c54f46fd8bbe0f4233ac0a90ce9015602a8c4c865f015419746eb80aa31d2219c05508650bde02a82f68dcf015453246e180aa315a2ddc0550b751b4e02a887e821b015408646c580aa2c42361c0551581065602a81948c1f015430746bf80aa2dd235bc05510f91ace02a8b128d570154598467980aa1b1206fc05501bd19de02a8a408ceb0154369464b80aa228231ec05514ed058602a8160877f01541df461980aa1aaa21dc0550dd50fb602a8700877b015435b43bb80aa1b0a1d0c0550d7d025e02a80968477015437e41ed80aa1aca0eec05503b901f602a807c810b10ec0e183ed0cc6198411d8217010a1b641f48941111a05f461581a3149e0bac33b8772810b0fb421d81c3010a13141628b8d0ec603b43c940858972220404283ed0876192c312812303da18f41de41ed810a08ec10b843b0c3218940f6811709722204042843b03860eec26983a0877705f42628794874322043258a6083db0bac1718bcd062a0e82042c1ed077619d411d83ed0876070c3308625010a0b0417f84c50f2502160be892d058a03b404284c50f09021626287630b72026c04282b311090eee33a823b042e0fb421d81c30cc6198431286d9002a005c00683e907760b1406d80ed0e7a16e40d188d88ceb198c3308a4f07da10ec3f0863d83860b1407884c50f0d0e860dc821284770e8411d46359012081c4b283888c47081c3ae423b83da10ec44086630cc2192c30c86250c42005400b8a63116214dc2c5822d0476287c18782df16b90e8631a843b03ce070c1f683a118ba1f221d0c1ed0972220421d81e903c20f0c32586190c461894310867501da0e841ee85368743162c2c7823b0c7a29842668bdd0ed204441d04675929a10ea31ec58b045a29e416f463587da10ec0e187af098a1e0c302c0f111cd138e2c087a889131bfc5e641ed8876198c33085d5002a003400b83ed0db2175c47e867505fa07b42448b5c889b299c5358401072e0e7402d880c88771884226843b09c5099620085e71652099430345e9922e0a840fa85f489c7)) (q (ReplayFast.packedGroup 6 0x1c3c3508772811b004c17682dd061e0c64525870e80cb00c41768203045221ac172808c806700cc032408d83fe07d400983a701b602341878319027e02fc3ff413f861e07d400980bf063200c40e188e70f3d02fe31982ac811b0bb4018820310d62f6a030c2ed00c222dc43581b9011a02fc39a82bb021e0e9c0a488ed046204fc16e4231909e004c1878a4a827f00c411481f505da23b400987fd06762114169813f058d02fe030808d116e21ac018801305da07a401b8033074e0b640898117107e0294123806505ae247c283843d092d02360dc88b710d600c4176808d017e00dc01983a7084e044c41f83b1014906e601882ed0372238441f822d862e240205fc0bf092202341ef801304ae00c41e68727045a0ad4114828f083a24344648234845b023405f8491116e21ac176824703ea231c1ef801304ae1c9c1e583cd0e0a0bb42768329020e0e9c13483190c8223b42ab8c52817f02341ef801304ae22dc43582ed05f62d6c083883f11c2091c382872703ea0ca2046c01304ae09cc1ef88b710d60bb4249890916b6215441f88e080c3004c01882ed0abe08e411683e701b2163c139843d081a124c5b78061075e0fe417d8107017e023421b834d0e4e08c4387434d8062070c00981df069a0c3c1b383a50b82292c3ea43a59496219a1b3c9e511e2219a1a6c1a9108d02fe00980d904e6124c1d781ad08161bfc28280be85f70bb417d408d85da0c6432082dd1272044c1e583c3069a11dc22186a101fa132a030c2ed16de163c018822d04720d4445883a506ce06ec0ef8061011a0c64621408d81b2004c01881c3011a06a443586ff0532177c459886710a6112e32c8ad0811b0bb441680fd011a1424119406185da06b4030440d85da004c01883e701b2163c21e822d108a212420680310386004c17689e5174e170442687c903be1cd443c810f109e2f4c16e440d85da004c01883e701b2163c21e81ad027e043c39a81df081910f6139803b006e07942068493084e11cc1d7843787b61042206c849178a1f221f3c031045a004c1f3840d086e00c4009844b0e69103600982ed0576043c16e88ed061e292c42743e78026013c018822d04720bb45b683df087a10341f383cb0e1e0c6403a82dd03ce044c38384770d4226b43a144778c820c6417689b7067613b40d6440d887a0f7c009804f16da1034018847708961c9a23bc013006208b4176846908ed112e0f08074887b004c018843783d201d2213c1ad0922052a206c03110360f7c1f3870503d20f621f3c03103c20f621efc10f01ee0e9a1ecc07500250bee46182fa874f0bb4461886b028108ae01882ed045601b437f82dc855b15a4156432181ee03fc39342ad8bce287c3088546827f01cc24a8148806300c409f8006846b2a3c387413f9076187205fc2ed06762d6c41f4031827e00c405f820310d60e9c1568235064221621d3c2ed022e13743fb432185da0c8418c8b6a846b0ab401880bf040621ac09f82ed046a0e9c17688ed102e052211ac2ad002618cc01880bf04060b6443581ff03ea04fc176838f0ade11a4194810711da05245c9806d046a1c3c37f84a501ee213c5f484f310cd0ca6234837f0ade18cc56142ad817e080c1ec82ac85cb0b5c19942ad8cfe004c01880bf04060b6443581ff03ea04fc1768149172601cc03682350dfe1294172870501ee2fa415642e585da0b9400980798c6615bc03c42e585ca00c405f820310d604fc17683df02922d6c19443df85da01cc03687f710390b9633f8013006202fc10182d910d607fc0fa813f05da0e3c1f38149172601b411a86ff0fee1294393861b01ee0f7c17243e7817e080c1ecc86b05da0e9e089832985ae10da16cc86b05da11cc46e814485a301b4119c6ff066502fe176890d017e0902118c4650173134c1084031827a116c00982ed0062122c3518495092202e4199830f0dfe01b412082d70282036c0f78a2f1036136c42741ef9496216205cc0310d4a124424a86a3091604f422d813f00260bb441f82b5121a0ca408984a503ea08cc118814103de186c06d82d101722fa2168c013055a0b9445282d110cd00c609e813f00260bb41d38031107e0ad4486811306421fdc0ff82310282125c07f82688063004c1d3804f027a04fc17683330dfe0c5c18c806d0d4e090412481ff05ae0b6403a8141010a00c442e80cd01ee125c21383d8806300c41d8c06507b61032134c04f16da09a21d3c01301b209cc2498073027a116c09f82ed074e0a6c41f82b5121a044c19081f503fe08cc0a080db07ce216442285690bce25541d843e780260b4e2b482d2874f124c06c8073002604f4176833318ee090437f831905ae157c2c781f503fe2ad417282d385a6213c3ff83a685cb0b9442c43a797021e7a172cba310a50b4e26988a885a3004c17684da858f1a940f7426981ee09a2156c8211746209a134c7270e0a1e5c387423d893e13b20f7c7fd08b623b416e86a703ea1244427884d1036211432687cd143d04fe176813f03de090430e82d1066507be09f82b90576189430f862900260bb441f82e5033a0c5c089823316b605040f782690a7608f2134c03910c508f615782ad047a03fc13442ad81f609a63838bc50e3508f60828039055a20fc157829b047a1f3c17e82690d42235443242698ad209a211ecbc50ac2) (ReplayFast.packedGroup 6 0x8600d82ad10921ebc0108881109e15e415085c10fc2180c2ef88c88043212400d857905421704010836085a70ab45e2884885a30b4462f88488043073c62281c70c06182411385310bd60ffc01086de85a3206c16382d105b2177c16942d98a2e1f82169c6a1109e1a9422588450e461f82168c7e10d4a1a8442785e7089615a410b86310e8e1fec009877505fa24ec53382c101d6050c0e4854b18061bda165c01b0553130c15482c7925a1eba156c4c50fbe2672154c7470ff601ac3f08013072a0ba422b877508f6213c2c0840105fa223c16182c101d6072460186f114ce29ac35582a300b2100c30485c7168d0a9e102824085330bf4149c8910f450a16202860884e7120435f80ed17dd09a610282da8473063c3a242378ee2046a11ac1a10df20cd208dc591023508c62b488a2845316bc29a85330dfa18020eec0e103b9006e00d87bc8437193c328823a83ff10b430b40b38c0602cc30041f18b0e2a2209dc08504cd047e4358032812f05841d04033920e26d2016c415092a026c03780331112052a00cc1ad092a1d3c19b8319062e1bfc27880188037006c215802c80371f240ff801b02761f0c3ea830f03e219640358a1f096a0c3c32c86870bc616243448a670b021bfc05387bf0e5a11ec51e8a6b14720fec26887cb101a025c1cb842110861b941aa86770e8a1f3c1538189010a099c40882cb023e1d9a09dc7d50cb20c3c09d8a1f03e208dc03586870bbe157414684b50e2e28f43e541f180d61efc39687d3177206d65458289130904ee3ea81398cb20c3c50f8065840e1634032411b8842121409d40b987ae0f541ce401b803607c2059c0b30d6d006e3e481ff046208d40e1801b084604e4445401b8faa08a425a8239046a070c035825701721c1c1ba801b0c5214f425681388037095c03580b90e0e006c3df872d0c5a099c28585690bce151c0fa81b505be0b9c17482eb020e1e843b3821b03f211fc097812d15ce063415f86aa81730aec31682670a1615a42f3854703ea0b7c17382eb020e046c3e588730171095e15c8a508473162432385e70f96196456884b484631f241188237915e08d6261817d0f0908c600987671222130c3c24229845207c2115c167186e0b7a114c6610cc612fc47e41ff83fe0ba411484570fa508a633481f083ff07fc11487c883df0c2c1e081ee845308a40f886650632130c350878511920d6c17f85a90b4a0b040e188af159614e41b6804c845323f425681f083ff1f2425f81f1932a1f4a0f7c30b166e183455d823a83731ab437986db070206162a28549050a07ea0a1ca0b16821e3a09fc58d028504f628e8802805b1f244ca87d300d61cb409f87850962131425e88fd08e211bc0c28767002621e43d087d5027a03cc0dd802d0f9e22bc2be89d7085e0d7436188f6805b26543e987850962131447e84bd08e206143b38013027a036c17581a30cc2146c016835113b610bc3e584130c8e045c3168141005e218a016c9950fa61e1425884c511fa198409c851b0e5a01ac25e8471030a1d9c43c87d50376004c09e80f301b61e8417581a30b322b2c29b81b913b610bc3e584130c8e045c3168141057200b20dcc5830a4a06e41a983ff07ae1f0c478855c8377134432b89e7138a02c432d81948373160c03587bf0e5a08ec1df86ed0e2a0d8c2e6840114ce29ac50d418588e211bc2cc87bf0e5a03b44a08a5d086a070c1a88acb0f9e30845a9823a827f25143e4413d858a10d40e18c6f115d04ee1c385f1112a060c27741398b9e30b2099c41508ba134c32440d9822e121c5b686470842013c584845312da1ff4493846d0526061448340b589221f42046c1e7016a2e3a01dc03b178d019617483170dfe20fc4d2406182e207b2011c02309ed00ce052890703560edc0a4837d0b4500c615489a8802700c4009823705da08ac09d82d0802700c400982ed00ca08b401980d9022e191c4938965009e0e9c17d82dd119618ac22c803709160c641e584ee80670184018803305f6043c0468471026604e406d803712d21c9a09cc13300c200cc17d810f05da00c40a581a3027207a43938b810e3904e601982ed0296062401882fb021e04cc4588061011a11c4009827300ca08b441f824700ea0ebc1fc84fc82670234019801304e60194176822d107e01842158031001606ec0de81e1027204cc16c8473062a2efc14c838d078a0dec20883ae82670194176822d107e00c40f081df00660bec009813306660c3c18c83a5149626e209cc03103c20194176822d107e0f64123408d8066023409c81ad000d04e6030806505da08b441f8247006206b40a582fb0856078406d855f002618cc0e181230d4a1a8c428850d07ed0236018803305da06b40a5803705f6043c009827300ca08b441f8061038622c4393808d0e362fac38283af081608ca046c06108be00c401b810f020e0194176822d107e091c00986330b1e26cc382403380ca0bb40308013011a00cc15d810f074e0b7447680db061e28bc0f7408d806207840ef813d00ca0bb4116883f048e004c03a849506660c3c18c83a503de24144dc4033827a0194176822d107e091c0098031011a08cc0f48033075601d2046c727027a116c03282ed045a20fc123855f00c2004c3198031011a041c09c89b106fe1c142c7883d03e21c6c4cf86910e86))))) (q (q (q (ReplayFast.packedGroup 6 0x32c0a5422b90ae214c11f80850d4a19f20bbc62715be1aba061c837003502a6424886509861e62051c19510ed025e2c4802880f72f840514029885a1c843b5806b02ee1dd405482e900520dec213807b0f0219645338a6b076e1dec061830f0dfe30140538096818701ac17483b70ef608ac061876e80f705dc3ba80a900521a843fa807a86f702a41ad842d02ee1dd42b4802901520ba403587210ed619645338a6b0bce0ab45258a6105ce1ddc1878a1512721cf41bd82510dc60f0c30385c7054628e21bdc72106f601ee3028762805302a41748217085a05dc3ba89f300d61c843b581c307da15a421b8a6714d6179c1568a4b05ce1ddc1878a1512721cf4225801b01660abc2d7837b0666302c13b8763031200a407882ff00f5112e2b4825108931b8c61d83c2886f10b44f9877506b60fb6174842d07da115c3c043ed884e19641f6442785d216042ba876f077e1dea1f6c20703860ba403583b70ef6076400d82af048609042c680510ede0d5c4c140a9885a05dc3ba89f300d61c843b58765186202a40e18a0103a207340e2801b0bae2e1c3c0846f17a21ab437981b1051a190c29e876f06a22d5c20088188363179c1d88a230c0e13d427e82a502de07b2054c76502ee1dd421689f3036202a4496801a815301ac2168c310eca1c843b58b870f0218140dd83ed0bc617ac53586e309fa06540548a3287db10b45c3878105ce1c843b58763181e16645338a6b0dc6181c27e83bd854a06521cdc2a115f106de0798abc83631dec0bb877500d610b44f98c3114be1d94390836b02fa0b145cc876301ca275c217835d03621e043508881119219f42d28c0e836310bc32c81bb0c7905de21581b100421d8c00d81770eca0c1c44841b1836206dc042836d0bae234c051851b159630240af82d99082095e15d862c83631dbc0d881b782ee28040be84c30ec506c60bb842d0eca01ac390876b084e1a843c08a6b14ce130c3b1874505fe183416c417785d205dc0d88245085a05dc0d8876f00d6160423d808505d206dc3c086590bce10dc50f8b2908420c3c2d78257142a1cf41ba81e90a7a142c3148a94836f10b420089f900bd06c60a780a282ef10b43bd84490f0205dc3b781b70cb21bfc0d8822b85d201ac103872302ce1ddc31484d30df6177c34241b782ee1dbc17482b500e206dc103858d048d06de22481770ede1e0432c842d0ef606c617485e700d6287c342830f09a608ac3bb862b090a28420bbc06b08921e04216877b0af611ec53587210ed6299c1de801b036e16fc2d881b1014e05dc0fa8ba3040d06c62008b670c9505de15782e90dfe0b741998177098606c20dbc40105d2085c59480b30c12081c2ef86b7014e02b437f839b04560df40db43bd885a1004390876b0b822ca430086090bc60a8c5ab8b67101a0ef458783ec88930ba422b442d8d4a10b221ec6ff06690efe03283be886f1ddc3b7838909b62022142c2a3050910b625e8763097222342168be100360c1c25a8b8d058510b625484b90d3d04f6210842510820e2438c813c884f1f7c051427f8c1209fc300441d8c6625ca0f3c58f03ce31da0ccc3bb0daa06621d8c56d0bce100420383ff05ce1034454868b0d0a07e430886130caa1b142a2843b07622b92206c56d0bce100420383ff09a6135c33c851314722a143bc403583d614f401a8b8e88170e6c5a2839687f712ac1ec43f983c6006a1a5c017001a00541a543f78a420d3a1f9c08511550f9e0f3801a842b238410a43df8d9a1e8a1ecc3d9097212ea1ecca99097a20521e1c6e30c0109462898250877f1ae40b343b78a2e162410386b911ad0ec626a8a3a8707134c56882e70d16184c1c18446875716fc2d885830c62100402e839d0a5228d42fe8bf3054a2c6c345816d0dc10e9e5f88c6c874b271405883a0871b14540fb8b708703301c00d43678ee6006a122c635040e09121b1c45d085d077e3cc81df0f3a16f43298aa10cd9077e3cc81df0f0d0d865f0810a85631d4435841df80261d8c1748c5f00360abc22b83950f3e19641b1833305620d840ef42b185d2004c103858902ce0b7449c82bb02ee1c7415881b086c715d418786ff014e11220efcba30bce2c7c53081f515a20df42668243177a1e5450c81df0e390d861b0858f072a0d6c31b8659143a29ac17485e71496299c568830f06ce006c157836306660fcc3c6436784ba0bf449d82c1141627fc07581c900421b24392878d08fa1aaa1b0c55f072a0d6c31b8a6b0cb20ba41b087530f32179c5258a6715a20c3c42986471272285438d837b04ba0d9a1bdc217003602cc1578c6286c301d41c7855f072a0d6c31b8659143a085c62f86370a1a2fec53586590bce299c58f82e715a202cc1c086f50dcd0d6e174845700261e041ad89110f3d0d6e174845700d6204c3af80130f020e5423f856906f6219c286800f06b60b140e584c3109e09cc610860f06c10dee009878106c6006c1b3c02106cb0bf44ff436385d20abc0f385d7171e05944174361930e185a1adc0ed069b130c42742fb86821cac1b242ed89062252173c4d116090b962178419082e1b4a16dc28718450a0e14181fa828f05145f3814685b306440f6402189860082169c0130f510b4615188fe85970ab442941e183c204f2156c5e708950086165801b05a20b4c01087f50fc1) (q (ReplayFast.packedGroup 6 0x53c0f585e70ad21e342e48a6b14ce100405386b70c0d08761878bae817b282c49080bc83cf100423d839c836316243c341618c62299a00fc421003d053612081e6827f06f4199405f8b1a01cc09f814d10a9012610e80490d4a017c0ef87830f32221c0248161097230aa0b0c0490d4a19a433e84a907b20bf4137405f810a1a02024c1b10f0e1624024878305d2004c0ef83bf048901260d8805f0f0e1624238879f0c62160c5338a6b00921e64042828d04ea07940b0824b04ce0aec38e81bf0a7a190c1a8878d13b611320b0c1b1051a11c43188413094220d4217879506a210a4061853d037e1c72024c63108e2160c5358a670cb21e2439281d3056205840d887250db60e8402481fd14d20b1202fc65f0d422fdc0d886a10cd2017c25483d907ea1e1a02fc42b0992127c02f87868863036c21843ef838a0b02016c02d01490f960c6864a879f19fc35341b1836208764ca879c836306c413a8786836306c43c1821d085609041f38323018207940f5820b0f3e1a941f2865908e2287c2648787061e0f3c1748013066624d43b1818905ba03b44c641b1843a18cc3c487250ae224b419180c10f3e1a9423881b1071a11bc5e886b101e60b1213ac2fd08560fbc44880130f0508763cc850d0ac618cc3c48725043a1a84352879f08e2179c17381df0cb21e0c51383b1071a2ba435886e711e1087610e81df0f0508763c38799043a1d8c13a84cb85d60d9c435831504ee0cd210ec2170e922502008c5630c66179c5d183b105ce07e400888f1054a08742d885bf0d6625f432544bb8d8e1e52061c3f9018502f633980bd0cdd12ae00987e2848f15cc57e4215842a091a252c6b1031a07b224ec7210e62004c39444838f02004c3dd44198a4609642d640e38832038c218445783ca14f212eca5f0a6214bc2df851105c901ee3308456803701ec00d41e783ce006a01ac03500350236046801a8043097401040318062006a23bcb8f00350d861b0801a88e71c0400d446d9812006a15bc25d056d0fa612e83e884a7094c00d445d8e72006a22bcbe10035012e025801a852f0a5c00d4453948a006a228cc59003504d609a801a889729c400d443797da006a1fbc7e900350fce5be801a87b7234c00d43b7948e006a1dac8db0035058e0b1801a875f24dc00d43a99066006a1d1c82f00350e7e4cd801a86472e1c00d415f82be006a17ac79100350ace449801a855f200400d42ab8e82006a041c083003509b6136801a84ab095400d426b84d6006a13bc2ab0035096612c801a84e309742ee426f8ba6006a126c5d10035021e043801a84830abc00d408b84ba022a11bc5d90035086e2ed801a841709c400d41eb84ee006a0f2c5d7003507760f2801a837f07ac00d41bd8566006a05ec5cb017a086a09ac523142503061f9801a813f0bbc04f819d10d101d6120824300e601d205bc46508fe11ec23887690fc61f843ed842115be02dc3eb873108f61f6c23887e108ca1f8c23f876901821e8c09a87eb03721f9c0de8b7906162d7c2db82c30ce62cdc0e581db03b906f61db87868373163c17a413581821e8c05b84710fc2119423d87db09861e1c5fa814f0fce05f403585630a1a1e1c3eb87310396076c17f82c301c206e2060c47f0ed211c43f0847b0fb604d40de87eb037e1f9c0e980c0837f05dc3c58bf4837b02dc23887e108ca1f8c210847b0fb611fc3b4845b12061f9c5f1894f118904d610b80b708e21f8423287e3084211ec3ed847f0ed2116c09a873701ee06fa09ac0b708f61f6c23887e108ca1f8c23f876908b604d431f87ed04162ce40de80db0fd60c8c4ac801b046e234c3f3420b86a20db43f381d3116506f659c80fd13e21e1a09ac13508e21f8423287e3084211ec3ed847f0ed2116c0de839f04162f8c06d80fd0f0e256400d88d3130a1faa105c217015602da0dec0b70ae211ec3ed84710fc206f41a8836d0fce143456d41bd88ca1f8c22d84710fc2085c05b842108f61f6c1d781bf08ca1f8c23f876908b611c43f0889d022a225405b8217084203f44e183db09de005c26587c70a4618b40de8acb015504d605b847b0fb611c43f084650fc611fc3b4845b07460ea40f181350e6d078e07b8b39049904d623d87db075202dc1d184710fc211943f1847f0ed2116c1058b3901b603f409a878708a2127c4ac801b046e1f9c0f18836846f085c29280aa841711ec3ed80b70746085c23887e108ca1f8c210847f0ed2116c44e8135037f2f8c05540b788e21f8423287e3084211ec3ed847f0ed2116c1c385910be2053408a8adf0e6e0fdc05b8907041615542f78236816f116c23f876908ca1f8c23887e108f61f6c21b87a30b2205341fb80b70aba1f9c0e982c117ae0306261817d0f0d02de22d847f0ed211943f184710fc211ec3ed84370f4610842f881150b220e1c1d983b507a214643cd836d03ea06fc14a87e7014a02dc0608c4504de006a21bc591029a0e1c039858d027e242442a442780261ebc3d887a901b21df21f6c64700510ede07e8b7e818f105c2688657077218c434285eb093a196c1d28a5d085e0edc05881ed0d82009c0638a7f0d610ac620b84d10cae18c434285eb093a196c52e842f016207b401380c705610ede23d8b7286f7186438885cc85c7195455b423f960e051a0a4c30304be171c17140cb8292) (ReplayFast.packedGroup 6 0x185430742e595560b9226fca550ce90ec631b83b0881b18dc2064259869e0962213c2eb084d051e0048146847718ec11d403583ca00d226ec5830a810236120808c897718dc2a142478c76091a0f3c58103cd01fe183807e873715e41cd438d8c6e0e3208fc2eb023d105e20b842e80330bac00c44818902251a25bc085117103661fc80d8877f0ba41df41e3890e078a258c4950e9d12be28d878a88cf198423343d98a360f62116c2eb0459120e3238a1486d712041b544678b9e2922135c4b50cfa09bc135415782ee055a0a3c0f7028d118e26f802281c303bc07086d2836b0c0403581b488af2b546178bb70581114e28a8c46886f1d1440d441b96d21dd21eac3d307aa14c21d1c06b0ca62872020c041008a088a159c4e1004501de00987e6806320843bd8911083601241fd82c50fea070c33d824105d20e8c21b82b30f8201dc018444d8c4a262a20dc77b12220ff602484c318010fee49d82a981ce03b415480488357125403781ab02950fd626984670c910f66126846c875712c4024425584aa01221d4c64d15a10e0e257804881ff1624009806310d606a410785b90c5218ac28c890b0b2d018e07f82eb00c6052c2dc802f13210dae1c188250ff211fc1b5898487071fe423f84b48703083c28f437186e20e021b5c0e702350d36073834d12b21eba1a6c307137e07ca195c8390b710c8e0d689dc85630d5c1ae835f0c7909d614d8b3c83b307641608941004109ae33484a907b21f745c084a909720f2212cc3490386074c22b871a848b181c3f2824484ab05641fd424b861223ea122c401104908fe4d787a284770dfc5614147821e051a114c421090a2f8a104c36d094e030a0fec0130fd5068e0d1804883bf1ea45c487b0838320945c4885682eb090419e40fd81fa01220b1c193015a263a0abc36d065603dc212808080bf12342c8805e80430c1c01080488047008c54040658fea0122011c0230f761fb40ab817510ce0ba40b18589040e16340328c5f05be09043ac41758fda008c3dd815705d20d6c1df415782ae219c41380230fda204c3af8483122209cc1a6804882af055c0b1c0230f760d6c3f6415780461eec3f6858902a7004c1748244827b20242c58207051a16243aa89150279046e25b804881b3082412a81c08047008c02487ed132a21b406c892d03460bac261884f0b06132c4bc811b10ce074c1b582c5104e036c14b86ff062e01bc04181570281046e427847103460bac2c1881f0236070c0df83f902be1fcc3ff810f052e05040a28315062e014448382230f56125a08dc1e503460acc56586ff06a22d3414b40d9804601244ca886d0986213c3c080ed08f2207c4a084350386074c1a88acb10cd028623180a080470bfc3f68023044a219a011c89102c6204c2c1875f0c1a05d411d811b10da149438985cd03ca030435281cf109e008c23d846508fe209c42c87810f8a0bac06c40238d761d7c04e8023031607b414f860302a6197414082f8839f11c40788a5c82eb046c4368599137a05d20b1c88702c6219a0d3c3fd0c0d058e0b181759286213a0b1c11b10da160c03f81e5010a204c3af860d096a0ffc4de851b08da1fcc0ba829b053e0a940b181ed1082062c3b684f90c8e135442c417583ca146c23687f307fe0214304860707ae177c20c88410eda1624323817d10b2070c23280a115960db4413407f8542073403f411b90261d7c0f7410b834e0122084c5c1039e31145638175038e17b40fe404982161e6462f80490f26092c3ce811b045204243cf411b809212d43c941098cfe08fc3b180490f26042c0ef87490f061e642ba87890e4a11fc00881090f2a046c3c6859703e2204420083ab03ea0df42a98600823715dc24f811a82131c943c481df0f06042c3cc823f0ec611fc008874900d615d441482590c26195c49885c30b7e0eac0848267965a0e0a12cc10b0f3215d40ef87830e9220a411f876314be1e24392806b09a627145bd8a6b001e07b435881c70ea216fc20d864a847f092c3ce80490f261e1c175887909961e7c3528659047e036425d423f8216077c3a4824b0f3a1e1c16280db099601ac43c879f14ce1a94535865904ce042c0ef87490f3215d41a8852f0c2a0bac03580490f26096413587950efa045c11f426b88ca20d2133c2eb00921e4c12c84430c5610842dc8795037a119459a4259824601243c9872508b6121c2cf84d30f29092e08581df0e922a2a114c65f0d420d820efc10b03bd06c61a88a3f0451042e4ca879d00921e4c08581b1132a1e740248793049609643c6424b932a1e7404281b10b32173c125892d05fa1e0c16081c31046179c44f879e84b3053c4968782849701243c984b50f121c942c0847b0802180430385c705460a7433e86a10f3e18c41738a3912562c6c0b6868a836326543ce808500921e4c0f2832314ae0a4428d846d04ce06f413b899904b21c74420824b04d616b41c581b0849726543ce80490f26295c060824b0f06160c191879f0c621a94565844b06a20db43c6804d08f62d5c226425984b20ea2133c9950f3a01243c981e5010a295c28d846d02c61c7442083230f3e030435286590362179c56887870f2a191c15d876c836302140d8826705761e1a125c0490f2626543ce8a570a360c8c3cf863101821a940f28725042e0f9c120845304a6))) (q (q (ReplayFast.packedGroup 6 0x69418d42318312063419c829b046109ae2808336830313b44408501056a20fc18d818083cf068c1778501066e13bc013418189d6145a0bcc18102f2050202cc4710aea0d5c200841703ce0e5c02c8385101a1bd4373827e846b0d7c0ed88b282d705ac26a868c807b2e6461782c103962d4c36986e706ba2b3201dc08703ba00ec01e41af932619f20d0c19f005103fe07f81a10a16140c18d81ae83b30b7c5e182dc834303fc0d081af8a160cdc11a84ff0a210686285831b035e03fc19e8319053206f207fc1a101fe09ac177842d03b200c2135c0ff0342142c440826b09da0ba425482b284d72204285826a856712e427c41a183420bac07f842d096a12f41a683190566244408541a185e206840d68299056703fc440850b06720aac272851709da09aa0d0c2f1034203fc25e829386060a4a0d0c0ff1102142c19282b3034212a4276848b0f6613e603d82bc85672204159826a87fb15d4018439197ee0af207fc50b01fe001c3f5839101fe00c43d685750a1611d414d8241107e139428885df0fc90e4618c83fd006108d611a833681ff084c14080ff04261ee4018850b063e074c1c884c909e613c454c8941109a0b0417f84c08723142c18f831901fe1394155891108e90c7e10987ea851f0c7c23a4213872200c207fc03104260a3c0b387eb178a03fa147c213051e12464d78764851f142c0d68491051e1e8a248c9af0427142c4ca81670fd606b40cf831905d60cec0de82ab04ee018c089c113045a084c15c8bcc88eb042c19c444d8b72139431284c887fb2bac5d0436389ee13c42848512863f0a6c155860309ca0d8a172c50b035a0a3e1758319066d0a26278855684370bac21e4191833e06420d0c88104d50646101831e82cf10b43bf4121904a11d401883570eb610ac12a851d0b3216fc17240a98a16001e00383190a160ba4009819f03421d7410188c305be113415d84c90566048203bc19f0a16042c18c82e9067620fc27285170a221894278828f02cd019612082e9066500c6018899510c900c6018806512221dec05487e680cb00c4488877b00ca01dc3da406580ca00c4352850100d6201c3a9858305fe29ac0b0817d0586183414481ed080e064415286070d0613e2018c7e7006202a43bd821b127502a6009892d0f6900c601884c3109100c603286a50a0202a40b0806b14d611fc09187e7100e1d4c07682c5026e1ed412082e9006204e419982cb831206940cd812b020e24fa018c0310fcd08ce33d81eb02ca020c119413781da11fc51b81d1038a07b423786b081531f9c03286a50a0219a43bd80130f6a160c054877b00261ed40b0806b14d60bac0d188070ea611c406380a3052e03ec07a871b057204dc17a82ca81470c3c37f80a70146259a10dc12307f9019610d8065122201dc3bd4065843601943f3426f863222041cd84c905d2001c1ad850710960cd210dc7b5125a150429c826f04362f043318911092115063bd84cb0fcd14e65798541109214e425f8bc08a8314e45e08945098914e6331867c88c7118c26440cf8346050402483ab019d137e26f8a6f02550fc61f8812e887b0d9c0cd81a5055610f2294c1a50149140e0d78af489df0ad418d431f863e0b7a248c67d17ee09bc1d58bc088731194569439b8632067c28942d988720dd44318a0884e3146c1fc846d05b2057a0adc6770742171c2da843a82a31b4c0a8865d170904fe02e81e682630a3427b883104e2142427883d109de0e22084c31905d6018c0d4813e81ff0c6403181a905d604fc29780130f7204241cd40638b720ae415d874300c603ec37f82870261018e2dc82b905761d0c315812301fe0bcc56f806302b61242179c945109904c60d180130f7214bc14b40ff8b720ae415d87430c561bfc09181a302621d345dd81171702213456f838901fd0a7e18c850b0675051609882eb02f60d9c2818145172614a2143c013050324b43dc415b8efe2094200852f101e1d6c17f89c10316064400987b90c1a07b414f8607050e0a044ba815b05e514d62f28c4e8a671fac009853192221dfa145c8030a36295a005c00b16560a2c5d8452f8b0220942c187b90aea21942b483bf0fd514a607a87428a47139c54c426984d221aa220c441179514764128865109a15ec23a8357159913be15984ed0a390bb615984ed05d90c763fc84750edd0c6e18e831b014913260cf83190a2d104643185b8876711c42328844804f0bbc0d1833c803b009c00e81e6875b16bc2e283e70a7101c61d983ad00e2104222ac2390985060e22a818309dd0d8e2ef851082d310541b140c9943a03220acc159099104160ac810481130564044404982d2012225ec4bd0091066e0cd80488107020c024416582ca0122043c087009103ee07d80488203040402441a5834a0122261c4c3009103d607a804881f303e402444c189820122262c4c5009113be33f84ee871719fc1c545218cfe17da011c69d0045147634980228a2f1a5c01145138d2a008a288c6990045139627280228a171a8c01145098b2a008a274c4e900450c7618e802286370c6c011431f863e008a273c4e7004513ae27580228a0f17bc01143198632008a282c68f00451406350802289ef164c01144f38cce008a278c665004513b631f8022833f190401141498b6a0522016c19f00590e9632d83a489c3) (ReplayFast.packedGroup 6 0x1a1c2bb827d146a2092007c03116f601ec00d8a6b0ea2003c079c6ad00ad038e00d807b04260c0c079831e8123066c155406980f6006c07c809101c601a400d800503460bac26183250cb2287c18780ff066503e6002807b003602442c480e30052068c175801309861ebc3a3806b14d6299c07f8333061e0c5437f8317149a029c4228195006610da071c09101c6084c3bf40e3860601ec00d8097879e086a048c31f098600143f04059820203e439e404789820e0c34f4041942e1faa002c07b08e210ac00281231292038c0208005003618c4018807b08e2025c021804701221ca42078691163e1c8c02c873a81e70f3c3dc82e90879038e3eb8731012f00c4002807b003618c4238857501da3084063813902c625045bb85270cb2299c5358a270dd5015e36d83a100ae0a9454e403d876210e43bb4005803618c4018807b08e215d4002809d1556038c0e780f11842261c32d803d093a299c375403d869a00c2002c00500f6084c00d803d0efe021e04b80698052191c1568776807b0c0c002801b00821274318803100f611c4175821b0346004c1e787a5007a031c5338a6b01460ccc0de82ab04ee08b40fa8ba30b12083408c870b010e03ec067895b00d21ea2020c0310aea074c5cb804101e5001600d8631006201ec238857503221cc4181865914ce29ac3eb80c70356070c0e587690f46068c157830f14960b8c344803b17fe00120d5c7310fae03ce162803d80f611c401885750036031c32c863101ca03cc01e8a5f13ae0ac412e403d857e039400d8631006201ec2388575018e2d4c01e86e70a1e19540ff8ac48323006c318803100f611c42ba81d3036e1cc45cb8a5f018e064412e835d0cb20b1453486d283230394162412187560e42087c0a712cd03fe181803105360aac07f8b2e80f7064403d810f04262132087c10f097901ee109810f097a006c087807b0062074c0fc81670afa18c432c8b99058a036c53489d70c2e14343f582eb00c606ac09041f995de00c20edc4790c62261c26f413988f21afc018407b8426043c18181390f721a9403d4139803600c4087810b0606076c009839500ca059c3ad880f027209cc41241db821e05d625e87ea821f084c087891102cd043e0878213060605d40d7c1ad00260bac3dc86a506cd05d60d687a30fd60bbc0ba403b848200ea0c8c191023506a625a87ea83230644087c225006102d607b810f016906460c8801b096a1ee45d2803083230644018811b035216f45b0801a82eb1a940ba41a980260c0c12083230d4a1faa0c8c2130321069607c81010e8506460b381839222046a0a5c9c30306113a095c659003501ee03d81af0cc6052a094c4c5054d0016564801b0cb20c0c0188005184225740ed86d2824b271c2aa4103856e0cea02fc9410ed100e61778733091a017c01c826881ff07d411640ab87761af2028c2b3037a0b7c155401b8426006a00fc3ab149d006e018801f044a02ac00d87b90a66007a01dc58d18ed007e01880ab003603fc1ab877f0076085c0e987eb06320144095801f071e07c42cb81f5064e295a00fc1d30afa01ac52f82c5001e2dec23f875b0856209400f81030442088c0948877032204940e34191957e2d3c092c5ff09f9040e41281f514ae0f140d4810310ad007e0e9880f0eb6041c0938125003e088c62a885704f613f41ff84ce82571fac18c836314ad01463bf806b001e2dec0e9857d08fe203c3ad842b13ca22cc1eb8051157e1ab40f88a35080207e415284fd031a0e82028c1f708a617f4110403b8156006c1ab877f01fe11fc18187b904821fac0cf831905d224e4032818903360694052893f0322080c08382bb025604bc3a180db00a200ea1adc107024a26021abc3030156006c01881a301fa07f43dc857d0fd60c6414b432789ee0c9c284851e835313dc27883270a121554011837d18a1040e27b8577070e14142738555064e2a6200dc30301fe1404440807b06c212fc256800d002a005c42083490352006c081844308b6305426684c917e906a6181850100f6132c5fa40ab806202ac0d4884d069a14cc3dc434d83a61812165c1fd0f7106a605581a9046b2e344ba41a9815600c40d483030a02132c0e986050fc106a618181a90a02132c3d141a985de14040ba839f03520c6a055c30301fe00c4055884d08e208d43bf80ed15de1ee43f5831905d20b2c032423580620c0c05583fd034607f43dc81d3046a0c64137cb65052d08d605587ea81bf090401340ab81be02ac440850106060d340188aef046306843b440df81be140418184cb09ee0c0c26283ab1102140427c40df8a0200c405588811132159a055c501060602ac06f87a306320d8c1d5814b898a298a06fc50104de1404440867d075611ca055c0ff029627cc4408501060600c42868563046a1e9439487af0eca03b44a081db0396297405580df0f4615942958319073613243d483510462177c266898f09f6107402889e2846b22042808235069b01ec5fb82a787561b6211ac35b0ac618cc28689f317f61da43eb823501da25046108a5d0396037c2b284e113d9052e44085010606079c0d7409f890e2a941bc809f029620fc153886a84d301cc2c6826902950cf60cd8528864b1ebc00987e08607317c018426b863209aa134cb59107e09a216fc31b03360cda159c335067a)) (q (ReplayFast.packedGroup 6 0x3ee11b822501f5006e1508a430035077602a84b500aa07741298313038608fc146876886270adc098824d047e0aa625683e884a71da40ee820700aa031411f82250f461f6c200813f05420d44129428d8f462bc43ed4253912e03da0eec055047e094c0ee8769038610ac3ed802105520b220eec24d046e089414681dc84a71da402a8207047e10ac01087db05520b0a11fc4b50ed2079415b83230f461f6c58084c280231f5c00841b18b0e0e62008c66903620044184890e836300440d88055064e0bc439887a303de142c0284011836201541298011047d094e398811b04a607bc3d140118a16081c11b8010854f07bc3b24253844a08dc253812a836301543988769017a10240d840bd861202f20d8c2070fb602dc3b484f7044a160420081b10f4604fc1a88a2101ed06c612981b105c506ce22d88730f4e10842d0822880ab1fac02a81b284e707bc08d41b38e62046c18581ef03661e8a02ac055079e118420482070fb602dc4f8806b074e1cc432680df0f4606d61808ab115760fbc153801d058506ce1128237069a23ea095c12b03d2071a02ac0550fd503ee11981b10255015623087eb08120d5c112835d00aa03ec2af8a210e6206cc07b83510ed21f6c3f883df060226140da816106260e7407584050d5503ee1aa8272818b160c271405586ba0d7c07d8349018a1934558873106022a2c55d805517a21e8a1afc64d044a03dc2d7866a86bb094c2d78b6105c608dc0f48383038d0d5e15b83558b5e280a107c34b13e20e0a005c589044a14641e8820f0b561482001c00b00050b6616c8002869b0eb4001428b8516000a138c27100050d1e1ec8002868b0dc4001433f88ce000a0d8c1b1000504f609e800282af055c00142298452000a104c2090005036606c8002837f06fc001432787ce000a115c3bf0005053e0a78002829b05340014005800a08aa0bbc1770005057e0af800283cb0794001432387ee000a060c0c100050c7e002840a84a7094c0014035806a000a18bc46d00050c561db8002860700141bd42fb87f2000a171c45d00050236046800283c3078400142df88ee000a09dc13b00050ade3e280028567001417d42b18fbe000a042c08500050a9e002862281930014064428d8e7e000a139c831000509a62578002837306e4001425d87c6000a126c645000508de2c580028467208c0014225851a000a111c6d10005088632180028427157400142078c5e000a0ffc5f30005030e061800283f7114400141f98dde000a0f4c44b0005078e57f8002805700ac00141dd96ba000a0eccacb0005074e1ed8002839f222c00141cb876a000a0e3c393000506de25b800283572f3c001419b875e000a0c9c82b00050646466800282f72ecc0014163944a000a0a9c76d0005051e48a80028273093400141318b9e000a095c53b0005043e0f48002820308dc00140ff8baa000a07dc375000503e629b800281ef14f400140e38a7e000a056c51b000502ae1b48002810f0db4001407b8b1e000a03ac1350a42155201dc50b09e6118a018c0030b120efc0a9401180060a34008401b80060a34317855d03861eda008c53b06e604c2002c5250007000c00280310022006c1128324803700ec008807b003600c4001801300ea021c112809f855a1ec2043c003000a00c42228b6d009e08941c7842680eb004401d8013024601ec00d86310062000c112849d00d21ec423284d3149a0c441898b57183a006c03d84d30c1607b431c86cb088d01a600982eb090e1df408b814702f6201201dc03100060894008807b003600c418187a304820bbc01d8ba3163e07d41be807503860fcc45980f7084a0d4404081e317b900ee03d801b06060bbc001803b0fb62d5c3f1842118e6027a01dc2ef092600ec13480f707e5014e4f887ea8023014c034807b0036004404340698006006c02bc9f10a61014e3b480119222000a007c015067d000e0018347068a23dc00d400380d2001403d801b006211fc07187470006004400d863100d200c403d80030afa00140718747001e071c6418a6b02c2014a007c00501c600c4001857d00d21d1c07f4003800a038c3a3807b003618c401883030aea29ac0b0800f0a1a2e8c2f382ad11ee0b9c05986e70dba107c00181fa801f003c00d800501c603e43d78631006201a403d816114d60c0c174843d04821d1c091858900ae16fc07d8129046624e4055848303ba0f3202bc0f901c600143d78207003618c4018806900f611fc2ba816114d60c0c1748747024602cc05685df0d6e19dc30483b9080203ec40d855b0155014e02b843300a62dec35640ff806216c42df801b0c6201ec23f816114d6015c5f8843a8157162412082e9040e02aa056c0a7032602b437f83f081f701ec00d8631061e1bfc602810e81f300143f080e38986003a055c33303360762007c06900f6006c018847f04261d6c071801100f600c4071857d00d2084c23f801b03a61d6c31880f90156195c26882e7138a13d400786150bf614b207cc0310afa0014426807b08fe006c1ea84f50872133442b8577104a01741aa839c815701ec01880e30afa01a4109800508fe006c0e98b9516f61d6c318812b0cb603e4287852d0b361a1c56888f7062202aa07cc43b00f600c42be847f00362e543ad8005109a18c432d83a50c9613342698ac710ae) (ReplayFast.packedGroup 6 0x29d4237852f02c203ca073c00b11750046005800f01ce03ec018801081f718c400780fb142e1d6c407877f01da29ac49d82c5079e10f40b082e9026e1ee207dc00b01c5039e005800f0456038c4ca80e681d3106c42640e7842618c40078589044a1d6c407877f0f7203b432c813314d6215c16281370e2e0c444e340e3909a2eac4d5400f801e035605d86a5095212e41588a4e8197032c08240d18d4a0302064c3030caa167205ac7fb0e8e07bc3d740b188c21faa055c4a102b10296005822504460f740f1406d84ba131a007c00f09ee002c05d85010fc206dc4a1806c80eb0734302406d8a020214158812080b702ac071403b95560cba007c04100ea003c07f813103ca293c00d83aa807303b4397400f8c62010403a84710072003c39887d70f46031c01d87e309a629f45ab816b0162099a01dc4710e621f5c2c180c7001608942c8803b0fb6100405281c30c0a068c1d584c516e60b1452781e3099a135c06d806d122e0a840fa82270c12181c2fa805b07ae2cb2036c59102be10a4088806c814b10042c8858308e2089407b83510bd200ba036c13b08b203542a6804900bf09b419f402f810a19f4005822501ee0f841ee837708820b7c017832d066201b4155400f808200e403a84710cd21cc43eb876901da031c0078a2f0fc5003e3d1847101da28dc2c187d7088a003c3ed8401116a204409f8953101a0d4c13f8535060500e603a800b044a08dc119822303860d4402f83dd02d2078c01c87e280eb002c3f0406d822a050201dc039001d006e1838942802327c4426877f01d21ee2007c591044a084c1c3879b0441002e0058011001e0214256858905b212fc01d842b00360ae415d806d001a07640e18021058101b6496870a8037002c00784ad0b12130c09d801b07d6073a00dc0850035002e007800b0a0213dc042807501fe04c40364075801e021433e400b801e12d4007803b0856002c3d1806980422242005c00f0076002c2158157004201a407f813100ea1f8c5ab87da80eb02142c8806d895a0af2034c90f046500ee00781e5056e00ec2c480850016089411f8069096a12b425f82d901ee09c41e48b57146100ee0078225047e01ac0f284c3096a0adc19180c50f460bfc3eb87310582070c07b835102c200ac3ed80b700b6100a007c03b0022003c14089ad001f00ec007800b132a0422030c9ad050100ee3f589ad007501560808139153100ee3f5800f0075011e39883a303dd00ee180803b00d61cc459b82c1058607440e28abb07822bac064403b8f4613dc005822505de08dc0a38327048204ac1248243084613cc0368205040218b418d80a510d60f2c06a80d109d2061a008c0130015003e005800f002600443dc892d001e002c00980110f72018c053880f0eb618c40b0802b04360f3c08d402b85fe1834030401188c200442d7800f001600ac5b0811a80570f3c5b0821a8023003c0058069056e0e24112831705d603ec00880b500e900461e789f10435003e3eb80548017003c25a80110016003c0d080850b120c642808517099a11fc60a84c2803703fc0988b62801f004400d880f00621e944d7801b0ed6004400580310f4a06c410382b7027a08240808139037e00ec007401b8022006c3bf802b00621242015c01b0efe00440188a210eca1c8400580110b12089418b80fb005618b40f784f1008d006e008803101ce16240c187b9039a006c5788824830702f44d7872881cf002c0088319006204f401d850b06c6071c06180e70b5e04040fd8a63001a2a642c1803f03de0a3a073c22501ce12cc54c40e7838e039a09ec0110062002c09a813d0b5e040409c8183117a209454c8b010521060e09c81010b12089410382fb037e21044ca8a990e8613cc12b413d806204d42c4842b044a0adc18b8995104a04fc1a880f716020bec3a18841057618b4278822e826b26543dc402b884621040cd8017841a0bec09a8016801700440c1876b001602140d9813d0f4a094c0d8400b83061dac008880f00621e9400581b1135e00aa0d8c34106861fbc1b581b08017060c008876b00621e941a08343001611fc0d887ee830700440c18589036a00a2107c3fb0f5106d648884c2836712d4042813d044a079415b85890366079404284ad097e130c16c8b0101ee09c451841b383ca0adc22a87a8830700440d981830efe00c43b2872104e5006e15b85af0035060e0d981828057021c15b8213091e0b8c0808139041e00aa0d9c01100161e9c0d9877f0ede00c43b2864d0e4201ac1d381b48367002c008803103661184125c7b903bb22d441241b3802200c4005842b132a1ee44128b01036604e411741b3904a004401887b90b1210ac1128317027e20441a8837d01ee070c17d81f10e8607d415d8555108218b42d5822e80eb10242c4822501ee0d2406c820d00e903ee43180e7881203da005c01100160adc2d7822b0b12092c3dc801b8a5e006a005c207056e00442c48225020204e417d81bf079e21040058a990e860aec251862c8017081c0df82fb10820adc09c81010426162411289f1041e10f40058519059a18b2008c7d703ba004425a8769036610ac11f802101f6039c4dd42538426081c1268269055103ee215802109ee094c07382c90fb6070c200858101f5039e07384c284a7243c103423f8a020302008c0110fd5)))) (q (q (ReplayFast.packedGroup 6 0x186c1d5800c801f002c0078055006e130c02f800910e618dc48d80690e4200f2034c009031e305427e8a870819017e4888764806f021c04284210452191c24284ad097e052c006834b0c5a076401b896c80ab015400482ad0fc50156005822901b6130c5fa80ad02620bfc0fc400f8016003c2618009055a011e4888776801f053c03d8087090a12b425f834b00e1002e023800b001e0bca001c07b05de01cc41e80030195003e0048047001e06e43dc892d02ee021c005897502fa036c0e1808101ee108c02a4047801e002c023805f0616004c4a180b480bf05dc18580870ce616bc07b81c316bd011e0058047001e002c03580690016017c007406b801206e43d1406993be1eba02fcc610299003e00585310016003c5b4876b0e420a9a007c00b01ce002c0198c61001d00ce5b48768801726540058281132a07f4019400b801600cc02f850b04361faa02fc009006605343dc85710016046c426810b0fd612c4002845f082a292c1878431052d00ce005899500be00cc140405f8012265400587eb00be018e285831908ea09dc15584e509920a24288405f80121dfc31980330f7215c408d884d01da11e440785e7130e0e343438a8d14ce25040ed846f145e074436440338efe00cc08d8365109900ce01987ea807f046c3b289fd0f5d002e005803f135a016e14380ba80b30bac3238117136a12340378839091100fe05d8009001605340d182eb04360f3c0cf831900770ccc13b81130555002e01f800b00760d943bf403b801600fc23881d50e4200ea01fc009017600cc005838f08e226543ad880f0efe1ee42b8894103a207144ec89ed09c22b741eb83d3043100ce03d8241064e0ba41218b9b04061bfc19e80648017002c45d40319522181a017c32700f6040402d40158c360032005c00b017626543dc892d010e00541c180c2802b002404381a50452215c52b80ad068e04e442080f3055a067c278862c802300241d888f0801b188431480ad16c5002e00481e1001618cc00689950eb6203c0d282290516215c0878a5710820f342cc81ab0b4e0aec2d7856902a6067c25d84d30bce241416d821105ce05cc1e1400f85d2078403d8241064e05ec121819117360d3c101861b0231003623f800c8017002c3f5400d90e60164114400b935a01ec1938191062a07a430d86210c520e0c5b14009801e003400580110012008c00a402d8cb203c4183806b018a1e9439487a902e2299c47381c903ae0524142819900f9008e1838022802b005411281e501a200b423880f1086a0d4407b81c311cd00b6068823f03ca002c40d8b5705fe211416081c3005d005600a83070016008e4a188910649005e5338a6b02b50026008800f001a0bac009800b097a068c13580170012008c062892d08e218c43d287291276031c32c82fd14ce29ac072845705821b3c0f68155087e0b42004c00f001a004c0088017018a0bac0d1826b0c6212f40918009098a00b42388aab0062070c17d81bf007e1c2c5338a6b0376028c137403183ca003c175800b044a00bc07b849706ee2f2c606402d83ca12f4005881b02522d5c0af802f1089005e25e82eb034609ac0058017004624b403582130026162411287a50e52196417e8a6714d6115c09981ed0f62029c246832a804701a4192401784260bac11281e5044608841a2841105f622c4041806f01ea033a006c00f0b12004401489110019005612682130b12002c11281e501a2088c1a280ab10c604ea006c011001e008c0068031001616240148015110600c41074015903622d43d7400d897a00c42c4802900160eac2628009001a0ae400b4009898a0eac0f280a5018216240058009057600541bb813b03b2034c06b80cd14b60b84024854f00bd00364f9802d006606fc00681d906a22762019c70b04b22502016c81b0f5e1cd436c813f037e0d440ec4023801e004400584bd13e61624014802306ca00c400582c68047084c25e8589001608940f2823f044608841a2835105f622c4431813b082610a421788450cb20fd2008c0110016003c0098023005a00cc42687b900ea0422019c9ad06160bac009800b016a03c4049850b035a0a7c0de844d055500b6011800b13e20bca011c00f002200cc011850b00c6086a011c011001e00b4019802300c726b41434023801e0c640d182eb002616240058333037a0aac2dc822d049e189424b84eb004615444b14033805a00440d1800f05d616241128631006626540318287028a06f408b83330cb20e2418782d7024900ce008800f002601b43dc892d012d00b6008800f002600b44ca87b9125a0422016c2130022068c00782eb001618c44ca884d00c6026c04c803310ae117c016800b109a16241128659026501b6008800f079e118410d4011932a1dfc4888995001e004418c806d0a160d8c12a406d8efe01b401887b900162134076882508f201740968953109a1dfc07682c503a2071407d406d801621343bf822b0f72220c10980e9067a002c426877f01da0c6416281c300da28bc250849f10ae1c7c0ff82d5059e0bd2074c589044a141c1c040e78616250c07440118022002c00780e7132a21340b38825063a03b401887b900ba25040e881c512a604b407dca7313d903ce15d815f01ed039e008800f0456039c4ca816701da11e43dc880f0eb618c44a081d1038a) (q (ReplayFast.packedGroup 6 0x1ee400bcb690ec900360f183dd01f1002e004800b0c6e000c23885e70ad2257c0068017003e1cec008806f05a5007e00486370bce0b9c2008b29186a181c04a85c70b6a0a8c359864b147205b458d40178012048c31b85e70ad211c44af8003002e1cec008801305d61ea41d88a4b0c0e13f4187829b1665005e00484710ad2179c2008b73186a181c27e84d7015e005c35b81950afe07b200bc00904f609f405f400d8012002c2f38569001a007c2008b2904ca005a00fc00306ca1dba00bc60704c60b02006c00900160034238842b002e007c5c48235085600e41f6802e803f11c4001876f122200e200bc00d001611c400887450ed2063c01c400d802e0034230805a801b002431b85e70ad2257c1e78017000626543ad88250802181c00687eb0f72086c51182a50055003600680de802f002400580030bce15a400f801704ca26b41228b290efe098c0f9401f8012002c02083cf08e218dc2f3856912be0b9c00f8019165226543bf87b901da017409f838d12a624cc05c835914e6032200fc2e9001a10f200cc003132a2092008c0030fb5002e00486370006006440d87470ff6002c091832514d61d142f3858514ce02bc0158194801700240018019103615bc008800b009e12643ba85e71712100401088450c0e191c14d814b12f6189c214818f006a01b200cc0110016007c00c402380120f1c30a8246803f0024001804f16da0bac00986370ad2179c0ef895f0986007c23d8797080202743a58a230055007e00482ad1039006600480110016000c3d380190986008c5c4801e80470024001880b0ede01a43d4401980120ba400c87970986007e0238647047200a200cc003036a1dba008c0e30032002c00880090006013c5b681c103be26bc01140118032002c00f80090c6e179c17380031872257c3d380270eb620943bf87b90022017458080b9060616641174027801218dc2f380031872257c32683a917922ac401381df103a1d2c2c28bf30b662ca2013c0090c6e179c5e484cd079e000c3d389f1175e0c3c3268ab1009e10843238459020e0474155833903120cf413c8745001218dc2f38bc909ae0b9c61c895f0ede1cec3d4801115ce16cc32540238012000c175804f16da025c4f888250f2e215a00fc01908c20a0200cc0090006002c00987a705d218dc2f38569079e257c006843d002e09142008b29053a0a8c61a85c70b6a28e45b94017904a1dbc3f7873b0179002e3f080090016005c00c8003009a00242f38003187218dc398895f003e02dc039401f89862fd41f581e880331f8400482ef0c6e000c2f38569003e130c3ed80b70fae1cc420082e70031007e00481e5098612fc120832705be064c10580890ab2023200ccb290c0e02542e385b5054628e4325818b1635005e00b80030fb608e43b4401784b6002e029801700161fac004800318721f5c39881a30c9a179c5d78a61079e0c3c0188009080210343d440178016005c00189f1104a1dfc58087b8802f00241e782f10fd602c45d7830f0096024419a400b8fc2003400583cf01be068c07e82ef004e0cdc41f82b502f205fc03380490982022a005c00b001b27c4299400b879e02c43f58009064e090431b85e70ad21cc410b8baf17920c3c26b804b067a09e405985af02ca07aa001c017001a002c3528019002e002c06882990012003400b81ad092a01ac00580030979005e006800b010a005c00982eb003e140411f831907361324011823d05d6045c08f829505b9008e0ce8102803f003400b801f00aa008c02c8945006d016600580c103ca123402c81170c8e0b84314834513c1015600f81a300b200241d986331236179c2b48013024600dc207807d013e002201bc009055a211200fc00b071e10ac261801f006e00242f385690c66257c1738917071a256403f84dd008a16d4070403780120ab4213401f8012002c01b8177010e07940e98345108202041568320802f00340058055002e01c400dc501010a0ac45fb801e802f005c00d8092802f002404985e70ad218cc00b87e108e21cc44af80738f4601be00485e700dd005e00482ef00e601ec0d188f5042a0a6c04985e70ad218cc4af82e70c0e101c39880168127048c0a687e108e2251400486330bce15a44af87310f4601f61d88a2309fa13d4303816f07790156006800b02ee12b42618055047e01f406d830703f203fc0988a4e80fb002c11f80870926130c2568085167212fc15e8307121e0762006c00b001a10b4005807581a22e4425e406b896a002a006c00b001a01ac1184071847e006e00d87e080d7002c006823f1722003e11f8501010a130c5fb82b1075604a41b2869e801b00340078234801b0034007800900d60ab442283650eed01ae00489f300160ab4017c84500721dda006c02f0016191c014800f13e6244400485e700160034010803d801203b42b4803c8043002431b85e70ad2257c3a3802100d501be1d882a10c0d01ae00486370bce0b9c2b48a6b02c2094422482c0801b191c00581e507561314006834500d600e4036c00903ca02140948735057203641c5841880d7191c042815c805f003c017805f92221da2017c9f3005e1f843b4800b0072220c3d1403981da07941d584c5128210d40e1835101ee058c006402f8ed200bc01c87e0807b250413082c2805f01ec00581cb005e) (ReplayFast.packedGroup 5 0xbbc00985690bce06b4319800312be1fac35287db06fe136434d8b170bc2152c28a830f05060cec36d829b034e10ea008c0010036002c23081ad01a200640048003002200763d484690f460bac26d401b8002002c00d84ab0f61006e09180030036118400e801f004200b43d740218026007c230801d064a03c4397401f80121184001804f16da06a200ec4bd0595006e0688995003306bc3f5401180120874157400b8002002c0088307061a2a5c0b34011897a046c00485e708c21dfc01e884c801f0dac18e87748017002c00080d100ad002e00080d1001600fc3dc400b8012042c0688003023626543bf884d06d603b44c38a1f061e01943f540018012002c2b480110632067c00080850a0208fc28b839b099a177c00782eb003211ec2008b1b04ea181a00cc013000624b43d4400f8022002c00080850a02067c18c8517099a000c3d3800f182a0682000c0090022002c001804f0032000400d801d08f6202c004856908f6100461a83050f7205f417f897512862d5401281c5109a1aa45b686e910ae0dfc0508b21063e087c54d401d800620943f7873b03de1ea200dc19f0632018400481a305d600ea000c0090032000c3d3880b0002007c01080290efe1c840f740018012000c3d3880b00320134008800b003a000400d84910efd006e0048569080230d445a80bd0f710006004801d0006202c0cf804f06de00242b48401186a00040768941130a1ee45118953026d00060048569080230d409a881114460dfc000801b109a215c210802b004e24cc1628107038611640f483150a4500ae16081c303d208ba00dc3010035009e004805d01ba0afc1ad81f115ce04bc0fb84a48037002409f8569080230d41e0801a803b0024001880b104a1dbc39d87a9060226141e08abb166e282c1f780eb0da50006000801d090224cc51b818d0219006e004840114462aec59b8027003a0aca00cc0030022004c3d3800b033e085c00c801b001210042b487a7012a30d440589ad05fa24ec3bf82c1141600740e481430d6200bc4ff885700562132017c00908d6049c194402b80121dfc027842106b611f40f6818d12f5006e20082e906320904199818909f9004600580bb047e0044149801a8023002c05d8031001208fc2b481e70022100404a847b0006202c398830705de250c1618b55058203bc0e486b10d521ba4128802b061e0c6c0a880a710ee062c0f6402b8012100423d85010ad200ac3f1837f005e0c7a018c00b0176017c007402f8012100423d8569108621dc13a86088057140404284ed0302145c19d84cd168500a6580801e804f120451b83e4804320945b4876e803f))) (q (q (ReplayFast.packedGroup 3 0x1c0c24d82f8801b0024001804f05da23a2005c009009e1f64176800e800b0004005800d132a24b400485e70c66000c02780d1104a1fac175865900f21a1400284cd011d0036004800b0ae2085c0008003132a059c2f3804d00320a8430185af03ba12d400684b90952005200cc0090006059c1b585710c6603443ad88250036244400c401b801201742f3895f06fe11ac0118b250bc21de461440198cb200240b3800301a2209402e875b06d615c42f386330d0e29844be811b109a03b44c78a7b0e121c3417b86d70c0e10140cb40138012010c022823b0e7500460d8876a8017002400080030036002c008801d0012) (ReplayFast.packedGroup 2 0x3402789df08360bb400b801103de004c3a5400d801e00140008077002a26bc006401580c60022007c033135a000408580050a160144178804b04820c9c18d8083144207aa006c00900061ea418487650c6630e400687b106fe282c3d287290ca6261454580eb03921ad435686db030a19c430a85bb04be)) (q (ReplayFast.packedGroup 1 0x140008003000e059c00480a9001601d4125400b92220052004c001000e059c488800102ea001e00080050a16003c00380090ad2000c00080050016) (ReplayFast.packedGroup 0 0x800500060b9400080d48007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425682 : (runProg 6 (evenMask 217) (s2425682,get4 s2425682 0) p2425682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h29 h32 h56 h58 h60 h64 h93 h94 h96 h110 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2425682 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4088,(R u1 Z5 1),(R u1 Z5 1)⟩,Z947,(R u56 Z2028 56),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R Z270 u5 5),(R u7 Z1145 7),(R u60 Z2243 60),Z3226⟩,⟨Z484,(R u29 (R u26 Z1507 26) 29),(R u110 Z2472 110),Z3670⟩,⟨(R u71 Z748 71),Z1787,(R u60 (R u56 Z2664 56) 60),Z3959⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4108,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z992 u28 28) u148 148),(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨(R u71 Z331 71),(R u56 Z1195 56),(R u110 (R u101 Z2307 101) 110),(R u96 Z3294 96)⟩,⟨Z541,Z1598,(R u121 Z2529 121),Z3895⟩,⟨(R u96 Z794 96),Z1852,(R u37 Z2716 37),Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4130,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1017,(R u110 Z2161 110),(R u121 Z3038 121)⟩,⟨(R u71 Z370 71),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154),(R u110 Z2373 110),Z3385⟩,⟨Z593,(R u37 (R u1 Z1666 1) 37),Z2594,Z3918⟩,⟨Z859,(R u101 Z1889 101),(R u56 Z2766 56),Z4004⟩⟩,⟨⟨⟨Z163,Z4152,Z163,Z163⟩,Z1087,Z2227,(R u121 Z3136 121)⟩,⟨(R u26 Z446 26),Z1390,Z2414,Z3506⟩,⟨(R (R Z678 u46 46) u142 142),Z1734,(R u56 Z2648 56),Z3938⟩,⟨Z894,(R u101 Z1938 101),(R u56 Z2807 56),(R Z4041 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,Z2033,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R Z295 u69 69),(R u71 Z1158 71),Z2254,(R (R Z3234 u64 64) u191 191)⟩,⟨Z500,(R u26 Z1518 26),Z2486,Z3754⟩,⟨Z758,Z1813,Z2676,Z3966⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4114,(R u65 Z62 65),(R u65 Z62 65)⟩,Z997,(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨(R u7 Z339 7),Z1209,(R u110 Z2358 110),Z3317⟩,⟨Z557,(R u96 Z1641 96),Z2560,Z3899⟩,⟨(R u96 Z801 96),Z1860,(R u101 Z2738 101),Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4134,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1022,(R Z2193 u171 171),(R Z3050 u124 124)⟩,⟨(R u1 Z396 1),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u110 Z2377 110),Z3424⟩,⟨Z597,(R u101 (R u65 Z1692 65) 101),(R Z2618 u179 179),Z3922⟩,⟨(R u26 Z869 26),(R u101 Z1896 101),Z2770,Z4008⟩⟩,⟨⟨⟨Z182,Z4160,Z182,Z182⟩,(R Z1102 u150 150),(R u60 Z2231 60),Z3158⟩,⟨Z453,(R u96 Z1425 96),Z2424,Z3632⟩,⟨(R Z699 u94 94),Z1750,(R u60 (R u56 Z2652 56) 60),(R Z3943 u27 27)⟩,⟨Z906,(R u37 (R u7 Z1962 7) 37),(R u56 Z2813 56),(R Z4045 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,(R Z2061 u120 120),(R u57 Z2923 57)⟩,⟨(R u7 Z311 7),(R u71 Z1167 71),Z2262,Z3251⟩,⟨Z523,(R u29 Z1568 29),(R u57 Z2497 57),Z3810⟩,⟨Z773,Z1819,(R (R Z2694 u120 120) u124 124),Z3970⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4118,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1002,(R (R (R Z2140 u46 46) u58 58) u170 170),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z343 7),Z1220,(R u110 Z2365 110),Z3322⟩,⟨(R (R Z572 u28 28) u140 140),(R u96 Z1652 96),(R (R Z2567 u58 58) u178 178),(R Z3905 u27 27)⟩,⟨Z806,Z1867,(R u56 Z2754 56),Z3991⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,(R u29 Z1032 29),Z2218,(R u57 Z3111 57)⟩,⟨(R u65 Z427 65),Z1378,Z2385,Z3446⟩,⟨(R u29 Z605 29),Z1712,Z2639,Z3926⟩,⟨(R u26 Z878 26),(R u101 (R Z1904 u69 69) 101),Z2786,Z4012⟩⟩,⟨⟨Z186,(R Z1124 u94 94),(R u60 Z2235 60),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R u26 Z459 26),(R (R Z1444 u90 90) u124 124),Z2434,Z3641⟩,⟨(R u7 Z720 7),Z1754,(R u60 Z2656 60),Z3949⟩,⟨(R Z915 u90 90),(R u101 (R u71 Z1988 71) 101),Z2850,Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4104,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z971,(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨(R u71 Z320 71),Z1177,(R Z2275 u124 124),Z3261⟩,⟨Z531,(R u96 Z1586 96),(R u121 Z2516 121),Z3825⟩,⟨(R Z783 u32 32),(R Z1842 u164 164),Z2700,Z3974⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4122,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1009,(R u110 Z2148 110),(R u57 Z3011 57)⟩,⟨(R u71 Z365 71),(R u121 Z1276 121),(R u110 Z2369 110),Z3359⟩,⟨Z576,(R u96 (R Z1656 u94 94) 96),(R Z2589 u122 122),Z3914⟩,⟨(R u65 Z840 65),(R u37 Z1875 37),Z2760,Z3997⟩⟩,⟨⟨⟨Z159,Z4146,Z159,Z159⟩,Z1056,Z2222,(R u57 (R u29 Z3118 29) 57)⟩,⟨Z436,Z1385,Z2394,Z3488⟩,⟨Z652,Z1727,Z2644,Z3930⟩,⟨(R u26 Z882 26),(R u101 Z1932 101),Z2798,(R Z4037 u27 27)⟩⟩,⟨⟨Z190,Z1129,(R u60 Z2239 60),(R u110 Z3192 110)⟩,⟨Z473,(R (R u29 (R Z1472 u25 25) 29) u157 157),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3661⟩,⟨(R u71 Z739 71),Z1761,(R u56 Z2660 56),Z3953⟩,⟨Z924,Z2011,(R Z2857 u120 120),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4089,(R u1 Z15 1),(R u1 Z15 1)⟩,Z948,Z2029,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z287,(R u7 Z1146 7),Z2250,Z3231⟩,⟨(R Z487 u90 90),(R u29 Z1508 29),(R u110 Z2473 110),Z3691⟩,⟨(R u71 Z749 71),Z1788,(R u60 (R u56 Z2665 56) 60),Z3960⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4109,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z994 u28 28) u148 148),(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨(R u71 Z332 71),(R u56 Z1198 56),(R u110 (R u101 Z2310 101) 110),(R u96 Z3300 96)⟩,⟨Z546,(R Z1605 u93 93),(R u121 Z2532 121),Z3896⟩,⟨(R u96 Z796 96),Z1854,(R Z2722 u181 181),(R Z3982 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4131,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1018,(R Z2167 u122 122),(R u121 Z3039 121)⟩,⟨Z386,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154),(R u110 Z2374 110),Z3386⟩,⟨Z594,(R u37 (R u1 Z1672 1) 37),Z2606,Z3919⟩,⟨Z864,(R u101 Z1890 101),(R u56 Z2767 56),Z4005⟩⟩,⟨⟨⟨Z178,Z4153,Z178,Z178⟩,Z1089,Z2228,(R u121 Z3137 121)⟩,⟨Z447,Z1391,Z2415,Z3524⟩,⟨(R u110 Z687 110),Z1735,(R u60 Z2649 60),Z3939⟩,⟨Z897,(R u110 (R u101 Z1939 101) 110),(R u56 Z2808 56),(R Z4042 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4093,(R u65 Z22 65),(R u65 Z22 65)⟩,Z956,Z2055,(R u57 Z2919 57)⟩,⟨(R Z296 u69 69),(R u71 Z1161 71),Z2256,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z514 u27 27),(R u26 Z1519 26),Z2488,Z3756⟩,⟨Z762,Z1814,Z2677,Z3967⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4115,(R u65 Z63 65),(R u65 Z63 65)⟩,Z999,Z2117,(R u121 Z2944 121)⟩,⟨(R u7 Z340 7),(R u96 Z1210 96),(R u110 Z2359 110),Z3318⟩,⟨(R (R Z569 u28 28) u140 140),(R u96 Z1642 96),(R (R Z2562 u58 58) u178 178),Z3900⟩,⟨Z802,Z1861,(R u101 Z2740 101),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4135,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,(R Z2194 u171 171),Z3105⟩,⟨(R u65 Z415 65),Z1368,(R u110 Z2379 110),Z3425⟩,⟨Z598,(R u101 (R u65 Z1698 65) 101),(R Z2619 u179 179),Z3923⟩,⟨(R u26 Z873 26),(R u101 Z1898 101),Z2773,Z4009⟩⟩,⟨⟨⟨Z183,Z4161,Z183,Z183⟩,Z1103,Z2232,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u26 Z454 26),(R u96 Z1426 96),Z2427,Z3633⟩,⟨(R u7 Z710 7),Z1751,(R u56 Z2653 56),Z3946⟩,⟨Z909,(R u37 (R u7 Z1971 7) 37),(R u56 Z2815 56),(R Z4048 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4101,(R u65 Z31 65),(R u65 Z31 65)⟩,Z966,Z2064,(R u57 Z2924 57)⟩,⟨(R u7 Z315 7),(R u71 Z1172 71),Z2264,Z3258⟩,⟨Z525,(R u29 Z1569 29),(R u57 Z2499 57),Z3813⟩,⟨Z776,Z1822,(R (R Z2695 u120 120) u124 124),Z3971⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4119,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1003,(R (R Z2141 u58 58) u170 170),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z344 7),(R u96 Z1222 96),(R u110 Z2366 110),Z3325⟩,⟨Z573,(R u96 (R Z1653 u94 94) 96),Z2573,(R Z3906 u27 27)⟩,⟨Z811,Z1868,(R u56 Z2755 56),Z3992⟩⟩,⟨⟨⟨Z155,Z4141,Z155,Z155⟩,(R Z1046 u5 5),Z2219,(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u65 Z428 65),Z1379,Z2388,Z3469⟩,⟨(R u29 Z609 29),Z1723,Z2641,Z3927⟩,⟨(R u26 Z879 26),(R u37 Z1906 37),Z2788,Z4015⟩⟩,⟨⟨Z187,(R Z1126 u94 94),Z2236,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u26 Z460 26),(R (R u29 (R Z1468 u25 25) 29) u157 157),Z2435,Z3644⟩,⟨(R u7 Z722 7),Z1755,Z2657,Z3950⟩,⟨(R Z916 u90 90),(R u101 (R u71 Z1997 71) 101),(R Z2853 u120 120),Z4081⟩⟩⟩,⟨⟨⟨⟨Z35,Z4105,Z35,Z35⟩,Z973,(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨(R u71 Z321 71),Z1182,(R u37 Z2291 37),Z3262⟩,⟨Z535,(R u96 Z1588 96),(R u121 Z2519 121),Z3854⟩,⟨(R u96 Z787 96),(R Z1843 u164 164),(R u37 Z2703 37),Z3975⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4123,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1011,(R u110 Z2150 110),(R u57 Z3013 57)⟩,⟨(R u71 Z366 71),(R u121 Z1277 121),(R u110 Z2370 110),Z3375⟩,⟨Z577,(R u96 Z1657 96),(R Z2591 u122 122),Z3915⟩,⟨(R u65 Z843 65),(R u37 Z1879 37),Z2762,Z3998⟩⟩,⟨⟨⟨Z160,Z4147,Z160,Z160⟩,(R (R Z1075 u69 69) u93 93),Z2223,(R u57 (R u29 Z3123 29) 57)⟩,⟨Z440,Z1386,Z2401,Z3500⟩,⟨Z653,Z1728,Z2645,Z3935⟩,⟨(R u26 Z884 26),(R u110 (R u101 Z1933 101) 110),Z2799,(R Z4038 u27 27)⟩⟩,⟨⟨Z247,(R u7 Z1135 7),(R u60 Z2240 60),(R u110 Z3198 110)⟩,⟨Z477,(R (R u29 (R Z1473 u25 25) 29) u157 157),(R (R Z2460 u64 64) u176 176),Z3663⟩,⟨(R u71 Z740 71),Z1763,(R u60 Z2661 60),Z3954⟩,⟨(R Z938 u27 27),Z2022,(R u56 Z2862 56),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4090,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z950,(R u56 Z2030 56),(R (R u56 Z2882 56) u184 184)⟩,⟨Z289,(R u7 Z1148 7),Z2251,(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z491 u90 90),(R u29 Z1510 29),(R u110 Z2475 110),Z3701⟩,⟨(R u71 Z751 71),Z1791,(R u56 Z2666 56),Z3961⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4112,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z995 u28 28) u148 148),(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u56 Z1201 56),(R u110 (R u101 Z2311 101) 110),(R u96 Z3306 96)⟩,⟨Z547,(R u96 Z1638 96),Z2541,Z3897⟩,⟨(R u96 Z798 96),Z1856,(R u101 Z2729 101),Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4132,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1020,Z2170,(R u121 Z3040 121)⟩,⟨Z387,(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),(R u110 Z2375 110),Z3390⟩,⟨Z595,(R u37 (R u1 Z1677 1) 37),(R Z2615 u179 179),Z3920⟩,⟨(R u26 Z866 26),(R u101 Z1892 101),(R u56 Z2768 56),Z4006⟩⟩,⟨⟨⟨Z179,Z4156,Z179,Z179⟩,Z1091,(R u60 Z2229 60),(R u121 Z3142 121)⟩,⟨(R u26 Z450 26),Z1392,Z2418,Z3545⟩,⟨(R u110 Z693 110),Z1737,Z2650,Z3940⟩,⟨Z902,(R u110 (R u101 Z1940 101) 110),(R u56 Z2810 56),(R Z4043 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R u65 Z23 65),(R u65 Z23 65)⟩,Z958,(R Z2058 u120 120),(R u57 Z2920 57)⟩,⟨(R Z298 u69 69),(R u71 Z1163 71),Z2258,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z519 u27 27),Z1520,(R u57 Z2490 57),Z3757⟩,⟨Z765,Z1817,Z2683,Z3968⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4116,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1000,Z2126,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u7 Z341 7),(R u96 Z1213 96),(R u110 Z2361 110),Z3319⟩,⟨(R (R Z570 u28 28) u140 140),(R u96 Z1650 96),(R (R Z2563 u58 58) u178 178),Z3901⟩,⟨(R u96 Z803 96),Z1865,Z2748,Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4138,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u29 Z1025 29),(R Z2195 u171 171),(R u57 Z3106 57)⟩,⟨(R u65 Z422 65),Z1369,Z2382,Z3427⟩,⟨Z599,(R u101 (R u65 Z1703 65) 101),Z2626,Z3924⟩,⟨(R u26 Z875 26),(R u101 Z1899 101),Z2778,Z4010⟩⟩,⟨⟨⟨Z184,Z4167,Z184,Z184⟩,Z1108,(R u60 Z2233 60),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u26 Z456 26),Z1428,Z2430,Z3635⟩,⟨(R u7 Z713 7),Z1752,(R u56 Z2654 56),Z3947⟩,⟨(R Z911 u90 90),(R u37 (R u7 Z1973 7) 37),Z2832,(R Z4049 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,Z969,(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨(R u7 Z316 7),(R u71 Z1174 71),Z2267,Z3259⟩,⟨Z526,(R u96 Z1584 96),(R u57 Z2503 57),Z3816⟩,⟨(R Z779 u32 32),Z1831,(R (R Z2698 u120 120) u124 124),Z3972⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4120,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1006,(R (R (R Z2143 u46 46) u58 58) u170 170),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z361 71),(R u96 Z1225 96),(R u110 Z2367 110),Z3327⟩,⟨Z574,(R u96 (R Z1654 u94 94) 96),Z2579,Z3912⟩,⟨(R u1 Z814 1),Z1869,(R u56 Z2757 56),Z3993⟩⟩,⟨⟨⟨Z157,Z4142,Z157,Z157⟩,Z1050,Z2220,(R u57 Z3116 57)⟩,⟨(R u65 Z430 65),Z1381,Z2389,Z3472⟩,⟨(R Z621 u5 5),Z1724,Z2642,Z3928⟩,⟨Z880,(R u37 Z1908 37),Z2796,Z4016⟩⟩,⟨⟨Z188,(R Z1127 u94 94),(R u60 Z2237 60),Z3186⟩,⟨Z467,(R (R u29 (R Z1469 u25 25) 29) u157 157),(R (R (R Z2456 u46 46) u64 64) u176 176),Z3645⟩,⟨(R u7 Z723 7),Z1758,(R u60 (R u56 Z2658 56) 60),Z3951⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),(R Z2855 u120 120),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4106,(R u1 Z37 1),(R u1 Z37 1)⟩,Z976,(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨(R u71 Z322 71),(R u56 Z1186 56),(R (R Z2299 u46 46) u173 173),Z3263⟩,⟨Z538,(R u96 Z1589 96),(R u121 Z2523 121),Z3866⟩,⟨(R u96 Z790 96),(R Z1844 u164 164),(R u37 Z2706 37),Z3978⟩⟩,⟨⟨⟨Z87,Z4128,Z87,Z87⟩,Z1012,(R u110 Z2154 110),(R u121 Z3036 121)⟩,⟨(R u71 Z367 71),(R (R Z1282 u90 90) u93 93),(R u110 Z2371 110),Z3382⟩,⟨Z579,(R u96 (R Z1658 u94 94) 96),(R Z2592 u122 122),Z3916⟩,⟨(R u65 Z845 65),(R u37 Z1880 37),(R u56 Z2764 56),(R Z4000 u27 27)⟩⟩,⟨⟨⟨Z161,Z4148,Z161,Z161⟩,Z1076,Z2224,(R u57 (R u29 Z3124 29) 57)⟩,⟨(R u26 Z443 26),Z1388,Z2404,Z3501⟩,⟨(R (R Z675 u46 46) u142 142),Z1729,Z2646,Z3936⟩,⟨Z887,(R u110 (R u101 Z1936 101) 110),(R Z2803 u120 120),(R Z4039 u27 27)⟩⟩,⟨⟨Z264,(R u7 Z1137 7),Z2241,(R (R Z3206 u94 94) u122 122)⟩,⟨Z479,(R u29 (R u26 Z1505 26) 29),(R (R (R Z2461 u46 46) u64 64) u176 176),Z3665⟩,⟨(R u71 Z742 71),Z1765,(R u60 Z2662 60),Z3955⟩,⟨(R Z943 u27 27),(R u56 Z2023 56),(R u56 Z2863 56),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4091,(R u65 Z19 65),(R u65 Z19 65)⟩,Z952,(R u56 Z2031 56),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z290,(R u7 Z1149 7),Z2253,(R (R Z3233 u64 64) u191 191)⟩,⟨Z493,(R u26 Z1517 26),Z2478,Z3703⟩,⟨Z754,Z1799,(R u60 Z2667 60),(R Z3963 u27 27)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4113,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z996 u28 28) u148 148),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨Z334,(R Z1203 u32 32),(R u110 Z2356 110),(R (R Z3311 u120 120) u124 124)⟩,⟨Z548,(R u96 Z1639 96),Z2551,Z3898⟩,⟨(R u96 Z800 96),Z1858,(R u101 Z2734 101),Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4133,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1021,(R Z2191 u171 171),(R u121 Z3041 121)⟩,⟨(R u1 Z392 1),(R (R (R u26 (R Z1313 u25 25) 26) u58 58) u154 154),(R u110 Z2376 110),Z3422⟩,⟨Z596,(R u37 (R u1 Z1678 1) 37),(R Z2616 u179 179),Z3921⟩,⟨Z868,(R u101 Z1895 101),(R u56 Z2769 56),Z4007⟩⟩,⟨⟨⟨Z181,Z4157,Z181,Z181⟩,Z1094,Z2230,(R u121 Z3143 121)⟩,⟨(R u26 Z452 26),Z1393,Z2420,Z3613⟩,⟨(R u110 Z696 110),Z1749,Z2651,Z3941⟩,⟨Z903,Z1958,(R u56 Z2811 56),(R Z4044 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4099,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R Z2060 u120 120),(R u57 Z2921 57)⟩,⟨(R u7 Z306 7),(R u71 Z1165 71),Z2260,Z3245⟩,⟨Z522,Z1553,(R u57 Z2493 57),Z3773⟩,⟨Z771,Z1818,Z2689,Z3969⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4117,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1001,(R (R (R Z2138 u46 46) u58 58) u170 170),Z2999⟩,⟨(R u7 Z342 7),(R u96 Z1219 96),(R u110 Z2362 110),Z3321⟩,⟨(R (R Z571 u28 28) u140 140),(R u96 Z1651 96),(R (R Z2565 u58 58) u178 178),Z3902⟩,⟨(R u96 Z804 96),Z1866,Z2753,Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4139,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u29 Z1028 29),Z2217,(R u57 Z3110 57)⟩,⟨(R u65 Z424 65),Z1375,Z2383,Z3445⟩,⟨(R u29 Z602 29),(R u101 (R u65 Z1704 65) 101),Z2627,Z3925⟩,⟨Z877,(R u101 Z1901 101),Z2784,Z4011⟩⟩,⟨⟨Z185,(R Z1123 u94 94),Z2234,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u26 Z457 26),(R u96 Z1437 96),Z2432,Z3639⟩,⟨(R u7 Z714 7),Z1753,(R u60 Z2655 60),Z3948⟩,⟨(R Z912 u90 90),(R u37 (R u7 Z1974 7) 37),Z2843,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4103,(R u65 Z33 65),(R u65 Z33 65)⟩,Z970,(R u57 Z2070 57),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1175 71),(R Z2270 u124 124),Z3260⟩,⟨Z529,(R u96 Z1585 96),Z2511,Z3823⟩,⟨(R Z782 u32 32),(R Z1839 u164 164),(R (R Z2699 u120 120) u124 124),Z3973⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4121,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1008,(R u110 Z2144 110),(R u57 Z3010 57)⟩,⟨(R u71 Z364 71),(R Z1231 u120 120),(R u110 Z2368 110),Z3328⟩,⟨Z575,(R u96 (R Z1655 u94 94) 96),(R Z2588 u122 122),Z3913⟩,⟨(R u1 Z817 1),(R u37 Z1873 37),Z2758,Z3994⟩⟩,⟨⟨⟨Z158,Z4145,Z158,Z158⟩,Z1053,Z2221,(R u57 Z3117 57)⟩,⟨(R u65 Z431 65),Z1384,Z2392,Z3475⟩,⟨(R (R Z651 u69 69) u93 93),Z1726,Z2643,Z3929⟩,⟨(R u26 Z881 26),(R u37 Z1911 37),Z2797,(R Z4036 u27 27)⟩⟩,⟨⟨Z189,(R Z1128 u94 94),Z2238,(R u110 Z3187 110)⟩,⟨Z470,(R (R u29 (R Z1470 u25 25) 29) u157 157),(R (R (R Z2458 u46 46) u64 64) u176 176),Z3651⟩,⟨(R u71 Z736 71),Z1760,(R u56 Z2659 56),Z3952⟩,⟨Z921,(R u101 (R u71 Z2000 71) 101),(R Z2856 u120 120),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4107,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,Z2086,(R u121 Z2938 121)⟩,⟨(R u71 Z330 71),(R u56 Z1189 56),(R u110 (R u101 Z2304 101) 110),Z3293⟩,⟨Z540,Z1597,(R u121 Z2525 121),Z3868⟩,⟨Z791,Z1847,(R u37 Z2712 37),Z3979⟩⟩,⟨⟨⟨Z88,Z4129,Z88,Z88⟩,Z1014,(R u110 Z2156 110),(R u121 Z3037 121)⟩,⟨(R u71 Z368 71),(R u26 Z1305 26),(R u110 Z2372 110),Z3384⟩,⟨Z581,Z1659,(R Z2593 u122 122),Z3917⟩,⟨(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),(R u56 Z2765 56),Z4003⟩⟩,⟨⟨⟨Z162,Z4151,Z162,Z162⟩,Z1083,(R u60 Z2226 60),(R u121 Z3132 121)⟩,⟨Z444,Z1389,Z2411,Z3505⟩,⟨(R (R Z676 u46 46) u142 142),Z1732,Z2647,Z3937⟩,⟨Z891,(R u101 Z1937 101),Z2806,(R Z4040 u27 27)⟩⟩,⟨⟨Z267,(R u7 Z1139 7),(R u60 Z2242 60),Z3211⟩,⟨Z481,(R u29 (R u26 Z1506 26) 29),(R u110 Z2465 110),Z3668⟩,⟨(R u71 Z745 71),Z1773,Z2663,Z3958⟩,⟨Z945,(R u56 Z2025 56),(R u56 Z2875 56),Z4087⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425682 ok2425682)
