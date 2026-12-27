import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2471845 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125358687682646) (lf 155653) (lf 155653)) (lf 1384489) (lf 123709085524113) (lf 16980598971)) (node (lf 1695903) (lf 16040452263) (lf 123709890863261) (lf 3277079)) (node (lf 32437539397651) (lf 1126004372998078634) (lf 1892455) (lf 1695879)) (node (lf 8264866511433774596240) (lf 1630279) (lf 68726792429613) (lf 139649520484396))) (node (node (lf 4630814725) (lf 32438747504683) (lf 6376054807) (lf 141304224653533)) (node (lf 1204243) (lf 106114751766673) (lf 140202833862875) (lf 3195197)) (node (lf 88521223397517) (lf 11658900734477227884572) (lf 57731273498697) (lf 13892780056)) (node (lf 55528088969251) (lf 1044949476249747592) (lf 8523735143) (lf 12482895930))) (node (node (lf 22541666230281) (lf 59926672416805) (lf 794649) (lf 140204310257855)) (node (lf 1482899) (lf 12550824083) (lf 141302345474209) (lf 3293515)) (node (lf 3468267126628559306774) (lf 140200551866527) (lf 128108608659657) (lf 117658213859356)) (node (lf 125905424130211) (lf 5436448837) (lf 1007715) (lf 16913006716))) (node (node (lf 95118293049477) (lf 1062946280693858444) (lf 68725987057755) (lf 3195139)) (node (lf 5838675991) (lf 106115288703145) (lf 15369789603) (lf 3211631)) (node (lf 53328528777241) (lf 1153027619828400288) (lf 16040943787) (lf 125355600674856)) (node (lf 8412526037914533249156) (lf 647239) (lf 17114783975) (lf 126457259802696)))) (node (node (node (node (lf 1204357) (lf 125359358771296) (lf 1204357) (lf 1204357)) (lf 468396903785332744) (lf 1522266157846519826) (lf 16846250171)) (node (lf 3288473609) (lf 3288719405) (lf 16980353181) (lf 3309861)) (node (lf 102814874558611) (lf 33539064504365) (lf 495453140528185382) (lf 15436144742)) (node (lf 11208532131) (lf 7896134315035445444742) (lf 139104127590605) (lf 109963242962996))) (node (node (lf 11074117765) (lf 10994736874783114616866) (lf 52232641372183) (lf 139105000063196)) (node (lf 1269907) (lf 434227) (lf 140202699612375) (lf 3350935)) (node (lf 10805813389) (lf 8523341883) (lf 7047274537) (lf 126454038577176)) (node (lf 55528357437477) (lf 1486246157188972620) (lf 140203773485287) (lf 125356808634426))) (node (node (lf 110511187370117) (lf 3984766962290204639244) (lf 6241869851) (lf 9445881521099197104318)) (node (lf 12147957893) (lf 4026966066) (lf 9445746397716005126304) (lf 3342673)) (node (lf 14966595743) (lf 106115691389089) (lf 128108541542600) (lf 138548935098396)) (node (lf 99517413531813) (lf 14027432133) (lf 67076786634802) (lf 1695939))) (node (node (lf 647185) (lf 7449485359) (lf 68725718491165) (lf 3285391)) (node (lf 118207768879251) (lf 101716906541208) (lf 1876069) (lf 3187075)) (node (lf 106113677910169) (lf 1859779) (lf 7315742821) (lf 98967589650476)) (node (lf 6912548903) (lf 1695943) (lf 2056315) (lf 14362992726)))) (node (node (node (node (lf 1335431) (lf 126459138850916) (lf 1335431) (lf 1335431)) (lf 101716168319113) (lf 14698602707) (lf 68727732019261)) (node (lf 10805715085) (lf 3288702993) (lf 69825498701915) (lf 3309863)) (node (lf 837756402579759250) (lf 68723570860077) (lf 9076870068535266394278) (lf 92369177608216)) (node (lf 11476983971) (lf 44535120453641) (lf 1135037413930598604) (lf 123157382692916))) (node (node (lf 13221798021) (lf 129205167038635) (lf 1108003719927611542) (lf 69827176546366)) (node (lf 12013723795) (lf 483379) (lf 9371954918371161129118) (lf 3293509)) (node (lf 2214846487) (lf 8523341855) (lf 860261) (lf 94568469331996)) (node (lf 29140078338053) (lf 1925325) (lf 1144045712696787118) (lf 1597632))) (node (node (lf 110512261177481) (lf 130303739125901) (lf 14832853147) (lf 141304359002305)) (node (lf 1286277) (lf 12148170917) (lf 6913040483) (lf 3277149)) (node (lf 12819095703) (lf 106115288670369) (lf 7449960491) (lf 102265856147496)) (node (lf 125906229469349) (lf 15906480325) (lf 2023603) (lf 15436636262))) (node (node (lf 1216014783430770704) (lf 7449600047) (lf 123709890977949) (lf 3326217)) (node (lf 1253401) (lf 4501284810151336230938) (lf 486445941139210276) (lf 11275395112)) (node (lf 106113677893777) (lf 125907840344261) (lf 59930565189677) (lf 109962706092076)) (node (lf 10847144907794660253730) (lf 6510223437) (lf 8389615675) (lf 15302516836)))) (node (node (node (node (lf 873787397950718084) (lf 139653412798566) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 1810629) (lf 563017030879117372)) (node (lf 11879587985) (lf 106114751783085) (lf 69825364451359) (lf 3309867)) (node (lf 51131384569883) (lf 68723570810909) (lf 9076870067985174806694) (lf 12886147096)) (node (lf 8338730055520019054755) (lf 110514274869385) (lf 1135037413527748780) (lf 139650057355316))) (node (node (lf 1630343) (lf 1053937981860438178) (lf 712777) (lf 141304358985951)) (node (lf 12147957907) (lf 12550840499) (lf 123710025212113) (lf 3162443)) (node (lf 6375596059) (lf 140200686117051) (lf 860233) (lf 13087506460)) (node (lf 88253503491431971867082756) (lf 1925315) (lf 60480388137008) (lf 14362869846))) (node (node (lf 24740957921293) (lf 1062946280693907620) (lf 14698569883) (lf 141304291885248)) (node (lf 1237015) (lf 4161159190) (lf 6913024035) (lf 3318163)) (node (lf 1318945) (lf 1153027620231119024) (lf 16846266603) (lf 11274936360)) (node (lf 125905692565637) (lf 15906480269) (lf 1859795) (lf 13893173320))) (node (node (lf 1695889) (lf 11745452199) (lf 15101305037) (lf 3260687)) (node (lf 12416393353) (lf 138001528610971) (lf 1062977070778040484) (lf 1572999)) (node (lf 123705863905425) (lf 15369609413) (lf 8389501005) (lf 123156845821996)) (node (lf 127005338427555) (lf 6510223377) (lf 8255266875) (lf 16913129596))))) (node (node (node (node (node (lf 286739) (lf 126458199326806) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 1008921229322191048) (lf 17114816747)) (node (lf 1695919) (lf 16040583343) (lf 139103322218653) (lf 3326231)) (node (lf 50031738724379) (lf 1126004372998078618) (lf 495453140528414790) (lf 14362402902)) (node (lf 1335331) (lf 56630687899719) (lf 139104127639781) (lf 102266661453876))) (node (node (lf 1122437) (lf 32438613270563) (lf 5839052823) (lf 1153060609606910172)) (node (lf 1812127763) (lf 106114751733905) (lf 123710025195679) (lf 3244349)) (node (lf 121506840682651) (lf 1564735) (lf 57731273498665) (lf 117657945423896)) (node (lf 55528894275619) (lf 647245) (lf 7449927727) (lf 13893058618))) (node (node (lf 40134926082057) (lf 59927477755949) (lf 598041) (lf 9445881521099734106334)) (node (lf 10537345157) (lf 837768498751226002) (lf 1153045214564942032) (lf 3342667)) (node (lf 10805829787) (lf 1144019871287591070) (lf 128108608659625) (lf 123155772080156)) (node (lf 99517413499043) (lf 7315529805) (lf 1007667) (lf 17047224446))) (node (node (lf 112711552966797) (lf 1433647) (lf 68725718605853) (lf 3219847)) (node (lf 5838659603) (lf 106115288703129) (lf 15772475619) (lf 3285391)) (node (lf 53328528777233) (lf 1614019) (lf 16846250155) (lf 126455112319016)) (node (lf 1368103) (lf 778319) (lf 17114783959) (lf 138551887888456)))) (node (node (node (node (lf 1335429) (lf 126458870415456) (lf 1335429) (lf 1335429)) (lf 468400752277372936) (lf 1761491) (lf 16846119099)) (node (lf 5435957257) (lf 3288719401) (lf 139103053652125) (lf 3326245)) (node (lf 120409073885339) (lf 33539064504349) (lf 135805726957799) (lf 16912539772)) (node (lf 11476967587) (lf 8486430125394151096454) (lf 139104127590573) (lf 12080242740))) (node (node (lf 13221601413) (lf 102816082665643) (lf 1108007568553951430) (lf 140754468831452)) (node (lf 1466515) (lf 3959857203) (lf 140202699612319) (lf 3178821)) (node (lf 14832345229) (lf 69823216705583) (lf 7047274569) (lf 138548666662936)) (node (lf 29139809902597) (lf 1695949) (lf 140203773452463) (lf 126456320278586))) (node (node (lf 110512261111941) (lf 97318390292645) (lf 14967087323) (lf 9445881518900173848766)) (node (lf 1253509) (lf 3557179428) (lf 1153045214564843680) (lf 3227987)) (node (lf 10671579287) (lf 141300197744825) (lf 128108541313192) (lf 139648446742556)) (node (lf 95119098552453) (lf 14832771277) (lf 2056439) (lf 14362894422))) (node (node (lf 385055) (lf 4228243499) (lf 12839366271999406604316) (lf 3293443)) (node (lf 118208171548823) (lf 105565532782744) (lf 486445941139456068) (lf 3219847)) (node (lf 123705863954585) (lf 1613893) (lf 8389501035) (lf 102266124582956)) (node (lf 3154436131) (lf 1827023) (lf 8523849851) (lf 15033172047)))) (node (node (node (node (lf 1335443) (lf 138553766936676) (lf 1335443) (lf 1335443)) (lf 128104984289417) (lf 14430134419) (lf 68727664902236)) (node (lf 14026940557) (lf 3288670225) (lf 69825498701911) (lf 3326247)) (node (lf 981871590655615122) (lf 68723570860061) (lf 8781695141208057757862) (lf 94568200896536)) (node (lf 12013854883) (lf 4899528713) (lf 1135037413930598572) (lf 125356405981236))) (node (node (lf 1122439) (lf 102816082649251) (lf 1108007568553853078) (lf 69827176415294)) (node (lf 12013756563) (lf 417827) (lf 9371954918370892693662) (lf 3211591)) (node (lf 4228128799) (lf 11732696719070832476190) (lf 7047258153) (lf 98966515908636)) (node (lf 55528894341157) (lf 1794255) (lf 1144045712428351662) (lf 13423345736))) (node (node (lf 110512261243017) (lf 130304007577765) (lf 14967070931) (lf 141304358772929)) (node (lf 1482909) (lf 12416622757) (lf 7181475939) (lf 3211615)) (node (lf 14966579351) (lf 141300197695665) (lf 4501501009324950700074) (lf 12886278184)) (node (lf 125905424130181) (lf 13758931085) (lf 2056419) (lf 16913031292))) (node (node (lf 1187975) (lf 11879702699) (lf 16980353243) (lf 3162383)) (node (lf 17593863946248) (lf 4501275802401721630746) (lf 130307766132933) (lf 11543830572)) (node (lf 123705863938193) (lf 15369576645) (lf 8389501029) (lf 11543371820)) (node (lf 96218610196643) (lf 5436448785) (lf 8523833451) (lf 15435874383)))) (node (node (node (node (lf 1089541) (lf 139654889193596) (lf 1089541) (lf 1089541)) (lf 8560118009301034123400) (lf 14765670596) (lf 68726725247036)) (node (lf 14027071633) (lf 106114751783081) (lf 69825364418591) (lf 3326251)) (node (lf 414364153214640154) (lf 68723570745373) (lf 1908841) (lf 13087473688)) (node (lf 1351717) (lf 1044949476249747652) (lf 1957999) (lf 12886425658))) (node (node (lf 1122313) (lf 1053944579064422562) (lf 5839069209) (lf 141304358953183)) (node (lf 1253523) (lf 12148170915) (lf 141302345490653) (lf 3195211)) (node (lf 4228112407) (lf 140200686117039) (lf 860201) (lf 109961632350236)) (node (lf 88255274414894044026257412) (lf 1925339) (lf 495455339618631728) (lf 15033958496))) (node (node (lf 24740957888517) (lf 8707655931444491223180) (lf 16846119067) (lf 141304291655872)) (node (lf 17044108140563) (lf 3355754518) (lf 13060772241828668530722) (lf 3342687)) (node (lf 18144022470681) (lf 1153027620231119008) (lf 15906726059) (lf 13892911144)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 1859763) (lf 117661166649416))) (node (node (lf 1302663) (lf 12819226795) (lf 16980386013) (lf 3293455)) (node (lf 828750302635278472) (lf 102816351084699) (lf 1044961022799544484) (lf 1597575)) (node (lf 123708011454617) (lf 13758931077) (lf 8389500973) (lf 125355869110316)) (node (lf 783718705347707014) (lf 101553310987325458780586000) (lf 17114833147) (lf 17046683727))))) (node (node (node (node (node (lf 141839281831940) (lf 138552827412566) (lf 141839281831940) (lf 141839281831940)) (lf 26940786647049) (lf 941365585509941392) (lf 17114816731)) (node (lf 927837191354318982) (lf 8781505959783715651750) (lf 16980353229) (lf 3195163)) (node (lf 10404368998033204142098) (lf 1126004372998013082) (lf 495453140528414758) (lf 15033491552)) (node (lf 6644080675) (lf 1468220762757857351) (lf 130307900350637) (lf 12886376500))) (node (node (lf 11074084997) (lf 58827831877675) (lf 52232641470487) (lf 140754468946156)) (node (lf 369322658980085779) (lf 797232803100295312) (lf 140202833862871) (lf 3277117)) (node (lf 10537361549) (lf 4228341807) (lf 860263) (lf 123155503644696)) (node (lf 29140078370853) (lf 745551) (lf 8523735087) (lf 117660227125306))) (node (node (lf 9740205143287027277828) (lf 59927477723173) (lf 1794139) (lf 9445881521099734106302)) (node (lf 12147990681) (lf 1482805) (lf 1013431976714698912) (lf 3211601)) (node (lf 10805829783) (lf 1144019321196232862) (lf 128108608430249) (lf 125354795368476)) (node (lf 125905692565667) (lf 6241755205) (lf 811091) (lf 13423370312))) (node (node (lf 918820095555379332) (lf 3288719399) (lf 68725987057741) (lf 3227907)) (node (lf 5838725143) (lf 101716973658265) (lf 15504007331) (lf 3309935)) (node (lf 106113677910173) (lf 1630403) (lf 9224444023324234498218) (lf 138549740404776)) (node (lf 2751782947) (lf 909391) (lf 16577781975) (lf 139651399532616)))) (node (node (node (node (lf 1597573) (lf 138553498501216) (lf 1597573) (lf 1597573)) (lf 468400752277356552) (lf 1794259) (lf 9372081034554964132026)) (node (lf 5436219409) (lf 26941055115281) (lf 9298167940976811278492) (lf 3211559)) (node (lf 102815008776339) (lf 68723570860085) (lf 128108608413863) (lf 17046757502)) (node (lf 12013838499) (lf 8486466157489704943750) (lf 130307497500845) (lf 13893009460))) (node (node (lf 1351813) (lf 102815948431523) (lf 999917328870719638) (lf 2089087)) (node (lf 1728659) (lf 3557187619) (lf 140202699579551) (lf 3195205)) (node (lf 990879889489084556) (lf 69823216705567) (lf 7047274537) (lf 139648178307096)) (node (lf 55528894308389) (lf 1679555) (lf 1144045712696983758) (lf 138550948364346))) (node (node (lf 92919001391241) (lf 97318390292621) (lf 14832853203) (lf 9408965512754617893054)) (node (lf 1482905) (lf 32988906012708) (lf 1153045214430625952) (lf 3277139)) (node (lf 12819095707) (lf 141300197744817) (lf 128108407095464) (lf 94569274638376)) (node (lf 125905692598437) (lf 15906513101) (lf 2023651) (lf 15033983072))) (node (node (lf 647199) (lf 4228243495) (lf 15101305051) (lf 3326211)) (node (lf 711652314142883974) (lf 1531963) (lf 486445941139456036) (lf 10201653272)) (node (lf 123708011454623) (lf 1459208065542299652) (lf 7315742765) (lf 12886310956)) (node (lf 6912532515) (lf 1958095) (lf 8389615723) (lf 15034081376)))) (node (node (node (node (lf 1597587) (lf 139653278580836) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 14698569875) (lf 68727664902204)) (node (lf 10805715081) (lf 11215841098488869093392) (lf 69825498701855) (lf 3195179)) (node (lf 981886983952621714) (lf 33538661785629) (lf 9076843046387410583718) (lf 98966247473176)) (node (lf 15235080355) (lf 44535120437257) (lf 1067481769849749676) (lf 126455917625396))) (node (node (lf 1237127) (lf 129205167055019) (lf 9076798001593970114710) (lf 69826371108926)) (node (lf 14161240211) (lf 417811) (lf 1843297) (lf 3227975)) (node (lf 6375612447) (lf 106115691405487) (lf 7047258185) (lf 102265050841116)) (node (lf 55528357404677) (lf 1925327) (lf 7449976881) (lf 1572943))) (node (node (lf 6198790635083801870468) (lf 130303739076749) (lf 16846151899) (lf 141304224555201)) (node (lf 1482885) (lf 101167217918116) (lf 6778806307) (lf 3244383)) (node (lf 14966841503) (lf 141300197630113) (lf 16040960235) (lf 13087604776)) (node (lf 99517413499013) (lf 15906611405) (lf 2056403) (lf 17047249022))) (node (node (lf 1302673) (lf 12819243183) (lf 14832853149) (lf 3211535)) (node (lf 10805780631) (lf 4501284809600976371738) (lf 130307497435301) (lf 12080701492)) (node (lf 123708011454621) (lf 13490495621) (lf 7315693645) (lf 13892943916)) (node (lf 127004935774371) (lf 6510223433) (lf 8523833435) (lf 15436734566)))) (node (node (node (lf 2483101701) (lf 8560118009301034107016) (lf 1761367) (lf 141304224768237)) (node (lf 14027202705) (lf 106114751766697) (lf 105784551419033653416149022) (lf 3178801)) (node (lf 414364153214640140) (lf 11658617006051033448476) (lf 7047274597) (lf 109961363914776)) (node (lf 24741763391523) (lf 936859236700815496) (lf 7449960551) (lf 13087752250))) (node (node (lf 22541129293829) (lf 1417261) (lf 712729) (lf 141304358756543)) (node (lf 12147990675) (lf 12148170899) (lf 123710025212065) (lf 3244363)) (node (lf 6375596055) (lf 140200686117023) (lf 7047028777) (lf 10469629980)) (node (lf 95119098552483) (lf 1053962173398220994) (lf 60480119504944) (lf 15302393956))) (node (node (lf 95117487743109) (lf 1062946280693907596) (lf 9224371956933029675162) (lf 3162371)) (node (lf 1677910035) (lf 4161060886) (lf 15504023779) (lf 3342691)) (node (lf 53328528793625) (lf 1153027620231053472) (lf 16040943843) (lf 117659019165736)) (node (lf 6641602578041397330052) (lf 1695823) (lf 1728691) (lf 123158724870216))) (node (node (lf 1433735) (lf 16040452267) (lf 15101304989) (lf 3326223)) (node (lf 1269787) (lf 138001260044443) (lf 1062975421309026468) (lf 13422878792)) (node (lf 123708011454609) (lf 15369543813) (lf 7315497005) (lf 126455380754476)) (node (lf 1035923583082487942) (lf 123709085556937) (lf 16980599019) (lf 17047347326))))) (node (node (node (node (node (lf 1106053) (lf 139652339056726) (lf 1106053) (lf 1106053)) (lf 468400752277372964) (lf 1008921229322190992) (lf 17114816699)) (node (lf 1187857) (lf 1450033) (lf 14832738461) (lf 3227941)) (node (lf 102815008792731) (lf 1126002723126591642) (lf 468430992672604198) (lf 15301927012)) (node (lf 2886000675) (lf 127008023060679) (lf 139104127639725) (lf 13087703092))) (node (node (lf 1155205) (lf 10994520702001000833058) (lf 47834326425623) (lf 140754468946140)) (node (lf 1237139) (lf 1466419) (lf 140202833862815) (lf 3277119)) (node (lf 14832345243) (lf 4228341791) (lf 7047274569) (lf 125354526933016)) (node (lf 24741763391493) (lf 876623) (lf 110621361574202983892762670) (lf 123157785346106))) (node (node (lf 92919001325701) (lf 3984766962290204688420) (lf 6376104027) (lf 9445881521099733975230)) (node (lf 1286297) (lf 32988906012708) (lf 1153045214564941984) (lf 3244369)) (node (lf 12819112095) (lf 106115691389105) (lf 128108474212521) (lf 126454307012636)) (node (lf 125906229436579) (lf 7315628109) (lf 811059) (lf 1597519))) (node (node (lf 918828892453707908) (lf 4228259887) (lf 68725987057693) (lf 3252619)) (node (lf 10256777031044749778962) (lf 106115288604825) (lf 15772442787) (lf 3252619)) (node (lf 123705863954589) (lf 1728707) (lf 1941613) (lf 139649252048936)) (node (lf 3154452519) (lf 1712335) (lf 139654554501334) (lf 14362001487)))) (node (node (node (node (lf 1204359) (lf 139653010145376) (lf 1204359) (lf 1204359)) (lf 128104984289447) (lf 1728659) (lf 2072701)) (node (lf 9731940489) (lf 3288703017) (lf 1826911) (lf 3227943)) (node (lf 120409073868947) (lf 33539064438813) (lf 9076870068535266394310) (lf 85772107743256)) (node (lf 15235063971) (lf 1646665) (lf 139104127393965) (lf 117659824472116))) (node (node (lf 1613957) (lf 129204227498147) (lf 1108007568553951382) (lf 69827176546398)) (node (lf 10403111059) (lf 3557187603) (lf 8265145767599913156766) (lf 3227973)) (node (lf 1302559) (lf 8523341871) (lf 57731273269289) (lf 92369446043676)) (node (lf 55528088969221) (lf 1794253) (lf 1076488969238724782) (lf 139650460008506))) (node (node (lf 110511187435657) (lf 130303739125925) (lf 16846135515) (lf 141304359002337)) (node (lf 12147990661) (lf 4026966052) (lf 1859683) (lf 3342675)) (node (lf 14966579355) (lf 141300197744801) (lf 1925227) (lf 98967321215016)) (node (lf 99517145063557) (lf 14832738501) (lf 2023635) (lf 15302418532))) (node (node (lf 647215) (lf 7449468967) (lf 139103322218715) (lf 3350935)) (node (lf 963857191810515078) (lf 4501284810151336230954) (lf 468429893160960036) (lf 10470088732)) (node (lf 106113677893785) (lf 13758963909) (lf 68726792478821) (lf 13087637548)) (node (lf 6912598055) (lf 1712209) (lf 8389615707) (lf 15301640271)))) (node (node (node (node (lf 1597603) (lf 138553901154406) (lf 1597603) (lf 1597603)) (lf 8560118009301034123428) (lf 1728709) (lf 68727664771132)) (node (lf 14026940553) (lf 97318524526761) (lf 69825364451415) (lf 3260715)) (node (lf 1286173) (lf 68723570810925) (lf 9076870068535266164902) (lf 102264782405656)) (node (lf 15235113123) (lf 114912455614661) (lf 1135037413930401964) (lf 138550545711156))) (node (node (lf 1368199) (lf 129205167022243) (lf 794711) (lf 572024230268092478)) (node (lf 10537345171) (lf 3959840803) (lf 436900847076114464) (lf 3342663)) (node (lf 2080595991) (lf 106115691405471) (lf 7047258153) (lf 12886179868)) (node (lf 55528894275589) (lf 1794243) (lf 60480388137040) (lf 1695936))) (node (node (lf 7379382255801213173892) (lf 792728653582860428) (lf 14967070875) (lf 141304291885280)) (node (lf 810733705035399300) (lf 4161159206) (lf 7181492323) (lf 3277151)) (node (lf 8191210140627843104918) (lf 869299194036617376) (lf 15906726115) (lf 109962437656616)) (node (lf 125906229502117) (lf 14832738445) (lf 2056371) (lf 13422420040))) (node (node (lf 1433745) (lf 16040468655) (lf 139103053766813) (lf 3244303)) (node (lf 10805780617) (lf 105015911211163) (lf 1062977070778040516) (lf 12483354682)) (node (lf 106113677861009) (lf 125907571875973) (lf 7315693613) (lf 117659287601196)) (node (lf 127005338443943) (lf 5436416017) (lf 8523833403) (lf 16912449615)))) (node (node (node (lf 4630585349) (lf 1400875) (lf 6376054867) (lf 139105067180253)) (node (lf 7674638256168252833928) (lf 97318390276241) (lf 123710025195735) (lf 3326257)) (node (lf 10805813403) (lf 11658900734477227950124) (lf 7047274597) (lf 10201194520)) (node (lf 29139809902627) (lf 1044945627757707400) (lf 8523735147) (lf 109963645616186))) (node (node (lf 22541666164741) (lf 33538393350181) (lf 794697) (lf 140204578693311)) (node (lf 1286291) (lf 12550824099) (lf 141302345490641) (lf 3260747)) (node (lf 6375858207) (lf 140200551866543) (lf 7047028777) (lf 13892812828)) (node (lf 99517145063587) (lf 1679437) (lf 59380607877168) (lf 15436611686))) (node (node (lf 95118293082253) (lf 1062944631225090188) (lf 1810525) (lf 3187075)) (node (lf 2080579607) (lf 34088216215574) (lf 15772459235) (lf 3162479)) (node (lf 18143888220177) (lf 9445602264933327044768) (lf 16846282987) (lf 123156577386536)) (node (lf 8412490009117514285188) (lf 663631) (lf 1126035161941164210) (lf 125357748158536))) (node (node (lf 1433759) (lf 12819226791) (lf 139103322218701) (lf 3211543)) (node (lf 32437673631771) (lf 855786745484361882) (lf 1062977070777794724) (lf 1105999)) (node (lf 7084274890716363292816) (lf 8412634141899923931268) (lf 68726792429645) (lf 138550008840236)) (node (lf 1035923583015338118) (lf 123709085556881) (lf 16980599003) (lf 123159664394326))))))
set_option maxRecDepth 524288 in
private def p2471845 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8bc12c49b983c626de15482d6936b12d432b4889813222224d9c4e1033126c62e384ec935f13b44d6c5c7059526ae11683009353182418049a7891e10aa227c44f0896191a4aac31912a91bde3d186f6934b117c49d49a38c1208c418049a18bd6184a4cfc5730c2526763988999863220c20cac6090aaa156c4cc8644832706540c985de93370c6418687349333174418046638cc601c24cbc4e109f926562cd85b6932713742f2851890b3179442c499180ee01d41a2498f92221e924c6c5a90c89262e329897893130c8c16c498787d60f9c265498586320b22219c1e90b421422216c42d0b9e10ca4c1c31912c126062f2838708651b8e2a084f68d4f0a2c149833386661a9c03846798dc619e2182c2e906ad0bfe18285d705fd25fe2b3861292fb06b43bd497b855223fa4bcc33906b925de173836092eb247c3de497381d210ba4b8c1cd09ba13ea226c44d089610aa428c59b10a122161ad836102a222124b7c3ed07d61d6c3fa8649064623fa4b6c1b3034a1d824b5c2a9108925a60d288f492cf0a8c442496388be258a325c04d013d192632585cb0c91083e107835692c70c5c4b1496587ea16fa4b1c57b0c3525862f586168def1bdc042495f81b2123c217495d8ac208e24adc1bd045a095a4acc22d0331255e0cd888e92ab232c16449538bd618ca32ec6e90cba0012357c6e70d5d254613285b8929f014c10d494d853a0d624a5c3d700c925262f8894788ce185a361c6c3075125160d685330419250e2b3862892830aa416d493f8b9e106a49ec47308b924ee186889a9273176428c493780a60e7a47ac2a911e924d606f80dd0ccd247e0d6888e92330c3441d491181c20b62474c3830a0d236e150829901091a7614a869d00e122c645880cd0e5a17ec46d48b18bf61e642fd87fd0faa214c40a86010f5e0aac417861d116223a4185874b0f86247c16548e98bf6180441d87ae90a720bc30e85fb0ffa1f5445886010f5e1c342e9837909fa214c3cc82ab123223a44884919855602fc48c48538182214a46dc44311b61f9233ac67500e124ce220872c92630e0c497c4d10a0521f60668798905f17ec3fe85fd0faa20bc45885d510fa24b61e8841a92570a941ae4929829e0452493c58f1215248628f8920924b0f341e5862a912b074444a46bd8d7a0ea2491c4d109d52486268857709d9247e0cd81b3035a1e043b38063053a098248ec19b0595246e2a184f892331d2c48bc30b0591245610f82f29227163c31548db8bf61f543fe88b10bfa175446d49118f02243e18482c8921b0de427e46d1834e083235fc6d10cd30ea433486be9217018c130432583ce0c9416b49098baa2362483c37709f5240e1848902920b08c412f49038556211246fc4dd0a86237a480c4dd0bca0e1c2a0851491ff07a416b48fd8a86085a47dc4ed0b82185247cc52303d2081a47bc30105fe182c0a5811291eb0c5c16348f3815223c6228811291df0ae416a46a78cf21b8c35348ed8ae61852475c14901320212474c1d9038a0062473c3790835239626e83730a8213ea471c1d306fa13ea470c40d0835237e0e084f891bb137c27b404980920dd41cf48db905e23661b7841a8d73026413b80848cbf197c35c83a891af134427648d587f216fa469c5eb0c2923462fb82ee919f170c31948b9853a22e2466c32905b1225e0bd88969197170c30b48c986e613da463c5a10b6d231615582ca9187174c314485f8ca2217a460c4e109f11aee35d83a8917f0cfc1a08084917b12942f1864691770ca43e148b9837a085245bc22d060d0b3618582cc91170cd444548b5892618ca455c14306060c1c0a388aa91670a5c04248b18bfa17fc1de48af86760cf404248ad845a0962455c27b010922a620585e30861229e26e84f6914b162c27c48a383860b52450c3d1079e188a44fc3870bca10c244ec5eb0b02185244dc5f10c2d22662e58302912f19541b0489585c20b52449c37309f5224600c836306ca0e7a447c2a90595223612b825907b20192445c3370109222613a81470109221e233831b0b02186a442c29b0109220e0df82d491030ce4181487f85760b5243ec6250c5617f4417487189c221c2342c67f0dd61a1243dc5770a6213c243cc0cd0f091a5611486950d1921de2c586248d2b1bac34a487583921dea439c2e505ce1e12438c0bb00311e763ce86f7003121be32787ba8d2f1b8c34b486d82f603ea435c2e305ca1d4a434c14f0225219e194863290cb01c41d4867510c71bac35d48618912189a42fc5fb0c492176205843090b718042ef485989ba150c2884857829602bc07648558b4216e2429c1c703b60062428c48f0c5d213e205842e909b1224314484b887a1f6a424c40b0855211e28285c705b519f622f86128cdf01c4337867c908b06941634843862e21060d982c6907f06440ff483d82da05f4042483b85560b2241cc26104ba062c11d483785c20d6220ac4150bbd20d6004801303bd20ce08e811b00b6040407f8667800a01c433086eb0ce9199600286670cc920c615482c8905f11cc24283bc905b036416c482b800a0ea433286e70d7920a623d8622904f17c430a469d8ce61ba434e42f785ee0972412c18b04720ee61dc80188cc719d4331866103ca0012411c1ef0b461412410c43708821c8a40fc3730835207629885251021) (q (ReplayFast.packedGroup 6 0x28fc2cf828b044e154a53fc30d0f0929f614385b88d7f167c318446b8d7e11aa53dc743017a033c00c4a798af2184a53bc32905ad29d61ef83e50b6d068626a81a094e71fbc43246d1865218c20cec19d0cca00fe01f86d0833b06740f2820693ff0b5c4ff82d894e30ac416c4a6f81be0ac419382d894db1fe400b800d002a1c6a535c82f0c4d28262ff85fd0e4200345044a698bfa17fc39c4a67850e0d72342c6850ed929963b4858f0b0e285a531c2e906c12986147876c94bf0cc4197867494bb06b44d741a1834213b2504c7210bfa17fc5044a218b7e28841fc8674803b081c00e820a90df21bc3288655101d21be43787c294b70f7c1f285bc94b30d9c1b485de94af1fec32887b494ab19843464a258bca15045124a538b1618a2528c7850caa1e4209ac133026a18ca527c3e507c618ba371c5f7092a1b8a510c5bf0b720fc4510432b8bee0cac526c5a50c61230e46184fc948f1d6c5234a4b8b361442524c5750d79291e0068017002a1b62522c48f148716843174a418ad2134c2764a3f8b3e15a42dc46e3865a18ca1b8c3710dc528f62948854947703f4247845c947313b410384cf03c6144251bc5fd0b0618a239cc7b70e7128d628c87f494070034501497d834a25f2519c1a5143528c62c48583142f1e3450b4a2f835213b2516c5550b5d22d62fb88b4945717dc4de4a2983ae0b52513c50f0a2a0a042d84a25870e1374480850f050216c40fd8555031213e2511c28f0aee2592510c59f0d75096e049825a940b00345024a1f87de16fa50ec491092a219250dc0430a7a083249cc9390869286601f8208814b0374052428d851a01641244105801a041250bc017002a00343774739802e005400686f28d0b189c2ff862b0b1e161c3db8685002e1ce250ac1e705ad281e3d18a0694270aec38d4a078d0a281a508c3f110c9283e216842f00721044209801706cd283624783810859282e002869904511a16313862b0bfa17fc2c7800c820b005400b86ce8147028c082868501cd282600b80150dd9281e313862b0bfa17fc2c78a05802e00543ce4a03802e005437349ff83ce27fa500c6d70939199e110866693ff079449a49fd851e16fa4fdc56709d927e603a82a493ef052c05780ee81f3086407c821693eb16a4271856493e70a74173835693e30df4018859104c127be11689a9002d27b616089a3002927ae3f684410e4127864f087ec93d31bb421e86ea93cf006422086ec93cb20843ff843d0e49278e305845c93c310dc3f449df8e5a277622187e490972774425871c93bb10e4221872293b724f439284430fb924f622088ab887e1c7244cc42d085e17941c5488189be177a41fc2c1057e0eda156c2ad055e19923c3c60b0f0e0c0a3eac60706011f4e30388808fa30a6415087c88f9f174444c47cd89aa17223e5c5730ec11f264458085020e0bfa3d8c61b0c2a118c23485ed0d791146228860b0f621f1e15f83068f8b0aa416c47b18c160edc3c382c1060d144e28985cd0a2d1e1e08783b68edf08ac11686cb01091d5601580648e730054379470580f622aa00cc70500311c6e385876e8ddb1bb438d46f38df21d52377c6f50e711bae38186ea8dd31c2437446e78dde1b9a36fc7070dbd1b7638686dc8db31bc436c46cf8de61b3a366c6fd0d991bfe2ff893c877b1c041de46a98dfe1aa21b2c03906c91bee01b883e871b0fa41c6438987d20e221c5c3e907151b2e38086ca870b0f841c243bd8df60ef200bc0170779003600683bc802b00541de40198f9a00623b7c7d300311c6e38d80188eab1ec400c47398f0e0062375c7cb00311ba63e880188dcf1ce400c46df8f9e006236ec7d500311b663aa80188d9f1dbc00c46cd8f8a0062365c7c900311aa63e38018876f0edc00c436586ca00621b3c36700310eb61d6801886c70d8c00c436986d20062336c6a90cd91a7e354869e8d371aa434d46938d521a4a345c6a90d151a0e35486828ce31aa433843a98db20ea2038c6d900e1001636c80048d631b6435844098dce1022347c6e70d1d1a1e37386868d6b1b9c35a46bb8dd61aea330c6eb0cc11ab637586ac8d431bac35046738dd219ca360c6e90dbd136e36e84da88131b2c204467b8d9e102233bc6cd08110ea636083a880e319ec03846738ce601c2335c67700e1001633580048cdb19b40024833861e20ca442c035110922ae04088aa90e30da4438493d881a24f2482c5871209276628f88d6919b0ac446645a787ca169a24ec3e309390fee1ef83fa8d730fb435c48eb87d623aa451c2bb11450156019805480af00cc02b440587ce1012203c3e7080d100e1f3840281df00d407740ed806a03b241fc279107d07f601b81fc8b5f0fb42d741fb806e07ea0ffc03703fd12c61f584b086ff0d8c1bf45ad87da16b22d8c3ed0b6116ce1f685b2895f0fac25744b387d612ca1c6c36507190e261b2838887170d941c5495d84fa2572458c5fb116123ce09388f290af00d442b49bf87d60f9c4df49d78b422756268850493a710d43f449d192321cd24e7c5e5070e143a49bc387126d27360f18957042919e633c8070939726643a149c9855e0ab40d58664938f038416d49c58b9a13f2431c49d0752218c36946618cc200124e1c9190e2d2706046869c937f13143f649bd8b4218c24ddc5b70b7e167c1498864845f) (ReplayFast.packedGroup 6 0x9542b24b89829a02125c3c011001622dc30084890c522e162c78587002d2e0e2c68016970326f43ca4b7f96fe14cc294881096ff1d8428e876296fb15cc2784b7b8e321ecc50d875296f30dbc243841a96ef18941ea862696eb162c2ff8628916f042c305883f116d2dce1888614943f0dac50f83da8fab0ce43ea4b71866a0bfa5b7c31111d92db6152835696d708dc3e34235866a08d418047c78c121f1a5b4c22b04ad2d9e305810b060526a62ad89a896cb117c4d04973882625ca0cfc1ab033e19925b1c1c303aa1c6a4acc2bf09ca06f44ac4b6188162b3a525c1e314952d7e08589e293e320bc239862286f70dec4f8444f8c0a113a087c00f021d2a3e2738a8e966f181c3018605140916661f483ed0a25164e2c983b10b3128fe5278a3e937729d44dd4a238bca2cda101c529040514f629e8a2293e300ac4f8444f8776113a56cc3e515b128461ef8a10952f0f8c54b4b458bb22d1246bc52911ad2d763fd886496b71cf443249ef857e27ba4a4c313129124c628e893096b30aac48b422f8b0a08ba087c60b021d2a3e15f8a8e86e313741b8470580ea1c124fac60313e904163ba8104940b1e8c502450d806e143258cc60916312b9e15c8ae68eab0f4c3aa438d80720e321c5c039071508be0e2822e80bb1ff4006805c96af08c41834097812e0152594c5870c49093e03a804d024703bc07d405d8ffa005c00a86dc804b01740048031004a092c1278303013e0f6c09181128f0f0cd4183818b0471043e08782c1002600241dd878716520c1a5aac5cd09f12d4e2c58260952f124c2488a9696a319f440f4b4f890a285a5a6c54709ed23761b9854711b92d2e06880bf0ddd2d261be84fd1186137c239848500192d1e2c18624871300e41c44b45883600bc05383689687177421548e989ca07d428845218a4213444744b2f8bd618ba2a9c745019e2cba112c59d044a154a5a0c5770366276259fc1bf039e0d9a59ec1cb04392cee59d879706121dfa59dc30d06221da259cc57b11a52cde1c389cf10a210aa59ac5a115192cce2f589bc96631bac441c2bb11052cbe36f80bd0e892cb61948a2a9657106c0608362965309ec11c4b278ab608e2592c57313b12c8e52f8675092a18ca590c57313412c7e1f683eb0c851436286838a83c3002400981e0963b0c643e04b1b8bd6251a501c73f1405145e2f28545070e145a58cc6010c1629b258bc7af06261d2a13fc27b04fe066258ac58b10bd2c4e0e3887e96230c3c1784b0b802e2c2a587c015001a035a586c2a9058d2c2e00a800d077a0b0c52c4aa38b020c5c4d8c1b30a6226c2156c2ad0f4e2a8c2208716960f078c10a4aa3855a1e9c5518b01887e1e7a551c79b160e1eb44188aa31616188458082e7062a1dac14e805312ae096410a821d0a8a1bea585cb070f5a1e6c4188aa30a620aa458082e7062a1dac14e84e90f460b2c0cd8b0b161a18a42c78587140a103420d80cb01760dac1bf879d09d6014c268821503ea1eaa586c7a30baa17fc2fe861d140a2c241304b0b83361e8c2b3862904c217542ff85fd140a2c261e9841a960f0ab43d38afb88ce2b9618c85730c352b8e233895495bf17ac47642cf8bc22bea156c7a1059e1eb418c8aff036e0ab416448cb88c62b8a156c3190b86232c156861508c611a456f4a078b861852167c79b0caa11ec5518a0715ca0b3a582c315160706cc167489785ce0a7444b4b01923e1d4257fc319059d13be20d836b135a13ba551c31515461daa32ec65d0d560db257ec31911a52bee2d5833b0c892be60d1866495ef06b42784af582e2059404240898112022c2df4ab382de25da227c44b089e2acc3214af391fe07a42e3850495e31dac2c087a895df0aa4488405780ee015a576c49b12a5198e0f3866295d7054c0764ae981b20e042184151894a10ac21685d5082603b40a8864695cf0aec15e879c95cb06cc3b54ae38bde185a570c5c109d526c64d882c691af15cc0d688d695a72b4c2754adf8ade1af256ec533035a081a56dc56b0bda185256cc5a50b3e21924e4c2cf13920b2256bc3f50a4e231a497c51d0b4224ba4ebc51d13ad24c62d0893095ab117c30b4ad38b82184a568c36b09d52b3e218842b02a62b3605380ec959726f42e085029593137c0f04ac781921e721c1c3830a112b160e482d4958317cc5604a498ad22922561c40b083528762d089bd0c6a17cc50e4ac18bea219255fc0d908592af62fa862e94230fe45084abb8706140a55cc3f50a7a16f255bc5ff08e6189a55aca070ed52ace19d85ae95630a8c1b04aaf8bfa1892556c28f14352aae06080d50f392a8e5558a070b0e2a8a555c6250c5617f4551c7a308e62a8a554c1c503b20ee2553c7a30b0616245024aa581b2123c44c4aa3890a2812550c6610d660e1254dc27915352a7e0db82ca93570afc4d54a9d858204241814a9b832208e254cc1c911dd2a5e1c286b50d7905160a280ec952b106c549c02f06fd2a4605880ee8ae3170c31844d38ae2134a547c237033123e60d4828f11f12a36249862e95170a040fd4a898af61852543c1db0d9d2a1639d80cf0d9922d619488b4840716842dc82030a092a0e158832911fd134e2698a2e95030d6c1b082a1115d1f3615b87cc84d309bc1348206949b134c275432585620c9251fc6bb14be2934432422789a6))) (q (q (ReplayFast.packedGroup 6 0x2e6c2b38083076a060c365823b004e097a0fdc0e50f1a0ecc1da83ab03f60fce0698a0283f725bc2f886150af615e456d832505620f7446586bd0d86199434d810104520bca072c0e514161e8a072c2a912de2ed45c3870107d2020403c83ed175e1dd45db81fb06460ce447f82d7172a1f143fe87f50fd203942f586330c62038c24b84250b3e172426783f303c6146400d85d10edd0fce0f2896f0a760f74332866d0cc61af414984db0afe0fcc2df41fb85da25bc5c3853b04020fa41f583030f9e17740fd8b370fea1ff40f485a10bd60b6c317850901b210a44e94bb785522e1c29d820107d2020c1f583ed0ba617542e585e9146a181c16d89b70ffa0364191843505fe1fa45d085190fea168452184290a112ed64b783b507660eac5da8bb906322eda5dacbb5177303043c64bb592de2ed42bc8bb90142067c5864bb992de2b6c1ee83b3076a0eac35e88cb176f02fc5014bb592de2e1c1d983b50756185446985f10ffa281416087d30f6d2ece2bc84690c352e1e5d98bb50f1a02041d9811301722e1a59bc3b507660eac50283eb07da2cdc19c864c976b02041d9811301420eac1da8a0312de0f7418c8adb11960aa4163819f0f6215e435e4bb3818e2e1a505c91912dd09ae1358a0a970f1c841f483eb087a215c5c34bb1887a1fa25d7c96912dd2eae1f483eb08592e4615c83b301020ed417180b9018a23bc0898b93171f1e1c181493987d20fac1f6893893270fac1f68323065227d43fe496f8ff225bc3c687b707ce0fac4c987ed0caa2e3a4c9c4b5019a27aa4b7c7b70ff20fa41d98081076a0fac1d582a912de28143008b910caa2eac4c9877514a627845ce89eb172a10b42e8832301d20c0c244811293271fe45d587b71722195429d83ed07d20a3c0d2820703c607a43fa899313c12eb60f489d697231fe41da83b3075625bc502860117561894447858b17212eae48f87f093df0c54422496f855225bc3fe83290bee23345ca863308421fa24b7c2a90f6e1fe410086510bf627bc4b7419187d20fb40cb81910a312ea64f085e317392e9e06186ca974b18043144ba3881e0d9a0fdc3e901060fb42ed82bf03f614625d0c19103f52e7e5ca89110fd12e761f483eb109227823b7c76f060d2e6e0ec81c50d952c6e18c8b1a9733072c0138260963f0b840608883163d28d62e585d307d20fb40f181e914692e5e1f483ed0ba6172c28c4b9587d20fac1f688ff05ae0b643fa81e301b224e25c9c1c303aa1b2a5c8c1a50ee92e3e23d84c282a31fa42f18150971b10f44f08721130f05ec4c34b8b86e60e6a5c4c62d06852e1e21687e896f7030458fc0d50d9529de15a80dd05b527be2f08b1e9273179449c49ad856229da45bc7b70fea22dc4d6877507da0fac59287fd07ce2e1c46b878d16f618044f7856710992e1e32a8175090613225bdc77516821fc2592c33913eb194432449ef8fda14944f7495f8f6e257c3f889ad0912180448687fd0a4a18a431385670b1619543ba87ed13df07042d083dd057e16e42db828705220a241f883f5143a1f6419185470602064410b49ad85ce2e2c4d3c65513d525d6447823f1061257e3db88d70f1a22dc5a08774921b194458f48d785c2220a45bc7b70c020afc116829d060e04944ad48b3850616ca42ac76710aa1d8a3e3c811035a1e52362c91f0ebd0f6e0f385a6860b24bc5218381134d09564af863284a7198436283fa8407004400588b7045a095448682bf01a62e1c10184e512b2235c4ba81990336094c1828797102614dc45943058022002c45b822d04aa2434101895911ae0afc0698253060a13944ba8199033609742b3853b047a045c1ed87930f8e1e643ea87848f8f17ac3c5832305da2684469831d12a618c435284470b3e2df41e2866887b7080c15f822d09ca25d44d64253857e08b410184e512ea0664182895904aa004400588b7050e1f44129888904ea1f1c0a68085013a053427281990336031c479834313ea005c1ed836f16f525d6101895904aa235c0698011001622dc116890d12e90c16101895904aa235c0698011001622dc116890d060a25d60c482570fa225d43c24305845a080c17f895901a627bc063811f060a1e124f7c2bf045a080c27289ad92ae066212ac011001622dc031825513dd25660fa895891af00441168b2501a61d3c008800b116e08b4486876104ae066c29888b3935a2e22101c011001622dc46b89ef00c608b417f81071166080c063811f060a1d4a592c7d10ea522ce008895b053e22ca101c22d11ae0bfc10080c7023e0c143df88d71356174c008800b116e27bc45f822d05fe031c100811f060a1ef446b89ab045a0bfc0638201023e0c1430387c311ae2e1c11682ff018e080408f83050f821344592857304052e2612e82570ace066c2764305845a0bfc08380d30022236c18248d784aa2e1c008800b116e08b448680d311ae095c0cd8b8d111e1e4c592879691af2e24008800b116e08b412a890d170e034c3e888d697130954008895b053e222413a8b890f8d2e36447879491af1d4c3df88d70f812e2e3008860970711f426248d78f0a235c3de490d838a09fc12f48bf838a163448647c7845a004400588b7025a1f1c243801684ff16145c14255845a004400588b7057e018c02f8017111622fc27387c70c1205341a1827f0506) (ReplayFast.packedGroup 6 0x25f63e08a7f0f3525be06c8a0c92cf0c54164495f8b0613f249cc4851079243629c85310fbd039605880e491eb102c5bc48db890a22de239805c915f104c2ef488b8ca22dda444c30b0e9122160068015002e1baa41ec015001a005c00c47fd834a2ab23fcc30d058d077600681dc8feb0df41bc87f1877a1fb600a801706c51fa600a8017001a1ba23ecc65110c11f4627085de8f930de42c684fe8f6f005c36647a3901e120c3a5478d890a1ce23c3c96d12fa1d323bac37d0dcd1dbe575842a8eb7159c27c45638ac6066239fc40b103d01e603c89668e4301e45c2427f80f209fa101c07904051c0603c8b488d9701e4587469b80f22c2a344c07915e919b603c8a80801b01e4006401580f20052332c07913d9198e03c88da8caf01e4507459980f21f4224bc0790f91005e03c8016892701e4444442580f222ba1f9c07911090fb603c883c87d701e4445408580f202121f4c78107cf0c5c40d43dd80c600b412b43b58f820c5c3b643b3963a1cda017c02f08350eae26e8a37144d084e4a184ea837309f42d8419188aa177a0a8c30d11d9025629984ec80ab025402a4123877611cc07240ed9002162c3bb40e58e92121c23a8a6c816312242398485140501e603c87b68103022c2de407980f21fe41f583ed01620c8c04087fd0bf62c9448687a30bc60ac43f489110e42048c4f04081816218b407687e901021e3419183e907d62afc3e24083862a20c2040c07901ca020c04083b507560b8446b834516320ae44778a99039e1e1c05486ca81db01e43fc8081016218b4041834501da19541f3412380f2048c3fc40ed883a2782058c0790ff202c407689a70b9601e43fc862708f627aa076c15101da1ff20a8c0790ff20fac1f689f481db02c403c87f901da1e8c4c983dd0bee233451581e30c6603643fa89390fd2124c3f681238caa261a076c0e505ce172c2e880790ff20ecc0418081076a0c0418180ed153608e4009811302de22dc1ab85990bca084c09140ed81ca01e43fc83b3010227cc44b816f022602bc5d589e0816301e404183b5075605440dc87a3163202c4076819106060bfc15f83f30471064603c83ab16320ecc040819106020afc1608ba70225064607281910fd210942cc854508721f62212c0790ff203941d9808301020ed41f98239002622dc08943f380f21fe407288971739064603c87f901ca0fa41d9808301020ed41f584351272104c3fa811312be05bc4f9823881db039403c87f907562c641d9808301020ed407689f7015e044c0b789f307e60c0411c8191116d0fce1f483eb168503b603c83ab16320fa404083eb060617742158a90816301e40dc87a307562c6404083f310ae03b4058830287e71c845d58bb087cf01e41d58b190ff2083e23d86268373054403c87f907d20fac1f682b1132606e4390891105b21fa406c8435127217543fa864d14561ff20dcc1b90f1a20c40dc878d01ca0c2c184873f0eea07fe0b789f2837306e4072415183c605441ee87a28373235c05c80c90d9505460a881ff03721e3415481e307d20fac16d80d9085a0f9a0ffc07907562c6407282e707d20ecc041808107da0bfc18085db057e0b040ff81130a1e05bc10743e780f21fe407283b51536225c4f041b980f20eac58c8b9082a3078c03c80e5076a0eac39083dd0f462c640a887e901c20b6c15382a906021e3454d82e1158905460a881b887bb01e43fc82b113260b5a0dcc07907d202041f583ab16320c0c2ee82c101da10d20a8c3e907d6215c216407980f21ff43db83e91752194c4c381b902a101e61f9878d0f6e18b430780790cae0f740bd84b507ce0fac5c189bf0e7e117c4c143f3819a0f761ee83e901020fac1f987d908721fa4566842c87e703941f483e70a8e2e2a1eec62d0c1e01e432b87b707ce0fac3f8857307ba1e3446989a10632117c39f817509890f763db8b1f01c908ee2bd89a083f70ae451440798f6e03940dc87e900f21fc40fd878d04760b9c154840b07d20fac216842b01b2215c46682d90f460c8c3e7423b83721fa403c87f103f61e342f587b701ca0aa41ee85e50fea26f419182c9062e08ec1ac43dd87d20fac42441fb8f6e039417081d111de1e8c2f58329137a07ec3fa40798f6e039403c8b1f0f1908ee14e877480f314c42b981b90fd2102c2f587b701ca01e41ee8615062e0c6418687750e7e1e8c14e8ab304761fd42d084d1137a16dc2dc88230662270211dc2a907d202041f585e5086a036442b80ed0f8a0b6c058832303c62e5c18141fb8bd61edc07283e907da13742a1850f11c616642e885cb03c607d436581fb16aa159c30a88950f1a0c6418689b70e7e1e8c1918a9c83f703940cd81d1039a1e3447a8774837310745c687b6800b001434481b881cb1d6c03cc7b707560ecc1da81fb0eea25bc03c8b8701ca1e3415c87d30ffa17ac2bd861506360fca0fdc079176a03943c68b9303f608b45bd41fb81ca1e3403c82b9170e0fa41f582ff060e0c8c2ea85cb146a0b5416e82e301b21c8421a80e10fd101e6072878d12de1e8c03c83ab07660ed418983f280f31e8c158896f0be203943c68bb5010601e41da83eb07da18542b385730af61fc43ba8b9b047607ec00d86cb1626138417184fd0e422e7c19183290ffa19241a9883901a61d5211dc96f0af61dd45da85730fe2)) (q (ReplayFast.packedGroup 6 0x2fe63048bf898730a4c1458864986f15ec61ac31b0c3517b62f6856f0c251b1e35786c69867181c18085af0c8930c630485de97ef080c3894ba38bca102c2ef82bb17dd2dc626e88e5103e238c0e08ba288ab27942f2840b070e227c4248153096211542258bef180a0aec2ef4b57941a189a10fc2b105ae0bbc0f1821e941b11cc5064b0f81a61c3a575c59d17ed28ce15581b306120b1a47dc68904562dc2390c58913a51b062988b7c8d570c8c4bd46738eda2984519465f846e0c022a8c1c30e420982168c57305a112662c6858500290cb631586270bfe1c82168cb0f0c29056e0ad89570f09088605480ab16ad056e016819b0f6a033416880c101a62bac38c86f30e6e1d4c0c181c70386062c3de876d14c2056c11080db0f35088622f87370df211445c885e90c021f0418d861682b72bac01680c10de6070c0cd82d1038e062c3b687bd01a6056c3cd82210f822e943008b91048f0ebc1dd8594844315dc3a985330e6e0c6c47d415b8336033457580d30e6e00b406086f30306071c0e1876d0ea629840ad87bc81b70c3c2bb853301b5056e18785770ea614cc38c87b501b7276450d85bf051a091c124822100b616e42a884f1078219741b681010d561b0432f86730b4e1264196815b01b60502617c4670c330c3c2c085f10c312bae0608aea985b11ec20d4c2b8b4207a42948c29984e2b644b78508984f168429481e9108d309606880bf0de5308e2c088fa9843076c0e38366983f17c44764c1d8dd2147c36f4af18c2e186c2f88af0983723940e381db06c930660708804978716145e14c1788be1cfa57cc1b715f1305613f84fc812b170404a49ff8a6627fc51748a19142162445345058a4a1412609cb770c4a155409a45af8ac209f42d74135877a005409a4c118e9212044064c0f8fce2192434c45710d12a6e2b08a9a856f293c2f587f684470adc11188d083e707cc0cc4c038c12300a5abc60916ad303610186e8981717f44e04c098f2a0e1c3c741ef801e001c37641ed85ae0b640f781ed1269301e1b9854703a213ec2e685d309c2283a3f8c02f08360dbc3f84c058bb213945f7485b9726216a601c55b060d29662ea85fd0bfe2962600c2b11221216e42d8bff85820d925fec4d115a12fee06a80c100312fe630587f497ef135c28145278a4e14a43ab4bf583c6275a5f9c0bf01a20062552c5f7154a23325b1cb630efd2fc606080d50e352fbe0178b2a97db03543734bd9883600bc05f83629777151c5dd8892976f1804529403180620d8a5d0c5d50c12182c52cc7f50835233e30580168ae302fc06886ec83cf035406086ec826b003400b8a58826304c409a85c305b104e62d281e70ae104de09c8137119e0b62012c3af004908962b68224926f151449b4ab3838a2aca3ecc5fb0fb12b065d78ac0804b01d40124a1585722f624eac32f142917e61d88bb6844b17e411245238a4627524b8c54312e12dd623b8b74917f138445f4b45806a2d1249cc47b127127862f189e0931b17844c649938bc2264a015c3d3005509e613c8ba097d728c43144be98a76082a1e1c5b90b7a0f0c1fd4be781922f9605c871a97c716342c28a1697c316542ad82b9060e02a45c84bdf8b1204123dbc015001a1eda489c47f12252f762418bca93ff171c4ff4bdb830e07c2021c04304151b6e36d849c971b2e34304801497b318045bc8b9108b20c1a056cb7911de02b4016836697af13442918a2e97ab2f540e481bf039e1b3a5eac74d03aa070c36c4a4b935a292c31848c1838e23025e6c48b179929ee4518a7a906720cc02c811c97a71cbc3a68203017a033c36c4bd1857a1b3a55ac6270c022ad2136c26d0a092f3e2c78738979b162431446c98ce21b225e5c6010c4d2f26357836c978f161c1188258978b122c23b89d29787137c27c4bc18b1e18a25dfc5f5092218ca5c1c3c51705297629b8a5c977b02e406486dc9777032c4384acb8b422b2a5dcc1bd03ea08624afc4df12bd2a461728a90976f161c118890504b20a7c0324a9395262b0a5dac31311d92ec62b987bc90e721cc3c28a9191062a425d7c3e507c618d25d5c1b305952ea63de8ba78366223a5b4c29716d12e7e06383b310612c9605d8b2484ab09543e24b9d89ce2cda552caa50c652e6e101840f01a20d9a5c8c30117220c1a5cbc105146e1dea5cac3d10b292e4e2728b37857e216a56cc5a1166d2b0656c8ac10c612e460a68112882b0b0420a4b8d858204245ab8014971715b45084abf83d214b4284884707022afa4eac1e913a915c62b882d6915b070c4564045803a01125c3c1c703b61ba25a1c5d1168524e62398938805700ac1bf4b85834a223a5c1c3c709e12dee28a850f03122a2a5bcc2b910b52d262c58a34966f14142e08a42964b032c3794b1f86e6151c1cf4b0f8b860b1a585c4730f19087e10f819895eb06fc0e7801895d706fc0e786f2959b076c0e380189567162c4cb4a91817203243794a81855a1ea2157c2af059128d63008624945310345af4a0f8182035452c4a0d890a274e006801713a5282e3018605002d27de2c284fc931b180c4c649f586fa27b60ec84fc93d705dc0b4808493c318142548642914b073445249d3802a1bb24e0c00d002a005c36f49bf8b1613f24d3c5fd0bfe1fd24c9c5a909c614624bec2c512f9261e402830d0f49) (ReplayFast.packedGroup 6 0x1f1e155890e8ec7047c47d469386c20d6c15083ea8cf704943ca8627179618ac0ac87ab0b1e0c243be40b7824a1e54186831706321eac3be8747016e030c60645ad891e055a26dc1250f2a16b43d582ab09b61ca4063874706160494164879489b704943ca85ad0f560aac164830b061a0c243df8747102e1df416580d1017e1f64374881909b61d8c3e38a3716ea1fd455944db824a1e5419585f703060aac1658201065226b44668157116a18c40f880dd0922167c34686930cf619842e481b709b51f862bd83170bdf281c16445ad8bde16b43be81250f2a031c3a383150c73049441887948c330c544b545ad8c721864374822d024a31443a3823d05da1e5438485ad102e18045db8ab513561efc191834b069a0fac447819b0f8e26dc12b876303c6023c45c463998a21d1c01680270b5a205c5d289050b1e1fa4206802e8c3302ec2f7c4410e5116b60928ae30f29164e15587f888c30b9c33343ed82b21892092c1250f7d0a362f784610c250a162bd89fc82730cbc09c41578bee219a092c12505c61ca40ab84411015092e1888a88841f0ae43ea415782ae205c32a820f0e8e05d45ee84830c72189c315815907b204b405e8928841f0494170876302ae205c32a824b0efa0fb440882e30e521fcc14287ab007e20bc107403f8aee0c3c29d81a906520a3401f43ed82ae205c32a83450c4e18ac2c48158868b11fc2378159168e1fa2142c11702ae205c32a824b0c022f2c51a8b7708de2f842c187e884e7159c4d0415784e6049417187290e1210f422188030fc2102c142815706360c4c3be87ab068a20642c983ed06460d241f589530802123c1a584ca8b2730fc23c890887db0ae438489ab06022fbc118847908da1fa21a2c3390c0e0d12142c5e90bd60a1440c83458ca622f20abc8ed0c2e305c4084125824a20445898156807f0a3c01f89fe824b04942c9877c84eb202c32a824b92260564313862508de161c3f441598bfe17f43f44125849611040924155857223bc19b88f318062e3a092c5ad102e0494405865502aa0ae43008337179628d45bb88f308de300c3f441558b5a202c30c8747102e1954125812506461fcc38487ab05620c3c0aa815907da098c19d88190bee09d431385d70bfe17f416a87e903360efc2988a6f12220bc43198a410206218a13ac819061e1fcc22f8223106505562d6880b102e1954092836104ea05542fd820e82ab202c1a2815508f618e208ec15f023918e632a8627099217fc2fe89250fd1186640b8655024a05d45ee848306c2189c31582750bfe17f42fd83450fd205341ec812c8b5b04942c9877d0b5a0c6c13945ad8b020a1430a45938182228c62a4355863623b2142c5f10bd61eac19c88188497033439441d5857222520c4c31b11a504be2f18644824b04bc3b180c1024a035406980cd0dd21d1c39482bb1626228c16a88110efa062c18087ab0336060c147818882af030462a412f8182220c62a41258e12175c2f482d5005a04943d5812f06b60d5c14381d50ec6220c03c86e90152029c0ab848f0c72219c40c41d584e61eac2eb82d5005a066c06080cd170e0754374872910221df40c181898fe6036a097c273031204943d5824b102e0d5441783290bae0a1c2f487f30e120a14562889500f21df4408812f02da15dc40585310c6618c424885a514410a1608b8189024a1eac1258817019a17f42ff87e906aa175c16a85d5050a11fc496862a850b02640c0807f01820754152424b8bae0b541258729017203140bd8b8703aa1d1c4058811185e1df2125c5d705aa0264143802d03361fcc384824b0ec6164c331877d050a05d43a380c1170e1ba4408818301b50a1607882d51016060405e8b87050a20422c9c16502da1d1c405846701822e1c0ea88110c321df2125c02d1106030437441898bae04943d582d5005a066c2f4835901822e1c0ea86e910221df40c181bf031606241258b6f102d0a16617827381a61d1a125c76310221fcc38486510bfa16b4147828513d61a2439480db0e8d049606081248473092c1398238824b180440b860b187e175c16a802d03362e1c0ea86e910221df40df818b0b020bfc5b6811f024a049c1ab828716fe164c50f84f096db044c03f807502862db2107c655041d2ed62f88bb498ab03543744c15881a105c60a493b8a6e24ea0eac1d503861ba2629c817062e0c64186877d0e8e1eac628c20301a202fc374413d827a0b62627c6550c55313647d812c987f182c30487e8984709fc4cb4c158bb2103c60a8366927706a461141ab835609ae0698784835706ac3dd8441018e1c620d5c93b04d606ac447493b83063092135c7c1096a25a413542f3987e13f2135c7c1022e1ed43b68c4d0f3625f449d85f105562b6c15786150af211ac22482f304d60bc2626c2031849312e30587389237137448d492988ae24a2624c28b052619e2074c41301d210c2468c467186d199e1b0835902ee0faa07fc5f705e2234407f81010ccd039e16d82d70276039a0a2c0f5014e05123f6c37506de1fb2444cc4913362222624c79706261cca623c555188514be297876c988b12d4437847b14d5310e1de8017001a00541b1836708353106149820a954b0ca455246d18bee1b4261fc58d0b0a1ce25e7c1a5040d14be2c38bce808714bc0214c3d86521f1261dc0a90605)))) (q (q (ReplayFast.packedGroup 6 0x7340de88090a6226e45f9874293732d6416587a70b8e27ec5d2494b8f76230c3af829d12962f1c0e581bd044200624a5c5870bfa21344e78742918726e446185fd109a1d0c4df894b139f2d643d3494b9296088444c494b846217f4314884d04be2f1c38082a1129526fe48f8808859b0aac16648c392722e943d382ab059624e431485ff033606b440487f5118526e62b3858b14ba20224cac40d13ca264e2f28387159d26361f58302931710943234985851e2f3a4c0c1ed06621a72122c245047e16e24b8c3231371256607088cc850b0fbc14249378d26199c0b4866283e70afc11981f28c970a8c325492d802608b41018b90868b102c2f285de800f001c1a24763800e1d8a349c0070d25118600384609237001c60a4913800e3132004c0070011243e0038c2088ab001c22a48a7800e229a3f6c0070fd924160038aa48063001c0184667800e199a480c007180d23f60038bd890ab001c42a48fb800e2eea478c00717dd23ae0038b9a815b001c05648e9800e27aa472c007141d01e6003807891bf001c59f48bd800e2caa344c0070d1122660038aa88cdb001c336483f800e20fa331c0070cc50d8e003836286d3001c1b443b7800e0eda448c00711210ee600383b886cf001c1b34451800e11422ccc0070b310eb600383ac892f001c24b4871800e2262249c0070925109600384248d73001c35c4825800e23aa1f5c00707d51dbe0038870810b001c0424513800e209217ec175131503fe18780fe85ef07d42894025800e0f2c1ea8061020e198c1ee826105ee08ac17e82fb004a021231bc76f086110d600385f706520ac41b3836906ca26b446688ff1222078c06c85190dd610d42cd848f0c6d16ce003836306ce30b44f345018a0216ca2d7c5010b5d00265b880089167246c004445588aa0022453cba3001122862808c32913f306c00448978a0228b2433c8a10011216e42d800890b3216400448639496002242acc050011209e4748008903b2ee4004481797260022408cb7b0011202e4c680088fd3264c00447bf92e200223d5c93700111e5628088548efb260400443ab875600223a3c50117011ca64ac80088e1b288c00445178a2e0022167c2cf0011113e280844e8e17273c0044709944e0022383c8a700110dc61b880088e0728e400446fd944a002237dc8df00111be647280088def23f400446f592020022378c89f001107e60fc800883ef07dc00441f583ea00221c3c387001116ae2d580088b5316a400444e589ca00222f0c5e1001117962f280088a87150c00445458a8a00222a0c54100111ba628086fa83fb14040fe45198a320022289c5130011144628880088a2b1454004450f8a1e002233dc5011039142e285800889c7138c00444dd89ba00221c6c501071915262808548871714041c5454b8a02152a2f3c5010bcd108619c8607025d107e15c87d2877b17ec313431d86ba0d6c14e82e8842717fc31341ef8c9217842d7407d8d4a0c7203dc1e90a0901ce2f8899e8073075c26f89f6806f14c42de403593b2008427540338ae616da008c51b06d60dfc275854509a20022007c0c70dcd001e019870b007200440038035001e00dc0f789e90886102c42e842d0dfa227c2f1848f00121c342f58a42806f033437a82a900661c2c0088007001e031c4c286e6806700e401a86e908f600cc37e84390e0621742e586270caa1be2019c6e900661c1c33d8036806711ec01c803306e6207c1ce840d07fa28dc1de40378dd2311423d8011000e003c109870313d201cc3848037174a1e740ab8421119900de23d8011000e003c2b3803706d613c406686f5123e06cc37886cf112e1be201bc039006e00cc49f841b073a17641f789950a3101ce1098703188a11ec03e807b00e600e401984d1083e1bdc5d2856709d60dac1ce83ef118d107e15885f702ae107c2e4421388f600e401a840b10ba2b0c44f85cb06d6084c00446e980f600e40088007006a003c00c8437087e1c0c37e840b10ba10b444f85cb0bc612c4004847315861cfc1b58707183a084e26882128cf7146c01c8033073e0dcc29887068c730c4c41343ed815224a21a2c2e70cce0d6c15183ea816f232c56d80b684eb181c3228647024a257418082ff058221a2092c013057e21a418140098f7e002409286390f2905662f8824a801304943ca8009101611ec32a827502b20fb213ac3451022002440587bf0caa04943ca881d0c56159c4d781b304ea1df21a2c00910161efc32a81250f2a120c3a38b590f560d144088275146a1df42b38862868b00241a2880a84eb002413a40b7976602da31ccc530c71136e18b8b3887db20ec5e587aa82b3002440583450cf502de4e486bc801304943ca883108821ca400480b7102d002626d84850f7e110439484db02b204943ca88bd022e0c54185877d0f56002423987e88013136c09285870462219c1f686e90b66004c00445b387762e442ed8565116616cc17f807f11e1002643382310b0e0eec004866511660d342b28ac9178d1ba61188587053a2f1c12e8029037a02ec37448bd89b612243a348678ca20ce40ca885e82b304943ca860102b21eac245830b0e8d0fb624283ec90c7207440c483387f20a4c2df4819836626ba3f9c5fb0fe5200e0e689be8ff3014c173821c8fe719443134133864627ca098c1330261) (q (ReplayFast.packedGroup 6 0x11ec6274743839a22ca29fc53914e90f86221871f0a7e0e3c17e843f087200443f385e508160f843fd82b7018e11ec39e80bb005e1aa440b8b590f410f863f3840b094a21c406c87c50646296c14387b502f6194c1ae42fd85fa00441f0843f0fad0f863a184d10fde133c1f283e107be0dcc29285090b6e159c5a681e90eb10bf63da852507c20f94284875f0ff6194c3a184d103d20bf43b98831062e0c2418a87f70f422f7439e42fd8eb21fbc14e8b150fee20c418c830d0e7a0bf43d0475f8e86170452747438a4a0f841f285028cbb080c47588fc88ab2ddc3138587116d087e1948862837b0afc37940b78652087a005c0130016035a00cc1ad15fd004600880190f4e17c405b8791037a034c0668bfb0e86070c18986150ace15cc404887f132d006605b87910f7606f400880d50032117c5fd8419038608b41078451101e308c32e40958ae6025430940198fd61eec05b87910fba1d7c0de8019045a0334107880f0ffe115440447ff8fd600643ff80b70f2206f40e1891b08351ffe05b87910f7606f4116820f019a1ffc404887f86e6276a3ffc7dd0ebe203c22acbad08a91fae05b80c10f2102de0de8011016e0c6418687430ffe1e9a32ecb21101102de00887dd0ebe1fac32e80b70e8520f6110887e8cbb197441e487f91322f0a344c607118516662cc8256853f1a4c0b286890cc60cd41ac4297853e0a5c04247dd80221f743a1887f0f4e0c4c2f887bb11da20245ac879105c22c4c5fd4837853a20da43fc7bb037a21fc3c882e11531230e0a487050ba2191a43fc01113961f763ee883d8f4e06f43ffc20317e51f760de87bb022e19743c882e114f5197648c8010878b0f1432e470d8462161412f445588aa276a363c19d0416010433543c187820db436383fa837b1c340de8bfb0f211de62f88b728e4b166c28c470d8ef21f7438684430e491de60de8791002600443bc87ff159a2bd4404875f12760c6c41e47ff8ffe06f43c8883d81a61d0a010c5310c2a170427584ed17661ec40108bc88fff1ffc404877900220c6c0de879100221de43dd893b0ebe2036170887e8fff1de4008831b022e06f43c8857b0e1a1ffc2a088d30c2a203c2f485f10f4e1eec36285e313c91ffe27088928e1b06f406687908d8b0ce4092820f0b5e193230ec547120d15462a2870c8967014c47d81c103a602ec448432d89c20da20dec1bd0ef10936173894e837b1f8400841b789ba177a06dc5990cc609340838912807f030444f4011901a00443c881bd0bfe17f406d8bfb065a187401f87f5132d00fe0de85d7101a00443c887bb0bfa17fc41e8939036e1d7c06d82d5065a0d4c06687250c021e9c2fd880f01a61d0c5fd85d50fd6202401f877916121542196c1bd00221e4440685fd0bfe20f449c81b70ebe034c3a18bfb019a1c9430087a70bf6203c3f5862b065a16243bc803f1011036e40681bd033606dc3af80110f22033439286010f4e1fac0698bfb05a61d0c0c188a316261de4404828f01b50dfe4ae8518837b20340088791036e1d7c3f580d3019a2fec3a18725030606f43bc837f0c4e18945bb893908e6160c147880917c206a406d87a686ff06dc3af87bb101a21bc32880110f2203344ed89e5185611520dec1b70ebe00443c880cd0e4a2fec15d880d0f76228c0de886f069626ac3d382b115060ca4272834512221ffa0decb2912720cb2074c38701d106de3dd80110f22235c5fd4011901a00440db84730bfe18a43dd8779037a1d7c20684730bfe0eec1d7859506fe20c418a83090c4e1d0c3d3886f0ca228a41548bf30596138415f8b37048a2d9c2d083370bca12ca1bfc51b0a4a14e426e87dd11260aa40e08926837b2e143bc41b780221de440681b7037a1d7c0d2837f1186138c14786c51012160c4b385411191259e3928a1b0fb9230e0de875f034a20f44df87250b120dc455687dc837b0aa4461883d174e20241bc81bd124f2fcc49348c38552259c4618981175620224c0c5830a861c1a4b3c5fd05522d044048583109a249a43dc9390fe106de0088779101a06dc5c2875e86ff00443bc852d03d226120dbc77906fe0dac0db87f510f62022461c5fd06d60aa443d88090b0622cc0cd82c7062a21343a1487b836621ea0dbc779118617f43bc81b70c5210641bf49518b0623720dbc583036d252e11180fe9083013407d437f8ef20dfc420883c924f259c3a1484191860aa458688410336257c40448c3862a249a1bfc7790176032c06383ad0e860c540db81bd8b1207044cb41b796062022008c7bb101a230c3af894b127206dc00885d50bfe20f42c7841b053a0f4c13081bd017600c2008c7bb11861d7c4a589390c52163c41e837f0021249e063874286ff072c0de80bb0031004652988090c52163c2b388c30ebe0a7447080cb00221fe41bf41b7901a252c49c87bb11861c944a8862710de249c0db874292a320342fd8601101e1e9c4938b590e8506de3928939047a1fac15489510a4a1684596888f0f4e2edc5d288090ace06dc2d285b90b6e02344c04951855224e4164830b0f4e2e942c7883d132a276a2d2c32f0b4a25444db4927901a1eec4dc894b11861d7c14e8927107a17fc5ba884d1012159c29889af036e068c5f982030f4e0cac59689cf935a23340f880dd14a926e6406894b12721eec461875f0336) (ReplayFast.packedGroup 6 0x1fd427e81c7074f0e9c3c443a58bfa17fc3fa85d309fa00b41f285fb0baa150443d86a9038e005c24283a48d5317fc2ea85fd10f615042e987f509fa146c1f285fb08b612141d680c1074b18ac26583e10749116e42983e50bfe17f430085e9002a281452385a10de60f8450b81d7020a0a3c521832b0dc616e42de84911715114e1f288530bfe17f42b385890b16005400b800d148e0414366828f147a15021d3c3a70f650f962fe85ff0fea174c22983e509ed116608b80d688a717f42ff87f50ba6114c1f284fc88a7150c0e888530c02255c596878287c317f42ff87f5058a0f7c1d3843f08f629621d3c5d30bfa17fc3fa83e107ca13f40cd8601074e0b343cf43a7874e0f9630f8a5887c317f42ff860109d202c41f08589154e162c3e38b9687c317f42ff87f50c02174c27e802d074e1e7c39d82ab017e1b3455982c906121dc21d3c5410bfe17f42e987f509fa066c1d343df8bfe17f42e984f709f616242c581dd802e07721d3c8530bfe17f430085e907be18ac1d3803687bf12145028b5901610e9e39f82cb05562cd43d243a590a617fc2fe85e9142e121431580370a96168439f8a8d0f1d0e8e200839c8323114c0c842fd88b2116c2ef42b797621f02099c1d110e9025e2d182890b7901be00486d50da61ad435d838515d501b6170865110be0d641ad829b104a225c3244069880205f40084033867a129c3244031870e0e6a004c00900661fba004c0090f4e1e2a004c73d006200243da81e1056d00ce01887f707ca0f7c2b987ba8013025c01887f7001200cc3f740098266002404b878b00d21f5c1b982fd00da1dcc0eb8c2301820354354406d80621fdc1f283df0af616da034c3a7074a0e8c037806d00d210e46078809094a1fea17ec44b08a6106a0bfc605081a11b426388f10136117400982bb019a034c0a1811102fe021411987d482671ed409988090ff504ce09982fd0fce00243c583e1007e10e43eb403f8a8200fa1f0c2fd012e00243c580310fee0f941ef85b714b6159c2bd82870ee6075c12c82610b5e1924212817d0126004217ec7ef00621fdc2b98a75012f025c29887ee812f149428d80090f1600fc29c87d6807f00fc1b986f9073e0e6c0e881db019a025a004c0310fee0e9c1d283a300de01b403483e105fa1f5c38f8a750a7614c43ac8a7300121be422f847d039a2d6c61b87728e3f0f843eb82fd00621fdc1d383a5074601bc03680690ace15cc539853f8a8213744644133806204cc2f182b7856e1fea099c7dd0f16102c1d383a5074601bc0368069109214fc38f838b101e29cc39f837308f211b409980d50182137c35482bb038e22042ac84fc901f00c43fb803387ca0f7c019471f8fba1e2c1c387d708861c7a404c031056d1f7620583e105fa1f5c2f287a1870e10aa29fc5250a720e1c3eb409b898e026c26143e388fe18aa018c3e314ae00c43eb83e30ff617ec29f862487c700c43eb87b507c21e2c21f803707c6159c3ee862480631ed43d080310f161cf43f547ff894a190a3f5c75f0f5711ec31347a180621e2c01b873d88821c7e066871e87c70e9c1d283a300de01b403483e307ca18bc53a85f70a7614c43d0875903aa29ca344c17b0999196e187894a804315cc01041518be20542004c543001119561a086888c9705dc325465388ea28a225ac2ed1111060625a8180891b12d424644cb896a196a203c4b5080d100e25a8402896312d425844af896a12ba008c4cb0021131626280108993132400844c7898e0042261c4c300211336266801082f305e4008417d82fa00420b3c167002105ae0b5801082db05b4008449f893e0042238c471002111be237801089831304008446d88da00420bdc17b00210ffe1ff80108803100400844bd897a004225cc4b9002112fe25f8010894f129c00844a389460042250c4a1002112962528010897712ec008447988f20042240c481002111fe23f801087fb0ff4008447d88fa00420b9c1730021120e241801088f711ec008464f8c9e00420f0c653002105d60ba8010806f1954008403180621d641f087d705fa0f941ef82c50fd615043f781ad0fba00dc3d58287051e11ec244848508e61dcc008873d02662ca41668a57086e1e845d787e7178e08c419185e5070e102c0f082ff10d210aa3f5c3e10fae0bf43f585fd09c620243f787ff0f5520262c188c88fff122439e847b002200c43ac83e10fae0bf40d682cd0f4210dc3f385e50e0e1c2c205881715151fae3d387ef0fba1eac242847302651f761f183e50bd217ec31787fa8f57189c01887590a6e0e941d1806f00da0f7c52b894313751e9e1f087d705fa1e9a018c3e10fae0bf401887a792ae1be21b8c58906e104ce00b8015001a1aa2018c7b50fde0f843eb82fd00621e84099871f0f4e110400841338a8a0f941ef853114b616dc143857708c209343b98a5703ee2ebc474813280631e9c00887ef05fa0f843eb854514661dcc14e8441086e1c7c3f380530ff217943d580e9103a00c23ddc5310b6d1e9e62282fd07c21f5c3d380530f6a1954173817b10da001c06c8c3d0f411e9e38f843d0fce1e4620589928ebf17542fe85ff10f51c1e2f283870a290f861f0853f8ace14fa1f0c7b50a7210fc00883e10eb20bf453a875f0fde150c3a187070ee615ec3fb8655134e20a23afc5730fee))) (q (q (ReplayFast.packedGroup 6 0xaec5e846cb8f5618ac2ea85fd172a106a0b5c38f087210fc3bb8a2302d628843bf8ac30d962a4c1e8862a8d972b0c20583a506f21f34365849f013624ea0b5c4430e2610fc22f847b08fa1dfc398816b143e1e02511c43f14421dfc01b876c9443110c389899d819a031c4ce8768943f258418c89e1819a1da20b5c4390eee110c389843f071e12942f18849071605ac0f0876c82d712944f085ab0b5205ac2638a1d88f211b408249e18816178c252842f13c2190c301810508f203d426349fd8b7227f42db406f80de1272099c13311652866317863106621272507c431082212c2500c02d014e1b3a4ffc3a5036d26ee20589ba93fb023434e49fb806e1eaa4fcc3191766272618c88cb13922b6c30f49f78bf61eaa0e9c1d30d9d27ae32787aa934b269439f49e78ed2034c39849e5838e2a1a4edc5451269273627088249397122447e49bb870e1bc44dd8848937f138c618452992221c4a219c529086526ee0a984b0937307a44a048e1817e03441d646cb8b062f7a07fc17508fa2b0c54983c90999016e23988e080b3016c02c82b101fd158e2a387c917861ec4365408f839a023c5a944e789ce158c2ef49b389c6159217ec2fd08b9269e3278626933716242c18014932b011c59e498187720edc1d6848d1885259e05d80cb0dd503fe11180fe929f0134583444b889612ba13dc0cb0e3505e620585e304f505ae0bc816b0109252e207836692871004042493b903e24e620284c2926b13940fa8706924f1c1c3be81e301b22502489c6010f5504ae09588fb887a1c3a475c0b90e5e235c06486e6825704ac45bc0cd0e6504ae21b88b70e5e23ac3a4873713a205ec41883170e620a744f9832302560faa475c8b70e5e10dc23d873702f600dc2638007091e055c39a48c388721cea45bc8b7123e1d1245bc437116e0e9423d88c30b162e1439848c38c4600dc39b48b78e9217ac21b89690e62223c0cd88b708be11e4236861714060ecc02e899a916f066c39880cb01761b9c48c873517420afc11689ab12e226ca2b8c7170e1e2fdc2b841ab83561cda45ac29b11d122be26e854311c60bdc1db47a1802a005c3d048a7804e04b2444c0ab187521fe43f88ef110321ac38c82e10e2121fe3a887170f36235c05c8ac68c3b074c30e487589ba13e2436c0cd01aa1bb438c88d70e21219606080d5075920a645185988ec705b403c83588e1b19a4500459981822fb21f4c60f061a0c641f487af004a1d2a1eec2bd115d0436160898d021a0212095c2e701b701344e689b680bb08c42c284df0e1a096427e82a10ea90096101802507620eec5c686dd046201840168598804b009406d876302560174305810b1226017c03083cd907e2632095c20300c604b408481070dba00b41ee802304c208ac1e6809f01090096012812b10510096085805d0406042401286dc88ab20bc22a862490c706bc50c48538172032445186dc8083010462046378bba0af431b482b8ae60c642f748298f86244c23a848700b920962a388928fdf1f0c17080c11106035436e47cd88f6188a106c20703c6144201ec293007a0832382c52b15751b9624787ee8da715ec2dc46b182e602120c4c57b03111ab61d286268b4f0e945a344d387d60c020f6c08703d908e623f862282870b8415c835906b601e438281430c120bfc477888304710db619c867684d31a4400fc8f9051e06a42988577011216fc2dc820d04d2134c27883f507e2007c2d3836d0d621b92348c28f035214c42bb8089027216fc1068a2f09e20fd41f883f9003e17041b686ad0da5040608081030e3d022629880888cef0b841ac835b02da01e2044c57703520a3c10684f10b7e022400f8395078101c6298832b0dc617dc2bb82b10652055c45a88cd137a0b5c24880dd0d7a0a3c148867500e219dc34887cd03e1060604c8180901f0c4c465427b894a10aa048c26104b202440a3c14704f520261d783bb0b211fee2f2838708991fde2d08abe8fdf0fbc26141ef8c0e191c0f783008fcf05b40be80848fbb05d41ae427b84f602123ebc5e3094a191a3ddc69306b205f41f540eb81d612c23dac45709611ec6206846d103d1e9e23c846d00b91e860898b9100fe2c9a047c08f04291e2e2f2840b0f411abe1b686af0c3d1b1e42a88a68013002436340218012008232dc0090cb51dce0048c488eb30024524473d801230e207fc00901fd1c7e004882a83db00240f6469d80121a72369c00916451b0e0048a1c8667002419946bd8012288235dc00914bd11ae004846a8d53002443243a980120ea2334c0090cd11a9e00486ba8cf30024361466f801219ba33ac0090cf119ae004867480e30024038461f80121af222dc0090cd5114e00487b0886b002435343e5801224d21f1c543043d0f8629c875687bf00dc1f1424387ea168456b82430b790eae03f89f8874b214c2ff85fd0c02172c2e987f507ca0e9427e8589154e005400b800d148e1ce41f08a31019a10d40f343a5874a121452c43a7838e03041d643a58bfa17fc016819b074a0f9400a8017148e1bcc1f08a1703ae03340828aad14110e961f285fd0bfe1fd42fd85cb0baa174c1d284f709f60f7c2c4861f005a071c00a8a4706ca1b341d5887b0a52116a1d2c5fd0bfe1fd42e9845309fa00b41d286a90d9a03041d346a988a60e942e985fd0bfe) (ReplayFast.packedGroup 6 0x1b4057876b06260c2c3bf8769019a05843f540af8e6203f4300860b0c121dfc0828909015e287207ec73100621db40a5876901aa033407e898d02c205f420084cd143a2dac08d414b806201b43b683190efe2f2c3128b7708e604142aa8557135210841a2832302661e0207ec0d501fa046c3b680310ee21e0420580cd10ae1bc4009886900d210b41f583810cee125a018c06d0eda00c43c085e30ca21dfc0a5873106260c643b58769041e181c15c892b032e23920a5c76d00621e04328877f00da2894186876b067204de09b8b6701a223d40828609153a0c0411b86ce826f0afc16080d10d9d02be036831901fa1da2018c031015e04dc0b1876902c2157405c814a82c704dc3a6862d18561bf448f877a82971d344f2877b175a17941c388110bb2139450086f0826f04dc3b58b2d026e1dac2fb80af0bca087c46685d90de904de057862d006204dc49a838713761e440248a20826f04dc099c525026504de29285a10c5a00c44da860105da0804057860f083a0e3c036876d06460cc419781370ef6063c28189fd07020e142b3814b0d661adc314848f0d4219bc22f832107f2058c25b418f8a4a168426789fd0ace23220a5cb43085a0c04181885702961ba425f41378a4a168409b892e815f00c420e838f0a3602bc10085470a8a1dec2d084d1104604cc4978331026f0e144fe86b50ad215d43ac8a970bea290a099c5a1137a170c56582d912de18d2057c62d006226d4307841d071e01b43a68133037204e4057813182ae233424780d90ef902be3168541070e179401889b50eda1dac057834b066e0fac19a808702621f1406c8a0f0ef904c63b5860f00da1da418f88ef0d4a20d401686750d9e144c0988137031e28bc50a41b9950625ec18f86a30d6a0e1421941338e9a18b401889b506460ca43b58601015e04cc18187b50fed04ce2e885dd05721da44dc8ae9086502be01889b50c0217941c380af0bb6177415c82bf16861bc43b487b501b2250417f81e306fd02be18083030f6a157c2b081b8806310743b6803703c21dfc3c085eb0062146c09985e5070e15142a0874d0ef615cc4d081d30b3612ec0ab89530ed60c8c2af86d70a32133c2e985d90bb613b418186f10f0e02bc51288688daf078c13c86d7054e177416d86f581b21bc236bc2ff0602175437880d9015e23dc4a08a248abf17942158b430bb2175428c8279060112ee1c385e5091e21220e9c62f0c6216e409f84470ee61b5c50c41338a36168409981e9185104ce2d0851b0e9a151c3bd80b58ae62ccc198832f13f900c63b681e10f0200c42d08525016a04cc25d8381099e140a05ac0310eda00dc3bf81e10f02074c05a842d01b2309c06c85cb0ba214942d0876d0e9a2ccc19183290ed6211c18181e30296215c25fc0790499074e2e585d10a4a16841c084330e9a2ccc191832906620cbc3b589fd125e0c0c2b3877b16aa02a40e944bb80621db401b877f03c21e040998381086614942d08b3306620cbc4fe892f0ace23243bd449788661d32099c031109202d63b681e10f0200dc3bf85eb148900c63b680370efe078403685e5070e00c43b48a250e620c4c3b582b902661c1c38587091536157c1dd8307172202d405786f0826700c43b483870bca174c2ec842b09761b1a018c76d006e078409983870bca1e043bf85eb092e133c2ec84dd08561dec25f857315a200c224bc70b10a2249a099c3870bca1dfc036876d0a7614c43a6877b09ba1bd4385870903ee2a6c2aa81330ed22cec18c876b0e62125c200805107411dc625287d700d21092099c1330df905760ae8331026d1c4e15883290bee0bc451d81568d8b237c16a455d8eda0b8c16a80c9127501b6036816b82d61dc207ec0cd02c101b607e806d02c31104389411b81821b3a036c76d00da292c3bf406d90621da451c852901fa1c4c03687810bd618542b9856b0af21dec01f890112c226f4521874d065e0cc422381e900821aa207ec83113c101b6418876900da0334389406d80da15743b5406d8eda01b4328877f03c220c43b48a25083e1cc407e846702c2046a2aec76d00da19443bf81e1106225244f3406d90621da43b6806d0efe157419c876b0be21b14418876900da1dfc3b6855d06721dac2f8833b15aa250a2aec8310ed201b43bf855d0baa181430181050fda251c23c841a928f17a4362c831128e279a2aec8310ed201b43bf876d133a178c205812f1256191c2ae84a9020a1fb447a8ac308be033443289930d8a1384578499d90621da43bb806d0efe12be4ce843d0e2505fe250817e8293115c0a784ae80db1db43f9885f0bf61eac5bb8473020a155c2aa892b029201b4405492b8bc6102c2ef852981aa24ea0a4c76d0646217c3f984730bf62ddc082855b041e1dac1588777019a14a2036c7f30bf62954097806d0c92112c03a81491255295603f833b025e112c32449438fce131c26684a7128526ee2f289ba949f168403d4a4b806e1faa2a8cb450aa1292620585e504a928f62b9853115c2185231ec4cd0c7a13120a0c59b14f901160228be8826f037c09b8495028128e62988525007e1dea4d3c483134d074e0e081d2945f0314389492b884a24aa516c48f157d1ed60a787b494531a3c22d4a2789c20afc2ef4a2581a61da2511c4dd0b2e13f2510c10f0d9d287e42b88709277)) (q (ReplayFast.packedGroup 6 0x1c5c2c781048b7711fc24185bb14121c3c5948031062a18d42b3858313621c9a31ac4830e1e11fc50485bb165200c418a8a3510761c5a2fac6ad0b4e16ee237847f13a515a62b3857b09fa157e0eb80308abb076c2a08906846f08dc5c84551914600c201cc039006114ce5218961088e11aa294ca530061146e35685a71419145e5e28bca832b217c30083390ca2222c13a8195179617443e784730f41144e11e807101fa0c5421b87408a07056c16a450188f618a20e6c547039a1fe225fc5fd0aaa1892161c0ab058511c623884be879b182c0ba8471021604b4453805f079913c605580d6838b0714018400d802e003400a836487e3078430284a107e11396272836887cb07a42998863008215cc0d083e50516168c2dc44d7874a21da246c1cd00610f5e06a80c1130208b4228848d07aa0f5c12f44bf897e11fc60844bf94da120c50144bb942216da112c4d7044912de29c8964895f05ec0f0835e88cb0f7c525847b15250e5e2328a78860b13a42058305148624fc2478a9310e20f240a284c4816b110405a8a51088210f43c784430f1202d423d873f0f2614c4561836b0ebe03c43118567072e2d8449185e4872f1d7c23d86230ace1e3c39f87930a622b0c1b589231811088623d8ac30bc612943278849072e130a05ac4430f1210f43c784410f0a02d43cc81e10ee2180c3028a1708f2242205ac797087a1e3c20584430f1202d41108793103e117c4b04221816a2b7c3cb40b5887a1e3c20584430f1203c405a8783165a264a05ac62d0f2e10f43c7840b08861e2422080b50f261ec440f847d08f21ccc50b831b0c1200c441e8be3046208842808540816b1e5c2f58785087a1e3c20584430f12110407880b506361ccc4c9817508fa168431789bd091e0c8c32984c507fa285c30480af01a22a7437740b58f2e10f43c784430f1214c401884af096e168410080b50f2d12de2b985eb08161bc439489a108be1542257c43d0f1e110c3c480f10e9e2eb43c8449b893618ca251c9ed0061125e30383390c8912462f586130b6e18bc22f86e488432d2c39943f78d6a116a1f8c0691315061e173818711d20cec14d8358872b0b8c0bd803706b5028e3a280a30e9215cc2f88395096a18521cac2e10be215cc30a831106ff20a401840a38e8a028c39982d791ae16620c3c35b06c20cf403c40a381461d2c32885fb1466055e0188627165202c2051c0a302561d04194862d05620bb40ab8a2b0da2123c2cd81870e1e0b5c0f185170687110c39d42f5881624120c3c03705ce05ec263835b002211fc4c8840507e61df2051c329025617dc158820108821c3c4758733165a23344db81570dc60cac3688a330922167c05182f5030e1a545ed431f96b22a02136c4911579088e38881b1818e1cba0b0c27104d9040618785f71622088c080411b82ce1ac205bc5f7016d01c624480710062046c3d987d90fca05841d280d3146e2f343c480c701a202fc38e86cd0306005c3e3879f057e042c3298b67131a123c191888f010e26dc3e28635036209bc1f241618fbe2e9c0698788823700c40b08a4b02361ef4069823f974e1e1208dc75f149612243d8811a82c300c4069823f0f0a0c7c0b08c24863f2ea4018426b85222352122c1c1139908fe3ec80d3091200c413583a50e7e213407e80d1017e159c15482c9111e066c0d2823f0df2149412287950b42273436e426b8062034c3ec843704d60c7c07e8ba710010c7e24480c715861e441b5867b0b420c7c3c9832190620914447431f8aee248a135c799100e20545a0840b018e264a0e9c01f0ecd06e621b8722828305041ae408d8b420e1435b86b50372231c2dc808d07e219bc19886c2837315b42be8a97157a187a0d4c1a9071e0a3c2bb8b410a9a25140a587030b360e542dd4163891e1322038c0c700e103f621b878e80e3058c0dc87d901fa12240188071074a21342b380d30f322fac1fa85390b7e2b5c2db828f09ba166c3a780d1086e1e3c42c834503c620fc4d6878280e31f6406987990f2615dc56b87150fb21e645a584e5086e01c43c787830816179459b41b981fa00c40c787c7032e21342b385390371065e300819683730fd44ba85be832f0e943d4418f836614d40b5c577135d058e07e803101a61e1461281610f7a14d40d98a330f3618044268567135d058624483a50d5a046c270840d0912132c3e3879b16be18ec59b414b836613c208dcbcd146e1ce207ec489006203f408d884d0a72052c51b87bd04d6159c40c414b823614e442685670062034c3c2814b179a20643de414b8236269c0698785109a122401885950e72103406389cb02b61c6427086730ea61f1c3cd82bf16be07cc5b384a3068504de1fb85be823718041d2879b04d61ef4082ca33006103f6244803702ea27ec35689130bfa17fc07e8a05002e034c4e08a33169503f6244862b124a0f6426480bf125204b2057c609057e197a018c16b015e1dfc01884af0eed02be01887770eda10dc525406d8ba6138c3128b770b29001e23088b5000d00c601880af00da21842fe85ff11ea0412036c06d015e28941628b3b0ed604dc03680af0eda28941628b3b0ed61dfc19183390f0217ac0578a2516662922057c40b006201b439880af0bb61744294876906320c2c3bf876b0fd62cdc16086cf01960582057c7310062) (ReplayFast.packedGroup 6 0x2b6c0208bb316b9082e070880708fa0f9440a873f13b908160f482b105b623fc1938323064a166c0f4859d02b200c4105871903c208143248313101e2ecc252873d13921c8c00e871501c61c7c0c181e68417056401880d901c2010410582050626203c5d986a884171ee420585e3094a10ba102c1e10c92129425386630fba067e38780e10e8101ee331835c8003000424782050a46067c021807b0b8218bc40a87c304130b8c5898bbc80032afc0004205870200042528abe833f067c3c2820500860e040bd819f0002104419182090f3212943eb84c70022180c30283cb142d08266158000840b067c1c0800103c230ac3cc419f80860e0400081e90a5a2614018852318562afc25288310f860fa40cf80371035067e0bd819f1036204c2f184a512e6131c008844f079629b42c2860311321f5c32184250b5e027412d419f905e135c40a87d70bc619b4252842506760d1c3218011012616bc44b825c81db029c07d40818f5a0ac416d404585c619b2000c3810002148c29681e9008a082c14780ed05160a4c10484110086211c09d80e308b6067c1028878808b0e0402180f103d214b41298509010216f41c880450d920f0a129c52300020e041478031040a1f043de858b074a1402102c043070205ec0008523051e03b41438411064607a4296835d06ae00dc0f082e310361e5c21989b908522b62076c80510021ee407683a5011700dc312400183d214b4284808b00020e4c20881e90a5a211c09d80810a12010c078838104a60a2c33786b7040a0a1c0bd8323070a10a44478ad906ba0d5c0f082e30f31094e04085b90b7a15e41c883fb0d920112040c2930101000602183810a5a07a40788411108e04ec03d84d90b8e148c307820904160a3c1498773051600c422d86810d0e094c0738001037620c44c383190e820bce23e865c84a714b40f4850904160a2c208884702760a4c22d828f00620a1c104819b011601ec2e084cf0646148c1c080430706038c214819f0c5e0bcc0eb83cf04a61f92179c793102a094e17184ae83af0dcc3d884fd019a2f8a045c52d03d210442848847027601ec26c85c1099e148c1c087b90f7a0e0c07184290f6618bc04582090416066c1798a6081171ecc0eb85b90b7a00742bc808b04a5075e5308435040a164c3c281d705e70dcc3d882f28a2f032c3b743cf8f1e0e0c3c4438183d214b403d85230a12211c2e0838101b20f3c55f848f0c5e145c45488148a2f14b40f485090702211c06c83cf00f6170455f848f0c5e18ec02180cd0a2d18ee45487c28a2f01ec2e083cf157e123c31781e90a5a211c21b85c7008603c421f8509070a1adc34180e7014203641c0885d0196178c3cc87e50dba0b2444783e90e7e0dcc0cd81a5103611cc211cc2300610f3e0f4852d108e10dc03d804301e21424208813b099e148c40080cd0f1e223c0cd83ce882314b457943f9900a1cfc3f143f7818e1d121e7c52d04020f3c13382930cde1adc1c2838f07ea152c3ad85b6879f2ae42de838507f21adc3388044852b031c39941818bf619443f982e306b60d6447481690d722952021c181008607a429680e1108d010e0c084430a5a07a40208a7700f6142442384d900860e1406f828b07ed087e23c8a6c8087010c00e8aa083030a540c0872b043e1c540f4852d00f617044c28397139206e648c85708303087c38a85230e4e0f3c38b807b0b820aa447f8323020a0804174871903021cb40dc8a2d0c5d060608286510b4e0d6c1ac85170caa06021e7c2a911fe240c19480310e5a2c5438c421f8e32148c393821f0e560a5421f88210e3a102c40f837308be079c03d81c70b8225fc4cb429583d214b4423850908461c8c6158abf094a1cb210fc1b7043e148c393421f820a10fc38e85cf103e146c1b981e70c42071c4e241b7843e04140db82950c7610442c483cf10be1cb40dc865f099e176c26e88950ce5197e27e83dd038e076c3764411836e18ec10f810513a6160c26f81b907ba102c2ef82bb0dda076c3804295836e087c31482950e4e160c39041b7843e041423987f3052a1cb439381b90822197c38b82b916f222540db84cf0ce7293c388465f820a06e439683bb0bee0ca432f89bd09ba15041c38708852b1fcc14a463b8e4e18ec3398651052919ce15c821f1826125c14ac72d052a197a31dc7270e2e18ec32886530e5918ee10f8b7713a62ca4018863b04d21c4210fc5cb043d0a561c78295020a1e440dc4295975a14c40828437011b13442d0892f104609b41c2808d0d6e1ad434f87590b6e16e41fc82948cbf22ac0824653820a22ac08281b908160ca42fb82550f221c54541864f8e2218ee46b81e6843f0e94393821f0062180438b85fb0e5a0ca450483bf020a15dc298832b0dc62efc56082910d79087e504858f043e1c4414e863b0e1e242c0cd81c9111e1c5231dc7110c021c5c15885d70c9e2b1431d464f8562220431dc9170e29087e31d821f0e3918ee08281b90bf61cb430087170bd2174c1948a83070e26b431881e30e49087e1d285fb0e5a180438b85e90ba618ec541821e8c770e3c100854c8c6b2ca45ab45f5905e1eaa082c635020a17d439387ab08f62824315858f018200c4044886c8c6b00dc38c4105820a1c522ddc7e714cd0ffe1ff84cc820b16ec31585bb0bea189c5e587271412))))) (q (q (q (ReplayFast.packedGroup 6 0x2744399803f0e6a17c426e86170c2a0e9c22f83c70d8e03341c4819f05622b6c2b482db08d60de40f184450fd2280a381c1e104ea181c16786be8dfb0dac20d46f5932e08b415f8bf909a60a8412c46d18da21b9621f873a8da31b4422886d788821c3a349c5d9081a103c21186e70cce0e4c1e18a0288a303343998373019602ec48c86e70e6a0714211822d08a21a4a368c43f088210dc39d870f0e82033439f89630e651b3e0f181e90d6a13742a085108d970aec3e8422182f208841c5468b881a1a2a2c5c48d0e920e142c787010b1603921d3c5d30bd2181430186150fea280c2b384fd03b60e9a364c40b0de1073614e81cc808b07840bd80448d7f0ce430381e10fce191c35f897884eb0ce40f082748d7f129c21346b782c6254a35ac5e10bca1d2c359c12b0e811ac6221870e87c704ac3a085e50bee1cbc05184dd07c50e060f186e9136e0c8c1c046a587fa133231ec62d13690a7e3cf829f0e75108e0e2842281af009c06b411b88fa046c31e46a38c4e2ddc2d3846f0e711a861ba847b08351a7e2af838509f91a562af81c90ec11a4e310881e8d17175406a86631295079e06681e68b8317f42e0468788f21ce232bc22d172118d613f84f887a720b432b43d18baa106c4788c430c1a0f441e9822d04bd07fe1e883d5083500c60ff8030837706ec0184045808a00c20ebc1d7006108f631a8030832b08f40ca41cd839a00c21e6c3cd00610f5e1eb80308d0726540184681847a1b2a047c08f006119fe5f18030848f08f41234071847a01c2036c23d00d919ee11e8a228cf32d4c01845638ac600c2012c025006119d611e8b3a8ce72f0401846718f7600c202ec05d006119b642980308ccf27d4018445588aa00c2048c09100610eae11e83aa853f0a7c0184665926e00c2331c92d00610a5e14b80308cbf20dc01841dd847a077232ec743006119563df80308c77268c0184621923600c22fcc81d006117ce394803082ab08f40aa45c1965200c218ec31d0061167634980308b2f200c0184275847a09d224cc499006116565b480308b272f0c018458f976e00c22c6cb49006107ee0fd80308b1717e40184587971a00c22c2cab300610ed611e83b48a5b1f240184509914a00c2101c2030061141e5cc803084ff09fc018422f845e00c226cc9ab0061135e45f8030821f08f408744bd929a00c2259cb15006112be44c8030889f2a6401844338cca00c2214c9f30061109e331803086f70dec018441192b600c21fdc23d12b90fa645c803080bf017c018425184a200c214cc2990061019e11e8066846308c401843e5847a165a1e7c58700610f0e2c28030877b08f42ca406180c200c2116c22d00610a7614e803083bf08f40ef42a5847a0a921cac8390061097e12f803084bb0974018406380c600c21c9c58d00610e462c7803084b30964018426184c200c21c2c58b0061072e0e580308387070c01841d983b200c20e4c1c900610a8615080308707178c3ff43818c020c02193c2e50cce050c15183ea84af22b401841ed864607b41f54237894a131a075c4d70061003e2448473090a11ec30080070c42003c00982bf046e005a007c0cd019602ec20c800f06ca0da43778257109203ac42e425785ce17442f28b910dd220c44478315033600c427e829d04e103d6474817704ae001c0b48037030e10fc21b87db08160c9423984b101ea21c2115c22b00610c962058ac3017600bc1b142578c020afc11984d2830f19440c341ff84ae26dc19181ff13e605dc013888c84e3085410b80530a9109be1378271136d0bce2a384b28517095c01840498bca03a41c380530a8a276c024889084b7168400042538be61afa102c3e90f8506061798030825f02d438a400980120104102818104a60ac447f83230002166c21b812f018e1d2448c88b6825f17ec328812f0fb21d02129c1810082031c39b4181801201045ac825310f208142fd804100120ac447f83230002166c0c08651025e03f2129c949041703343cb4205808207a44d682050e962d640f489ad10f90816063804183d200244d689330082081438787190fb21cac48c80d30e290816220800880830024020818588821c62020c00912920104073c4410e5501060208009056223fc19180010b3617ec328812f1041010600481e9135a24ca004c2b111fe0c9c19181e905b626b4000859b0a5a007402082050012206c01b85f480130ac416d89ad01ce192425281850942129415882db064a04142fd8a7701c2217c3138b77097a22141ae8587050e0024018420586461c6445d87c101c2039c2fd87d70f71061660c872a808300740f482b111fe0c8c4d68185040a05ec020881b006e0e543d1879906ba1ab41438add10290106000859b03d226b415888ff003a0614102817b0646039c02086491206129c03dc07b0061081645d87370f82039c24183bc830b2d640c241bb903600dc22a4185803a0ac447f832303d226b402088bb10360e543cc4041803a0102073c86f03c21f02020c0410f8217ec4f5404183c203344fb8796803b0ac40f482db000214b42f8804101e20814189880f11da185456d8159176616d44e486a70cf2081c00e867f0d1606ec001818501ce141c21385c8840b246406388b680830ac447f832703d20b6c4d6832505da000429682050e5a082c3a58b17101e) (q (ReplayFast.packedGroup 6 0xc4c44d400f8e6e00743a28531001e1ccc051874b008e1d242b981230e5e035c0f08269008a0dfc09287350be20104309845f0256055c0728349046e067a0abc1e10c92166c2d585bb0b7104ae091872f0e6e003c39980a30e96035c00e874504d2011438784a5087a1d02092c1e10572083c19c81ef0456129c3f3807a8247003c091873281af1cdc0078733003a1d14134837f05c61b5a023c0a30e96003c399801d0e8a1cdc023812304d21cba051c00f0e661cdc051837f02561d04205801d0e8a048c3978bad05c61c3c4c98342814700743a2800f0e66048c348872e801f00743a2800f123e1cba023c5fb0ca2055a007c01d0e8a1cdc051873501ae1c3c173800f0e922a8c14e8665016210a40bd88e9136a08ac30387d505fe13642e882c110d21b9c326804703960a0410a40b186460fac1a787c501b202c2007c73701ae1c3c00e80a30e6a08043a285310c02061c4fd874b02561d04205800f09de18a419281b30ace09bc2f940d7803a1d1406b82a9153d035e39b801d01461cd406b8323067204943a5812b055207b43a086b5081609542f485eb13f61d2206bc0f1031e035c112412581e2063c39b801d01461cd410087450a620c8c19c83eb0e96021c095815d04a62efc15481ed136e1f143a080d901ba102c378873b07ea04942ba86a903d61c7a0c7c737003a028c39a82c50e8a2c0c5a083170e9218040c789fa844b1cdc00e80a30e6a1d1414e82ff0f9e08ac118822d044a175c16086e7088227ec35f874906f61d2c2b9812b13421d0422f8ac2844b1cdc00e80a30e6a0bfc11887450fa60c0c3a586010c161d2450185731342117c484834281af03c439b801d01461cd41628745044a175c16082bf05f61b9c13389fb0e922a8c06b4267803a0b143a2826716822a8c5818749031f144c3c8818f0e75099e39b801d01461cd415f82c10dce0bec06bc29d0396035c14542258e6e007405187350e8a08942e586b516820c04115844104cd09be00e87450a6204ac56b808c84cf1cdc00e80a30e6a0a743a2853109a2208c10089fb0fce1d2413a85730e962ccc2d08265866227f2112c0f110ae110439b801d01461cd4112874b02561d04205842f015221a2112c73703c22284381419584de16e41328267136d04962d2869d0b7d048e16b873681cb1cdc191833914e21cd2058c2e7108100760928735003a1d2409180b101ca0e9439b89fb0d5a18a432885670b121d2c50186e3065611141128195051e14ec35e42258a4a168411284ba832b048c00e874901621cdc35686510e9604941f18734824b00743a48123016203941d28737032a27ec3a5812b0e821cfc372412381ca00743a48583024a1584091873b06e6254429f895f0e5e14940cd828f0d9e081a091c737003a1d241d285830245049600e8749074a160c18881250e750c4626f801d0e920e942c185650b36254429f80010e5d049639b8123887e022a072c01d0e920e9439b80eb070a14a40728123090a137c3338125069a0d4c1bf8733074e1cd4155891d06210e9e26c84330dcd0496092872f003a1d241c283a50a52039426f8667090a048c11786e71296030439983a70e6a0b0421985df0d561ad21d3c311033600743a48385074a14a407284df0cce08bc37380c1118a1cca188c737003a1d241d2852901ca03ac01b895f06e61b92092c01d0e920e9439b852901ca137c259874b01d600dc1c28201091a0a742c585970cba254413087350b42149439d87550dc60cac1fa80870d3a16f200ec41715b604943688737003a123414e83110e6a17c415886170c2a0f1c23585670892245412c43118e6e049414e848d082e2b6c18886d1074e159c2bc825904561f9c13a874b0bd614ca13ac1e112f1007609283110da21cdc397825b003a1d2c39a81e104ea0e9a20bc1250622183c39b84170e6a12d41bf82e100121cba20bc12506221b4439b83a70ace184420b8275091a0a740ea846104b208ac3f38979063a1d2c228c323166509d62b385250e6e1cbc0f4800104b6166c2da874b092e081c30383390fae17340cd82750a9613e220bc3a70ace0c4409286d10e6e07843a58b3314860c8c247873704b604ac3978741091a0a740ea840b04b208ac3f384290ac60e2c438884910ae1f3a1d3c3110a4a04943688737074e07843a585eb1666168452185b9027e099c12d89fc874f0c4429286d1074e1d2c2d08490874f049436887370c0e0ce43eb8741118609d63a0845111f5049618886d10e6e15ec3bc87350a4a09d418b873305720754397828f0b7216843a581e10c0e0ce40f781250b3109d62bd87790e6a1b4439b86150c36234c2f4845f0e96078413a83390fae173c3a0881f11850c46188874b09ba0e9c20b867d068a1aca33ec2bb0b31105e188874b0e66274426d83a7082e1774206840f0d26198c3ba441786221d2c2f584dd0d6a289c2ef82c10dce04ac333837d0e82159c33e8ac2874f0c4426e86b50da217541d3873313a218243058bf9140611e4561881f07121c242a1872f12d20e4c4ab84fc874f00fc39d80cd0d610c4635a86d10e6e1c0c39a89d10e660e9c18884170c0a180c3fa84230b31105e39b86d10d6a1c0c4e887330e6a0e9c188841707260f0c501840d0d96166220bc0c10abe137435a80d509fa1b9c20b86ca874f1b4439b86b50e06) (ReplayFast.packedGroup 6 0x46e01788bd038e230428684e680df138c4b0801d00de18243cf407f8716110c220846d0f6e11f4007847b08be00cc01284430fc6138c078807f08861f8c304801d0f3d01fe4b0806f86320c4c097879f05720d12019c4430882078401984a500de05e41c5807f023611b423c87b68237078404d84c7084a1f9c2d5864880ff180c2d4838280df110401984a50bc6078413a83f10baa180c215806f08f20032037c4c307fa310a019c441087a03c4425803314962012019c43d01e201bc097803312321e92037c0f1109611040f0843d00fe0cec037894308f6201203fc43d0882078403f846d08f211ec442811b100901fe078884b006611040f0894300fe049430284a1081a117406080d3022104960f780f1109604943f641ef887a1fcc402844103c203c442589430836175400182ce824b10f43f988050882078408dc003101501be21e80330f4a17c4078884b0882109419d84010236003c189800311da00fc40040338882078421e80f10672181c3eb884b024a04bc0f787d5006602bc119894308da01ba14dc57b0bdd07be0f0860706721f5c2e885dd057e0b0432383f10dd60dd401784790972008c442839d071a202a019ca4b100a07843e987d503de173c1078aa307f6200401988f3103d083e11587e7063907be0f0849704fa0fec35f4125909604940bfc0c101aa1baa092c20f067207840578233128605fc037c479002d000e162843d0886110403780130576000c01281e1024a17a42f8829b0672107c0f780d310d101be162843d08861104037802503c204942f485f105360ce415c841f03de228425385cf11e623c214dc7a504ea1e7a037c2c5000617ac21e8441137a0c8c037825b06461d74194840b01aa1d4447886d908be11b423c823b086501be1708677018201bc47885dd0d8901be22f84c10476010e14e8356800703c4097843d0886110403780a50bd6168418d81c3101a010c0018757033e1d82092c0f1025e110409285e302f20e2c13a80d507e2180c3f68ac308f203045058364824b10f422080f1024a1e940ac829b100215cc31c80a48537212c06a80c1033e27a2092c0f1109611040f0843d06720ae41b6875d024a22842bd80890b9e2d44400406f8a4a17ac4de88d3148625842bc8447027e01ba13ac1e10ee109be1bb84a284531e5c60f8782831f0b8c1ad410385de0bc41148103031d099e3d489591001095641382f70bca0e22127c17b12ed093623d8c42846f04e435e422585ce0a6c1ab42058b7a1b4c1024209822e11c2102c3f50fc507de42187de83d7072c2ca400389d21f2c309845f11da14c4307863908ce0c6c234831908c61d443a782b9024a035434580cd004a03045ea86d9000608b437e8a4d147e021c1f584d3015e182c1e8406b86d6066c36040038bd61c44198849b0eba01ac001857f0c2611a4052406b881617b42b7845f15860dac52685350a3e264c3ab4003866201ac06f85eb09361d74205800316661a9c34681f105b9000e0c180030566135447885c908be10242f6861e83b7110438841d382b21d420ddc443019a1c420cfc3730f62108a0cec4370eb9063e1d48698830f1a1423f846f14d214bc3124175809a03b41274161853a0d820abc161027e27f2095c97d03020eca072c467018d0176007894b11f90096072805d004a21bc22a4025804a1e6409583e7106104ae01281230f31017602e893282330e9429440db87220f7a02ec0250f32036c3b3805d123e205202ec119103600943cc83a5025603d40508529001e236c3e1830b0f5e017405d84ae8257036c3b380250f3225ac08c881b070a04ac3f283730a2e161433380bb0db904ae08c87c3087e06ea06dc0db01cb046440d40db81ca036c40a40e581ca04ac43786ac8257039423d412380e2020c00740e58246039440a41238232206c06dc0250f32048c06d80f5862a01c400740db81b6031e063800e81b7046440d81230f860a7417380250f320c2c3d7812b01ea0d5c19180db07d504ae012879902460c2c3d7811910361f0c14e82e709d20aa40958157123a09c20abc12b053a00943cc81e30dd20e0401882c1057e00b436e412b80a60a7417385450be61a0c12686dd03ee23a40764123804a20c43cc4119804a1e6415482050591039621f82f30fc9035e23e800e81430e942448528804b1f0c3f7876701ca009405087af001200fc4ef40a18fde1d9c01280d710360294072872d0a760284091811702320ae402e868b0f4e207c4ee4123863615ec1478bb315b6232c22985b90d4e06743708a7703d20f6a050c7ef0ece0394396853b01ae206c05280250abe071c0ed831b0af60a3c36e84530142067208cc441019a1cb206bc7c301ae0396104802481af1cb406b87c3088200da06bc025074a189c2d388da804b03344ef8815004a1fbc0e940a581a6003a012c7c3004a0294396844114950296171866c812b05d40074025804a206c05280d5012902963f78767071e14dc0c180d305760334007872d0ae6008458b868b08360dac3608ad309d629340d7846908c604642e385c5014a1c7a04ac0c10db9009622f87ef0ece206c1c78025001e267c01080950bd22c5c0cd82b901aa0f5c06086dd08da198a012c02500e61eba051c72b100a30043d64047855a1d441708782808b0ab40d682cc80830b9c435874e803b))) (q (q (ReplayFast.packedGroup 6 0xac43cb81d50f590d9e209861d06cd125e3838805087a1caa249c88317e1018602f806107d6136438d82c1021226320c8c3cd0c4d054e312862b156e17f43c640e98196054c3c580e90bca20fc2728190891701243c844898ff6054a243c5d5163211e446c4483823a0b5c0124481823a0b5c424447f85720ce44d4447d85e20e0a23bc001148d11d6000876488e30134232c33d06760212230c2ef05ba270222ac96d111d054e36481530f15114e173816f06c10f1e1e3862a88932a443a94431863602921bac2d7023a213a0dec05f001d052e1ba80ab06e61ef41b58c030fda091c0558307086208b437980c10f0a052c5928718829710344f1848f01560c0c191814b0f822b8c4a98202815702ac0de443187e202fc379414b8c52159c298814b09d614bc26784d1107e0d14217c43d0f7106ae3e089f903551096068894a883f159c2bd848d09f1105e05f80d10de5105615f83f10c12312a204c55b04c10e7e1cf839b00a2101a1f8c22d0466042c18343e7820e0bfa1f1c43b0f710f6e2b3852f15ee0dac02d43a78862054e0a983a682e7166c1c0416789c60dec0128519023a0e22096c1070212042c14b82330de6012c03081eb010a05cc200809e822f033c05e86f28137131c04d81670109019e08b806680cb045c0324113822e044a088c1170221003e096800e82cf059c007417382e6003a1ebc483001d0f46240800e82cb0594007405f80be003a030c061001d049e093800e8187030c00740d181a2003a067c0cf001d047e08f800e825304a4007417182e2003a0b7c16f001d0f36244800e817f02fc00740bd817a003a031c063001d0f26243800e878f122c007410b8216003a083c107001d0486090800e8213042400743bf8c5a132a1d9c62d0bcd0ea63168658874f18b425843a18c5a16c2012c64300490e1e32380248707191401243818c9200921bfc4a7004907860f0802486f716a401243778956009219fc33f00490d061a08024867b0cf4012433b867600921b6c4a900490d3e2568024869b16ac0124339867200921a1c64100490c4631f802485f7194401242f18bc20092177c60500490b76301802485af178c01242cf8c0e00920d4c20103510b36356868085670e94351412b876a04aa047c29d011d00ce1d2803284f3071437a4275838a18d2126c5d10c6d09262f58630846b182c20a41a78c12069a077c1c901dd08ce15f8662844313742ae409189260242109c94b117905e626f8178806b11bc01a420985721a2a074c5e501d1000e22180028407128401241f98ace281a0c1c4850ce500d601b8212800b080429881830be613444ec8035000907de51481f083df054c07d41a7846226ca08ec4a500490316062800e82030b9c06480b911061b7a069c7a906120a72018c1e30dd200c2038c8310f2501663de80370c4e18ac2f4882f00b2003c0388391079e27042ff847710621e4c06982030aa5034e3d4840d0e2501c6038800e80b300dc4fd882f0bfa17fc0cb89c106520efc1ef856707220a3c318859f06520ac402c8101034e0922038c0711026034c4b48792821b0ac402c811d0cb503be14e828a81db08d4086407589c2071c449404f80ea100402783a101f603b41c380ee83030b8c2a841798786199a092c2790ac9028621b880480ff0824007406f88ea003a019c7cd0b12160c12640138f12000c38e800b90620c6406340038f6600cc012844100fe11f4007801308da1edc22f800b0fc603c4425806f00161f8c3d9844100fe11f4007845f01e22554001812e80ff1ecc078884b014204bc00587e300fe000c36340ff893e287c22e40a180161f8c00984410f6620c418c830d062e003c3cf83cd040603442c386cc80171104078884b002611ec54980a1074a102c017800b0b66029c438849f1336022c3d9400b874a11ec07884e100160494110802504b61d5c46b87b2814301c405040138f6603c4425840b0882046c3ef847907620ebc019802501fe1f8c0bc812f11e2034c009889d01e211044258033004a03fc3f18179025e11e420588f105760ec41d781c307a2203436386630eae2a0c3cf4013801e0aec00987e306360c4c0e1879f07a2195a0bcc40b023605e418c830d062e003c3cf820311c105e62f5817881ff03c4425840b0882046c0ff846480ff172c20580f100fe0e2c567407f8b96102c07880ff00fe2b3a07fc0f10b96102c2218441006e1f8c0c0800f01fe2b3a0c0c47d01a604bc15489190f3e06045d081f681ff110c220807f006e1f8c0198025081603c407f87df023607bc22f846d00de1eda0f7c4410816110c078803300fe00dc07f87df004a2e84482879e823711e447340ff8fc600942f484e90ae623b44d0831906360c4c22f812f0f3e2a4c43286090c16070c1e8407f8bca102c221844100fe11e40ff841b06f20f2407f800f023611943f1411b888211e426687e708861f7c1d883af00660094078860f0c1a07bc08d890d0b3615cc24841ef866a266409781430a99046e3f385e90ba614440fc886511da0c64097407f888603c403f8a9317420e943cf87e30236003c0698919025d046e03f84430882046c3db849f013624e208dc11700fe0e2c07884e3023604920bcc8ed0fbd0496363840b005e13c41a2411b81e2110c1c585e50816175c304855915261e7c08d8b59025d) (ReplayFast.packedGroup 6 0x2943c24155801e04862b98a5c821b21bc3d541098f8221bc0c3410185e20b740b34071859e0432013c59b0905006e14183410109003e00d8793004e204c007831900e101ce04a81e106720d6a007c00f00361e4c0138813062e01c2007c073032e003c013863c80e7006c3c98027102605543de807302e20594042842702de006c1f5822b06b20bfc084812105d207ac20886de80e7009c409801b0f2605540cb87bd004e204c2ce810100e60fac1a3845f00de0f244e0805f046209cc12e41018f7a0d740808427045a0f9a0cbc0271026006c3c981550f7a0b3c19c84d90201047e0b88165010a08ac08f82fe820f0d841ad807b867a109a007c07b001e1ef404a801b07ee040411684d9015e0bfc30581071382109c031835708220ba2080c0bf01a21b7a007c0d7001e1ef40f08095064601cc3d480c70e4e009c40985eb00361e4c596810080e70fac03982f90379055648c87a8801f003c03dc07b0f5104065778a49100101ee0138813003624643c9400f8f7a025400d800f01ae01cc1f580c7063901ce0de810b0212034411986de801f025430586091382018c1e8800f05f2041c03d405986fe109a014c3d710de29aa013c7bd00361e4c0808083004e00dc220810100b2009c17d80370e4e01cc3b08437100204043008183005201240aa4029853a14942d0813306460cc4197842913fa05dc4748567045600a2039c10100361e4c039802705f600dc21b825b100203a40aac43f0fbd053e2ab85550e15043615f83f08203009c01b844107ee1c9a06dc10b037a003c1f5825105fd01ce5ac87a8804f009c393844101b5009e00d8071004e001c3d4801b0f260c2c03940db80361e4c15482c901b6006c3c98309062a1ea41eb8bca81a70ce41c1402780361e4c22a8027079e0e4455b89c080e7006c3c9800701a6114a013caaf004e27041e38a3500b31ea400d8b590f25009e2ff862480371ef4013881300e600d401b801b0c4a0f7c605401b832e01643b0814f0f7a009c4098073006e0b8433b81550f520c3c0b184650bee0404393832311ae00d40e789c10bfa155c31389bd08be099c08685e507ba006c36f41cf832e01643b087bd11ae21920cbc02710261ef4039803701b700d42e080db1381016601388130f7a01cc01b823700b2189c5e5862b0bfa065c1de830f124a0f640e74237804e204c039847a83bf0f5c31341558c022f2c0aa8a34829f1ef446b855280e703342208726804f009c0668726804f1ef401382e10ec214ec3de802705c21d84039832306960d24220814f0bd60924319859b091e092c4de8139014a077c3d483eb046e132422f846d08f226844e08567034d08de2008002829f1ef4039832306721ea415889111002110416c80d906e901ce11b844100e50266167838106020e1c2d782f080e71ef40528335004e01cc1a887e704c61ef401382e10ec2053c14c87a900120d341c0811d01310a6615c833e829f1ef401382e10ec2183c14c40738f7a029419a802705c21d841ae8287084e0cdc09c81df00e61ea406a80c10dbe08b417f814f098d0cde1bf83810b3600042de82f107de0e1c264847908c108de19a87bd004e0b843b0857b051e1de43d482b906a60a3419b8303046e0b3a1a9c7bd004e0b843b0828f0af616e42cd87790f520cd412582cf0906026219bc5b90b360a340a4823782ba08da0a4c2cf07020e0c16b8148866b110401387bd06a60b843b0860f03c204e412580a505330b4c06a80c10dbe0a643d481df8652077a14cc257045a02bc14583d90b2101ce307845f08da11e400e89c100e618ec3d4424b8bd615ec2188614831714942d086d2804f110401380a481df26340838084804f1ef401381e10bd603bc0a3c57b06361852077c0c101aa154436f4099887a2002013c441004d02460b88084804f1ef404c809d0646009c1b0859d05420a743d484650ec20ac44ea81df0316070c2a9402786461ef404a87e702fa051c19d83350f52092c3b0869501de024401383d900c9092e3de87e704c602540efc313056217ac4d68615037f07942b58579020502761ac835b05321f9a04cc7bd0132027433b835906b60eac04a86b90af60c6c30a88d30bd20e0a04ec7bd013a0ce40ac87a8813b0c8c3de81bf07d605f411d836108be027435b41bf8bd6092c3d4418b81820b5406a82bb0dbd058e0be8ab08133174416a80990ec203040df40998132174416a802d0336172c10081df03160c8c3de857b0ef20a3c50d87a90fbe0fac19b8307067210044a9817d11e6058a04cc5d105aa00b42e587bd0cee0d641ad81df013215ec3bc818b09a61ea2258c2a308c9073e04a80bd099224a400741bf839e06fc36f4497859e0d04258433f859e0cfc24b44b1820e0c0a014c25d04b200a403241d78a2e1ec40eb81c50cfe199c257c0bb0ddd12b616e838689570af4509407381aa0aec15e845f0dbe2b9c039871a89530dfc03c44a7823a0e1a10fc46d043d1026204828a894b0b0415f86ee89470bc41bd82dd024a1462250c4dd05e221d41f2837b05ba143c2418388854b0e0c1af834d0549126e21f87e2892f08ac18043678eca1f8c409836705e613743b287e30a8e125a209c88f0f2d0d9e40987650fc6078c1b3880505e61cac07084130f810d9e40984dd03ea0d9c0f186f10f820364209c2db1282)) (q (ReplayFast.packedGroup 6 0xe34275836b073a0fbc2db859b00f611942038383090a24fa03dc17700f505ce458809f05ce0b5c20580cb02e609c40c984ae82e70b5c45882fb054601e42328172837b248400741b382de0b9c17d835b0962114a0d4c43f0f6505ce1a78386813f027c083871882d7003c0d9802102d5027e04f8a91001e08fc0b9417d83c60b7a0b9c0050882001421b8719018e027c54887850f7205d404f8173019622c40c18a910f0a0aa420582d7164a08cc26c8b9d06da0c8c1e9417596b21e6a04dc3cf013505ce002800f020e1c6406687850f822bec0638718813f027c3a9416d872207aa0a1c1830c4a2adc0f5409f813e041e2208004813f073c38c409b86f6069a049c00f105621e2022c34d08f900a60f080930952041a008c62516ee15541de4005802222c400281e10f550086298800e8023003c00280450022078401080290136027c58286770f2d027e0f0809506b5026e0148021000a011400881e1053a197c0838671063e1e5a014c021000a01140f0802782c61192010c011001e001402282e10f2e00840138b05001e0014022801105c20b9c01080270f2e00a418f409985ae129a013c1e1004e1e5c04c807906fe2c0c04986750f5902660f08106804f0a7408340218022001402282e10f2e003c19c8027063e0082013ca330f5900860028347069211941918011008a0b843cb82a905ce1cac0f08911100a0474013840108861f8a00dc1ff152900460088045000a0784007809f003602640108763001e14c40088045000a01fe0f0809b06bd008604c809c8037027c0f0814300fe045418d816d06be05ec0be81a900362a8c010843b0f1d05b60f0853101370a1c04d4115853a19c203fc1e10286027c1738029154604ba014c2cf03c2083c18e830102da1744014807e813f14c40f08107050e0a7404dc07906fe0e042cd86d2808f0ab43c14011802200142328339008a07840234099840205d2023c00f02c6080417080470626087a008c00508ca011419c81e1001e00440b182e102e5004600281e1008a0ce419e84650676026408a817d001e14c42b98010804f017c264809f07a20844130828b0ab61642008c09b0022117c1f786130b6e17a4013411582c60b8403c824f02fa0c8c02f8079001e15cc14182290c26117c0de80a9022a0eec40483948507270c38a42298b8617c44c7421f8452307c1564099800a11940f080450132058a0d4caa30e29026600280450672003c100809902eb2ed40234099801e001402282e106220d0c101846502fa0cf403c8339013205ce2c0877915461e0a04cc05f013212e41e8809f0422102434d409987da06f2049c1e1059e0e1c2e8809880ff0784167820f06020bfc160811280f70b9c0ba404580fe011400281e100f6024c1c0859b08ea0b441a687e7043d024e0f081a908c901ee08e843d1009011603f804500f6003c00281e105061604551874f0ef21d4419c82b9013101ee007801f008b01fc0228005001e01ec2b9853101e20784049810702e618e43a8407b801e00142b983390ea217c430a831300f50a0e08e818f887a1d720b9c1e106ba1f9c14c82e90ce1024e0f08172808b003c2b9807f000a024c16985730a6e07840228639031e0e042cd85b90a460a1c1a68282831f01640c742d3801e14dc00281e102e6041a049c07f01e200140f0833d08ca109c0be8a63000a0cf421384650672003c2b981e100f618e40c7817d06c2004426383cb012611b41698409140906a60348002831f047421e87a4820f02541ae407f820e063c0aa807f001e2c14105407f801e00143b281e1018a0be43cb853711f20bc4168807f061e06a43f1430f82f6078434484c707fa080c53642f98f2e0ce415ac9030f59063e083800503c2003c15a871102f60be4062818f0636307c3a842f995461d3a15ac1070112003a142c45f050a1a22083c005001e0ad43b28155020e0b9648f8796843f0b9410f84c685cb0474101880508721f8c53684790d490b4617882dd06f60e0a15ac005001e01ec15a8059020e2ed438b410783c205ec1718106856b01ec00782d100f6001400780458a6e07842b98639008a0ce404e82e902f60ad2022c0450f050b46415874e856b0d740b9c287084e16e41bf8172855f078416782b9070e177c181837f0406103c08942a585e211941524145823a0dd40a284c685071f9c1ae405983c20ce415c82990fce0d7402c8098831f0ce40c7407b800a025405281e1018e0ba418e807b06c1099e3c782e5019202e45984237892e0cfc042410990561e12002c005001e0424133886f046d099e2fa8109000a003c11bc7c1063616040108a3d0c360dac22f8ac302cf10e43dc410982ce21bc084416781ae29ac084c00f000a1f0455181668037047416b82cf0906006c1c34005800a0422014c203070d001612e8029046e003c13380050e3109ce06086f2800b15cc16286390f360b3c06a80c10de6001426c82b501ba2622133ca91005109760528237846e1e14128c82b001d08de00780c70e321e14307857305522a7c221812b05a228f430d82af03460f12118c80904b100a6014875283d70f3c52340298052061e3e088b1021900a60078029039e15cc0c386390f360ae41758502839f003c0668186832f0c4c3cd4187923e1e12014c0290ea50556082872a805300a43e0815502cf) (ReplayFast.packedGroup 6 0x292c14e8259045a141c38d8487111103ce5778133100900ee002800f02ce292c06c8797009e0a742a2806d0be61f14198832f03b625040f182a9153e223c0cd81a3043205dc01d815f01e5059e0c981b9019a1e140b382c50369059e3e0847b03e62e943cd80050f660bd40b341f3809e14bc206801a8373064c00780c7019a02c42b9804f000a234c18c831303721e0c0f8c5f3028102c602781cb001e05ec027829d10620c2c214824f01620ab20f7c0371225064e0c981eb80060552030cb1900c1076e05f80d10e35072e3cb803708f62adc532862a8327072c00285eb009e003c47681c90e32055c0c941c983920b8405288ef11060c4c55541cb825e003c0a880050bd623b418c804f000615c20abc00f000a14c42b985eb009e13442d08b3302ae290a0dec0030e2d06e63c4800f0ae600144d0845f0bd624c4182878e836b003c3c281b19056031a0c9c04f000a05ac2f9817f81aa09ca0b5c16b0f3505f62268169874e10aa056c08504560bfa044c1f507d1013e0568005009e17ac044800e81f717ac4de832306ae0a1c0c540ad800a013c2f5800f11da013c0568317025d02b6002804f0bd6003c1aa80c6811310c4476404f801e02240b4804f02fa03ec0be80ad006e11ec166417d81121d4c056804f1522110c0aa41778cd6116c330868f03e229da0b5c95905ea1ee2056c43f011306c4056804f011203ee06c8764811302b4044804f149605dc3ab40ad809e00143e087530f660224010800f0aee02b40aa847b0ebe05843dc895901f61e6c2a28855174a091c0ad80d5042607d40f98a8f10f60e842e7851082c32b0c5fe86c6815b112402740898362022405687650fc6039c0278005086e201431e8049064e05843d640ad82d6076c0b58089009e10dc46b817f05c202b40cd82d50ba211040db40ad837a0b8446b80050042003c2bb85e5036e0574276826b099e1354056817d09161e7a0bec9ad065607da0b5c0cd009d022600284370042003c3d9875302fa1ee2027c00f009e05ac21f819301121d3a0c9c04f02d61e5c0028785087e00dc23d8bcb0f060e3c0c9815505ea25643c74193887e11ec01b800502f6001c26385ad0f0505a629e8088809f06c402740fb800a003c01085770b4213444ec85b902d216da027c16b0f2e064c097874f0f0a00dc3c4804100a605ec00380fb0f0605842a2804f07e5064e0c981b184d2003a0c9c19302d61e220c9c005086e0084007816b0e9e1e3c0bec08d091505de46b80c101aa1b320b9c6bb12a50586002832902c105a627581b505220f020b0ca2b0009053e13e83a0820f1c2c0a7870705020e8206cc2e10925027e35386ba804b0b5c177836d070d0016083800480230b840ed4005813e004406c8025000a058423380cd003a1c5c167833909b2079a0b0c0d9018b031458740d9800a110406c412183260a840f5842681b30094008809f000a003c06c81210e2a0a544a48783059e0ce426c81418176032c377411385e20ce4167804501a623a40a040d9804a001400780d908ce044c5728714822700943078011013e00140078afb0e9e0a740b08047067210a44748169067e08ac25282c105fe072c118811282c300944a48004823f0d7c1918465009a08540be80fa81b30094008809f001e036406387150e220a7408f81510e2d047e19c811f06ad0366012801101b2050e0dc8714823f0ce408f40d9813e0b9c0d84025800a1104008802501b2027c39580c905c615445f240ef88ca0d6a06cc005088222c404f82fb0022033411e40b9819200c605c86d8804b003c01282e5000a110404f8011004a1d9414e80050e5603640cd803101de126a018c0250f2e027c1738011053a00c413840ef8a8a1fe206cc025082501e617884e306f61442012c011013e001417d88b1004a110411e40258022027c17d85c1156e22c40c18a17001e009448f8142804b0b9c17d8161097a05dc232401f853a114a008c011004a001400f88d101cd01b606c80e10d92201200fc0cd003d0096052801e8023007c03c82f1013e001417d88b10c4a189c1ea806d00220ef41c18025067a112c1ee8345057603541dc401f801e007c077816b000a003c0b988870f2d05ce0b58079013e00140b9812e839f036407086c90f1d05ce3a78041087e05cc3c440ef801e007c0b581cf0f2e03bc04f40c382de030a077c0ef025d02460b2809081df1d3c0b78041018705643c182cf067208941ab82a301de030c25241cf8322027a069c2cf01a505ce45882fb05e2014c024807b08ca01141c388e903de021203cc00f039e01e40028173110e039a0b9c0a502e507ae232816506b5064e1ac819306c1073e04f800f05f622c4312856717ae027c0b9800500f21104327419185f622c40c8419382e211920b9c00f00f200145a084410e2901e60668173013e001400780790aee2d043c48797096e056447c8887050e1e0c020816f032501e6007851f02e6027c00282fb116215dc5a085490f120fd447c89d90e9e01040cd85bf050e085c10e81e3009a148423280790f1d064e19c835682e703340b9800f168223e43a74173819a05ca0bec0d902f905ce00780051682031c0b988d10f2d01e616b809f05ce003c2688383070e166c1a7850500f2078c1384173813e003c0028b410a3a15dc02984d105f622c40de819b02e6)))) (q (q (q (ReplayFast.packedGroup 6 0x6c00c8031086e013c2f9896680630b1400c8005003e013c007840b0bca010448282ad019602ec2f9836502fa0c92010c01b10f2006c0188021008e00145d6800e808f03340028019001e007c21b878f081617940208905008e205c0a040418032001400f800f01d204c40234021809e006c00c8005001e0104066874f004210dc14e8267009202344eb8133071e078c1918549043603dc21440498816007c0278005001e012448281f1008d00c600d8019003e00c41054021801e14d428f8019086e01f200dc01b003200140078089086e1c8c010843f0e3a1e4448f808c8037013c036878500360804175855102fd006e0078005003201b438c815d016202dc28f801b077e159c0a940b7803210dc3dc8791035101b605880b7011201b205bc0890c9e1c52058c01901ce006400f803188ce00c200fc01f0032013c00280b1079a0efc34240b18162007c3e08019000a02244d080e50e3102c600f82b680a70294210401f8112007c0278005018e2cb42b8401f809e0064002801f018e10dc39185e50ca615c200fc04f018a007c0a1872a803f014c0278019000a088c31e801e8157034405f86ec80a7031c029872a81270f2403789d280a700ec0078019000a17ac29b857311da04e41cb81a1051a20cc02986e306522b02044c441003101860308bd280fb1d3c3c780490f1101b600c8005001e1c5421b8bad036e1794391406383ca040a030c2e1089d014e027807d009e00140078697044e19a201ec06300c100c60028b21001d00ae173829d08520c8c1f5894f136d006e0278005001e13442d0882313f9006600c801b04ba00f200cc03d001e15cc0028b65007a006c049800f006200f400c80050bd6006c476810901be02ac015403d8062003c29b801b0f8200f43c2800f006206b423d801b009e13bc1ed85d50a0100f600d804f0062080406a80cd01821bcc17585508037006c063806c803700c4007800500da03340298573003201ac00d8a4b00a601b4018800f0ae600145b2800f003215cc1c78005019603744d0846908c600f40cd8141009e0224058403d801e14dc00281390ae61b0452084ed0d4e1abc2e3803d0cd61aec09e817281130ebc1d88089046502c6027822d0162097c05b825880a7013c018800f00da247c071401b800a003c036804f00a6038c2b98b650036003c027806d00a6038c2b9800500d603240c0821280d71e0c18988d28037003c027806d00a6038c2b9800516ca014c027806d01c600ac0a0822d0036175420682328037003c20d806b0035038e06681ca81bb013c10480d501b2106c0e1822d06de02c412b825f016f0a8403240b1809e202403b859081470c4c05b40778c1208ca015c04f01aa084c0e18209005501b60368053006201dc05180ab801e15cc29b8005009e234c4d0831308be11a423181a101561c5438b80d50426096c10482b9045a070c42a841b132606641b5872303c62df452684eb035e171c38f80e305b502ae0078573000a234c4d0846308d2117c189812f01aa084c573800504b610f405587910f4902ae42a804f0386003c29b81a1041208b420d819906d6078c526886314ee1c7a054c293026d01de029807701470294097407780da014c0078573000a013c46989a10626117c00187170e2a08240f381c3005708b400dc04f0836006c015825e80db013c02981cb02aa07ac0188005009e0354525825b00da23343d68487018212ac5b1871b05aa08b426c823309a60c1c1a5845700d1014e018803b923e003a018c03b0ea600ec027807700a61d3c06481810061014e01d8077009e014c3b281b1001d02262ea860b0fe101de01d8711009e014c3b2815700ee1e440c740778076000c3884053806e11ec55b816d0c5500ee0b3803b00a621e402980770c1e2e7a03bc05310e61f0423d80bb0ebe032c37980c702ea013c0028ba5015608b426c8391060e053414b8b89082201dc032405385ce014c06680c7009e001400780b104a205040448bf507d100ee002803b001e028c2b980a901ba234c06fc197014a29fc3c140dd800a183c1d4800f0ae614c402789a108be12442d085f30f0a036606a82128153003c05185730c1e001401d812b11a5028e0078531000a00ec38c8167009e1f0423d875f01461e1406a86290426159c297805b06d613ac0b084d10f7217cc4ac879a8147059c01d80050f821d7c23d800f0a621c6402782c501461e6c155832b153e18a42b3852f081a016c277836b034613ac26889ce81471d7c23d8ba50a5e103402d86a1029604b405484588077037401d81670146003c2b98005009e234c0e487150f0623340ab81ce81470374007803b0ae60014027829d02ce234c0a889a106321c5c22f8157014615142cd80d90a8a0bdc2fc8827073224fa06ec0dd009e003c01d8573000a234c0e4812e81bb013c176800f007615cc002816711a6268418c845f02ae15142f9857101b2166c051c00f000a15cc298804f032a099405140d9817e03441b4836306ca24fc28740a38552003c2b98531000a234c18c89a105b2254c1298aef01ba037c223849d08d61b5457c8b828077013c0b380d9039600ec05140d994960362051c00514961eb41948b2d0bee2924051403b82aa003c298800502ce013c52580d90f2e0aa454f803b09a2168441181ed01e60cc44fe856712ae) (ReplayFast.packedGroup 6 0x103401f846d040620fc1c3845d067a02cc088412583c20584178818101ae04840a282e90712064c07481cf017e14540fa836280e325f4038841680ef00644ab807680f307640e2820d05e20604408836502ae028c09c82dd06f6049403c415b90421e4449e407782c224f2023c0470f8200640238077025704ac4184077837a015e00c804700ae0ed441840578e321f040ad816102d6266420b812d0829011e00c805703d6063c00c89570032011c0638181019602ec0b9883104f6046c18587ad163208b415f84d912e20662027c04f14da04e410d404f8302068c0728179011201dc38d80e50582013a023c019008e063e04180c681bf122409b4047886e201420585e5008e24143d680bb04f604b458c81c8816b064c0c0818f01be155405a83e483d7015c0058018802710fc00941bd80322c6c06341a381be054409c40578032015c0d1808312ae1cac0b087e3037a1ff43b241bd82c206040c9818f01be02d41f2855504aa076a0d1c05709b6006202bc01900ae255c39581610005037630581c880af015c054c9570031015e00c821d133202a402b81a301ba07c4206806f0835068e10989190379015e00c821d00ae266405482c505d206040d181eb0ace01bc469830d043e025406d81bc843f18f421f829e83f714ec1f040a9803202a410e85eb030202242b3861308be2b0c42540a9815202fc1b140578302064c07481fb053a073c0a8856700ae0d8c57e80be80af064c12a85f900ae0e8210ec95702c1086e0618088800b107c0024219865a00120ebc1d70009003e00783668237046c0024033806600120bcc1790009085e137800480eb01d4002421384f200120eac1d5000908461598004833f067c002420f8d3e00120ecc1d90009083624680048417254400241cd839a0012104c517000907fe1c2800481d703ac00241fb8cba00120fbc667000907ce296800483e309fc00241ed8b1a00120f5c275000907160e28004807300e400241e78ad200120f2c3f90009078e2c780048233046400241d18a3600120e7c6550009072e1108004811f023c00241c9944e00120e3c67b0009070e1228004838319e400241bf93fe00120dcc53f000906de2d38004836b269400241b1874a00120d7c7b1000906b64128004835322bc00241a7903e00120d1c8750009068630e8004832f0bcc002419586e200120c9c5430009063e45980048303137400241778df600120b9c621000905b6433800482cf150400241618df200120afc42300090576487800482af12640024155913e00120a9c997000905462c98004829b2c7c002414b92be00120a1c585000904f6284800482731fd400241378e7e0012099c8dd000904c61178004825b135c00241138e020012084c8930009041e589800482072a9c00241019462001207bc9c5000903ce44a800481d3238c00240e587860012071c5830009037e27d800481bb13cc00240c983820012062c1c70009030e1c98004816f162400240b586f20012058c4f5000902a61be8004814713dc002408d89f20012044c4fd000901f627f800480db1384002406b89be0012031c1d1000900a61b980048037151c002401980520064105872a8033006c00c8029019a1c6200dc0190052018c066800505e2137400d857b0ef21c5c05288d10075006e00282f109ba157c00e801b0df21c5c05286391292159c0f0807d03ce0aec01f4063803200a412580cd000a157c37c84dd0e3a14e400d8711027202940318717003a079c2e585e5046609e426c8723088a159c036406385ea212a00ec005057208242ef81e717f2182c211401b800a030426e854311c60b8458986ec803300a438a87850032006c00e81e100c61d3c2bd853b0ef2044c3c14063800a07842a182f3006207040a0401d800a0bc426e801d0e9e15ec147853b096e1e2437c85410da6066c2cd820c803b234417380c2803700640c480c68033001400c801b00c605ec0f0806b018e022406584a50f0618e400e856708be131c0a08203038a01f2044c00505e2137401f867f0cce01f40e2894b0dde177c08d82dd002901f600284dd09fa21d43fa84a30a1a0402035c0050a86123414e82e7043a11c41af40638082006e002801b0df1010621f8788803317ac020874f009204e4063806300320a9c06584a50f0601ac1898329037e26b2031c005003707140a04019800a006402080c70f121d3c00d878f027214ec26e8063088a103423681410836028c3c1827917f2159c26c806d934202a4191846915da2b02031c0050e9e04e42f584dd0cfe13f443a87f50a9e013c3c1806b05620c4c19489ad0af2018a027c00509ba199c13c81a717f2252c28585de8093001426e84370f1e102c0658047120a1e0c25283450c162fe42118140808f001426e853f0a82041a020c005091a0a7417386f703ea050201fc2ef040611b420682fc8063001426e80308037001420582f50bca006c08d878308da285c4df81790949006e20582f5005e1e0c252801a80770ce4157403189f60de42504029816a001401f8002804300140fd8b1312922aaa00fc3390051006e00284dd17420d1200cc0050f6214fc01f867e801f13a4002c02100760064002800f086e006c28f843f0119006e00c843700360084162800f003e011c15680310eba010421f8756808f0aa448b801e8063)) (q (ReplayFast.packedGroup 6 0x12e4232838108b200542aa813280df00a40d385d9081e11640d0802d0e9e022418c806e800b001c00e81af0052003c20581370236117c034800501aa030410c809d04b6291c11d8038800b01cc09b845f13060012034c40b023606bc0f08481023a0b5c034800d08ca12b2002ca170e9e01ac099801b000a30d4072401d803a02ac050401d803a033400780ab133203f2055c01d015600943cb800f0052082405d827b015a0b5c418830b062a1eb406e815e815b001c0cb808a8157007400780cd0816065c014846701560b5c4aa8141010a0b3c0e440ab88ce17ac58d89610c26050418d8567038a054a054c2b9059e0ce4180830307f60522051c1c3013a17342e985db11c9007641080e70136003c00380d50182086404e846708821c4400080090e2e30dc2d082d70039027603181ac8137003c4cc812e8127096c3a7408b84b61d92007c0c7014a003a039c25b000d014e5968006801f003c0298797071e1cac0398765000e0aa40f489c701ae0792039c1c303b5014e0078053011625a4007807300a5022e003820105d2096c0594073800e0804174808504b601ca029c00f00a61f8403bc02901ae067c212841a80a7014c3a7400f818e0294007406f83f20b22007c007001e00a41c780770e561e5c3b282a903d2271c0f2806f03b62e140af407780521104097882100ee2b0c0da87170126049c5b54085800e1d3c004878280f7174c2ed806b026901de22080aa801f070c0ed800f0fc2014e0e18052801f070c00d8029041a04240f9815100fa17342e985db026a01bc00780d103b6014c05f89190f3900f601e826080e3020c3c24067836202dc11c404f806e28d45e5846f0201012601b81b103bd011601b80ea80670bac0838116804b0b8c0838be6803f033c5734019820e02e2007c10b01b605c40b283eb0159001e00f80cd000e003c00c81230f09001e007801f008a0bec003817b020a00ca003c01f019a003c00c8123008a0094003800f05f60bc400c81b1030201c43c4874f03f60e241fa828f0b7e159c31189f109462d3a003c00f05f60bc400c81b1003e06040668197032603a400381b3071205b428a80670a1e100c140864b06f61194042869b06ee0e1a012c00f008a0bec17881b1003e0334024804f016e038c34d836d004a02ec06386ff067a0442027c00f03621892024c045009e0064007804901ea06040d88345054e007c17d82f101ba034c25f8b77108a291a027c01f0196003c06682fb05e200640d881970326001c0d9816d0806019c3258465004a0b4434d4049803e003c066804505e201c40204045801e06c44fd800f0032007c0248045033a033402780fc808b037c024800f008a00640d8801f0302102c1a282a7019a015c07a8845120a1d4202bc9050f05012600780190246064c00f80cd01fa179402480e3020211cc02d83250162209c0fa83a104ee03e2024c01f019a05dc0a04045801e06c44fd80450092067400f80cd01fa0064027c0f512d5012600781b113f6011400c801f0302065c0c980e90712012405b80e30806031c033864b07d6013c21b8884809f06040c980e90032003c0d8810f107e06a40a78300809306040c980e90362007c0bb8629014611cc1b1813900f60b040764045803e06042f2840b01ba032c0224019801e00640248181006205140ba87848093003c024801901362c2c0f14049801e07fc0d885010032003c1df80ea808f07fc0d881ed077e140200cc00f003207fc02b81b1011606e4023883106162c02023c11908e607fc0d8808b007e06040fb801f0426252c02280bb086e1baa022c1810bca216c0b44019830200c401f81ff0362022c024801e801f003c022812b00310116023800f008a0064027809d00ee0ad43b24077862e01da04ec01f00eb05ec0f082e702c603ba022c019058a003c0278047025602740c0801f05e2037416781e102f60ce41688387008a04e41bf8075010a11e41ff409d859e0bc40c0819301d2027405a837b0192252c2ef883f058204e41d683e5014502760c0850f003e065c0748827013a0e22007c04f015200640078b850ec9003e100843f001d02a602788d10151030e05d871a80f3030c0728a6c809f006403c801f009e1eb4418830b018d013e03c804700321f0417882a9003e0604165819b009e0b3c19c84d9046a09ea06ec40d046a037406583b680f301e400c4105840611b426340a9818e007a04ecbff068901e6005801e80eb07740e3405783620f34314401f80ae007c0d8815b021901c60c0816702c201c40e5807500c6252c40881bf057a0552038c1610372040420681bf005a063425282c2807f0bec07540318242083a00fc05700e21cac00c82a90f82056c03c87e3007e1ff43b2803103360b1c1848315003e1eb201fc95700e21f040f082c5024a00fc5ac82e90f5a0ce404e407980e21f0415482c5071e058403c800f04020ba44f780a880af015c0ad8105000611ec0dc81af032a038c6214145879a0462090c1ff0362106431440718c1e01c2054c1e101ae02540d384cd0baa10041524071815201c2059c1e1024101e60b381af00f101c600c87e100e101de58681a503a500c60f08161032600c2038c0770032011c0598071163a20c2038c019008e01dc0598071106102ce1628999024900fe0f082f10302064c07481a305de) (ReplayFast.packedGroup 6 0x43e040058f6600060088001000a005c00a4001800e1684000800b000e0024171801900c603c4596887e8017001c005800904b60034029801d036200dc03380350c4a06dc52381d502050076003825b00121d940ea80530f590036003825b086e10fc0038009000a0e2c3ab87db049a03ca005c00704b6002c002800d00421d5a006c5eb028e001c00482e103aa15440068329166500365558008801700340058095001200740ac8021003e03ca010c1bb00110076003801d1666002419183290ea20b84021401d80c20022005c00500161d5a006c073001a00460668008801b00342338c370012004400680210011003605280088017002400282e1110602f45424009800e002400681e1000a0e2c005801d004a12040028027007e020c02440278fc610e44024025800e1e243cb874f036200042cd8483004d0076004800d00ea0072005c009003a003400581e1000a1e24012808506720b3c04c802788721e3a012c1e105ce0094013800705ce00143c4852b02f601fa012c2e703c20a7410681150f060ac4173817b03c2047a00ec0050012003400ac00707161204425400d800e096c004800d002a001421c87e303de001c596879e802b00240068015003a009426d874e804b00740bd82e701f6001a00ec00702f6011400e802b000a00b421c8756803b001c3a780250f2d0056002800d083a212a006c009001a007400a800702f60114017802b8eca0834596802b0f5900be0638319001f001c2f585a10492290c4658adb1766003a016c007004b1144214401d800a212c0068015003a0024022800d000a0094003800507160c6400385eb081616843178617091e117c216802f014e116200ec007001201142d0802d0eca17ac317848f012a001420580d7003a046c26282a1080900b6002829d00390096001872a803b001c1c5840b01ae046c017805d0262310c24f88490b9603fa007c13f0e190036004801d001a003c3cb401d800e00243c7874f008a1e5c2f5801d02f61d1c1918428803b001c00480450f2e17ac002838b137a290c191848f081621242168b430b96215c1818056801f001c2bd85eb031626f452189a105120a4409f84470cde1b6a004c025001e00240c88083007d0026003800f000a009400b801d0a9610fc0038525000a1f8c3ab896913f200040f48009137225ec2d1879f02760ccc21a80871066081c11b85670336176c046401d887e00143f187e1000a083414e802d12920c64233879f0c360ce42b3801d085100b6003829d041a0b9c0b7842908ca013402f82150dd20a2a00ec259045623a200ac01d000d004e03681c50119003e0038013002e003c01680050a96001400a80070b42149c00080310ead00b61738123000e06c40ff814503060a7410681c10226096403286e9011d003e002878901fa003c01680070a5600c600385a104da0fd456b85bd012e15f42b68291013e1b0a016c007081600141c581ff023208340be841901ed005600385a1023200544ab8150804b0014020401380260094003800f1636022a012c0c7002f001449e4013802600940638013002e00960028b1b0935005e003863d000a005c14e820d004a1f8c56b8b2d0ace00f43d64025800e083414e85a10a4a08045998b2f0646125418e809104c627f42b3812904c1005e00385250b42136c10287e315ae090c1548241058d004e00280130f2d003602780530f05001600680cd001a0014014819700b6031c00b82fb007e020c0808a350109005e003800d018e065c2d0800f010608240cb8029000a07fc08c8143042e005405d83b8801b00345258004801b00340128007000a0bec0db81b116ee00fc0518ab7148e005c00480a91409009600680050146001c2d08821005204dc06a80150182052c06283b8804700c406080d504310036002800d05f611040e8401d8b42006e003852506410036006801b000e096c0ce401b801a001409b80070b4200a4007801512ae052a00ac007090a11cc23b400f8126001a006c005001a001c1d9801b036203f441880f50232060c09e847300f50036105801b005204dc2398485001a0e7a002c005002a009400a8005003a003c3cb82a9032e1d944f78209035e067c03c81f701850056003801d00460054002872b005206bc03480a3071a20143b2803b08f229b403580d501821c6c062808908fe07a407080808047001c00a80050146022a00ac007000a00b43cb801d001e06bc034838d004611e400a8a6d0eca2d6430c87ad033e05e419c84330e3500b60038005003a003c01481af0b4211d43cb801b010601e4106807c800b00140668005005a001c007801d0a4a0784025805113f2075a028c01d001e0a1461b404b832e26643a7402d800a003c0c481cd000e26640494005800e00740078029035e00141c6809b005a00ec23c804b08be00a406a80c10432079c30d404b86360c4c02c8039140900ee0f080a3035e00a40d3893f01b217642ee85d5081e057406a81530076012c1fe801680970e7402a84cc8077001c2ad855503320e0c19d81fc805b001c12d801d0136028c014800f01aa030410c86d9033e056461b81890ea2117c49f803a804700740f081af0052003c0d3893f0bb217542078459004600b41d1839d011211941fe8c470705005600e847903c206bc014800f003605341cd80510096))) (q (q (ReplayFast.packedGroup 3 0x42007c0010f0a0034005800513322d643e0879b10de07b2006c001001e00cc000800f0ea6002c0028785001a25a40c3401190de0842007c0010e32005c00140058002001c0088001002a001438c800f0146000a007c00100e10016000800500e61d4a004c029035e067c01c868701b1001600280070002008c3e08b330646014c3cd817f025a136405788ce800b08040008785002a2d643cd8005008e0022002c001000e1e1400a85a115c6255418c845f001e0b2403785c70e0a001200ac0a5001a001c2d08014802f00040e18416802b000400d87848023096c3a9400d80021c6400580770005002e00081848013) (ReplayFast.packedGroup 2 0x1621f8004801b031c001400b800600045cf8784801300040d58784800b00040018753032e1eca001c001000600340058719000a00443e0831b0af6186c22f8009026e10ba004c00700020e2c3d9848107c5000e000800f00161c6400180010011003e000800d00161e14007831505361f04008c001000a)) (q (ReplayFast.packedGroup 1 0x14005847b02460462002c003019a00140068007000218643c240078006001c0008005040200240ff800f0a96004c592400f8002000c01481431649) (ReplayFast.packedGroup 0 0xc06680010f0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471845 : (runProg 6 (evenMask 217) (s2471845,get4 s2471845 0) p2471845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h27 h28 h32 h33 h44 h56 h58 h60 h64 h74 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471845 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4141,(R u1 Z5 1),(R u1 Z5 1)⟩,Z970,Z2055,(R u121 Z3138 121)⟩,⟨(R u71 Z331 71),(R u71 Z1174 71),Z2370,Z3427⟩,⟨Z605,(R Z1495 u94 94),Z2594,Z3920⟩,⟨Z806,Z1765,Z2771,Z4016⟩⟩,⟨⟨(R u1 Z45 1),Z1025,(R u44 Z2177 44),Z3198⟩,⟨Z387,Z1222,Z2411,Z3599⟩,⟨Z680,(R Z1524 u32 32),Z2650,Z3950⟩,⟨Z868,(R Z1869 u108 108),(R u56 Z2811 56),Z4054⟩⟩,⟨⟨Z158,Z1089,(R u60 (R u44 Z2242 44) 60),Z3256⟩,⟨(R u106 (R u74 Z476 74) 106),(R u121 Z1280 121),Z2477,Z3668⟩,⟨(R Z728 u143 143),Z1595,Z2676,Z3972⟩,⟨Z894,(R u37 Z1906 37),(R u57 Z2923 57),(R Z4077 u32 32)⟩⟩,⟨⟨Z290,(R Z1128 u94 94),Z2332,Z3319⟩,⟨(R u27 Z503 27),Z1431,(R u121 Z2523 121),Z3820⟩,⟨Z771,(R Z1658 u94 94),(R u101 Z2742 101),Z3993⟩,⟨Z914,(R u37 (R u7 Z1971 7) 37),(R u121 Z3036 121),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4147,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z994 u28 28) u148 148),(R (R Z2086 u33 33) u42 42),(R u121 Z3149 121)⟩,⟨(R u7 Z340 7),(R u56 Z1186 56),(R u106 Z2374 106),Z3495⟩,⟨Z631,Z1505,(R (R Z2619 u59 59) u179 179),Z3930⟩,⟨(R u65 Z840 65),Z1813,Z2796,Z4022⟩⟩,⟨⟨(R u65 Z67 65),(R Z1046 u5 5),Z2188,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u57 (R u27 Z1239 27) 57),Z2420,Z3613⟩,⟨(R u74 Z689 74),(R u27 Z1566 27),(R u56 Z2654 56),Z3955⟩,⟨Z877,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2843,Z4059⟩⟩,⟨⟨Z182,(R Z1102 u150 150),(R u37 Z2285 37),Z3261⟩,⟨(R u74 Z480 74),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2485,Z3696⟩,⟨(R u71 Z740 71),Z1638,(R (R Z2694 u120 120) u124 124),Z3978⟩,⟨Z901,(R u101 Z1932 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4084⟩⟩,⟨⟨(R u7 Z306 7),(R u7 Z1139 7),Z2349,Z3324⟩,⟨Z523,(R (R Z1444 u91 91) u124 124),Z2541,Z3866⟩,⟨Z790,(R u101 (R u65 Z1704 65) 101),(R u56 Z2754 56),Z3999⟩,⟨(R u27 Z926 27),(R u101 (R u71 Z1997 71) 101),Z3105,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4153,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1010,(R u121 Z2102 121),Z3167⟩,⟨(R u71 Z362 71),(R u56 Z1198 56),Z2385,Z3505⟩,⟨(R Z646 u69 69),Z1509,Z2642,Z3940⟩,⟨(R u65 Z849 65),Z1825,(R Z2800 u120 120),Z4027⟩⟩,⟨⟨(R u65 Z71 65),Z1058,(R Z2220 u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z427 65),(R u57 (R u27 Z1248 27) 57),Z2432,Z3639⟩,⟨(R u7 Z710 7),(R u27 Z1572 27),(R u60 (R u56 Z2658 56) 60),Z3961⟩,⟨Z881,(R u101 Z1892 101),(R Z2856 u120 120),(R Z4066 u32 32)⟩⟩,⟨⟨Z186,Z1112,(R u101 Z2311 101),Z3294⟩,⟨(R u106 (R u74 Z484 74) 106),(R u74 Z1322 74),(R u57 Z2490 57),Z3746⟩,⟨(R u71 Z748 71),Z1649,(R u37 Z2716 37),Z3983⟩,⟨Z905,(R u101 Z1937 101),(R u121 Z2938 121),Z4094⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 Z1149 7),Z2359,Z3359⟩,⟨Z546,(R Z1470 u157 157),(R (R Z2567 u58 58) u178 178),Z3900⟩,⟨Z798,Z1750,Z2760,Z4005⟩,⟨(R Z940 u3 3),(R u56 Z2025 56),(R u57 Z3112 57),Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4161,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1019,(R u106 (R u74 Z2161 74) 106),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u71 Z368 71),Z1210,Z2398,Z3524⟩,⟨Z662,Z1519,Z2646,(R Z3945 u32 32)⟩,⟨Z859,Z1848,(R Z2805 u120 120),Z4033⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1072 u69 69),(R u60 (R u44 Z2231 44) 60),Z3240⟩,⟨(R u74 Z469 74),(R u121 Z1268 121),Z2463,Z3661⟩,⟨(R u7 Z720 7),Z1583,(R u60 (R u56 Z2664 56) 60),Z3967⟩,⟨Z885,(R u101 Z1899 101),(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z4071 u32 32)⟩⟩,⟨⟨Z261,(R Z1124 u94 94),(R u101 Z2320 101),(R (R Z3312 u120 120) u124 124)⟩,⟨Z493,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u57 Z2503 57),Z3756⟩,⟨Z758,(R Z1654 u94 94),(R u101 Z2734 101),Z3988⟩,⟨Z909,(R u101 Z1941 101),(R u121 Z2942 121),Z4104⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z1167 71),(R u106 Z2366 106),Z3386⟩,⟨(R u74 Z586 74),Z1489,(R Z2589 u122 122),(R Z3910 u32 32)⟩,⟨Z802,(R u106 Z1755 106),(R u56 Z2767 56),Z4010⟩,⟨Z956,(R u56 Z2031 56),(R u57 Z3123 57),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4142,(R u1 Z15 1),(R u1 Z15 1)⟩,Z971,(R Z2058 u120 120),(R u121 Z3142 121)⟩,⟨(R u71 Z332 71),(R u71 Z1175 71),Z2371,Z3430⟩,⟨Z609,(R Z1496 u94 94),(R (R Z2615 u59 59) u179 179),Z3924⟩,⟨Z811,Z1773,Z2784,Z4018⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z1028,(R u44 Z2179 44),(R Z3205 u122 122)⟩,⟨(R u1 Z398 1),Z1225,Z2412,Z3601⟩,⟨Z682,Z1553,Z2651,Z3952⟩,⟨Z873,(R u37 Z1873 37),(R u56 Z2813 56),Z4055⟩⟩,⟨⟨Z161,Z1091,(R u60 (R u44 Z2243 44) 60),Z3258⟩,⟨(R u74 Z477 74),(R Z1282 u91 91),(R Z2482 u108 108),Z3670⟩,⟨(R u71 Z733 71),(R Z1604 u91 91),Z2677,Z3973⟩,⟨Z895,(R u37 Z1908 37),(R u57 Z2925 57),(R Z4078 u32 32)⟩⟩,⟨⟨Z293,Z1129,Z2339,Z3320⟩,⟨(R u27 Z509 27),Z1432,(R u121 Z2525 121),Z3823⟩,⟨Z773,(R u101 (R u65 Z1692 65) 101),(R u101 Z2746 101),Z3994⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),(R u121 Z3037 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z995 u28 28) u148 148),(R u121 (R u106 Z2093 106) 121),(R u121 Z3150 121)⟩,⟨(R u7 Z341 7),(R u56 Z1189 56),Z2375,Z3496⟩,⟨Z635,Z1506,Z2625,Z3936⟩,⟨(R u65 Z843 65),Z1814,Z2797,Z4023⟩⟩,⟨⟨(R u65 Z68 65),Z1051,(R Z2217 u108 108),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u74 (R u65 Z421 65) 74),(R u57 Z1242 57),Z2424,Z3632⟩,⟨(R u74 Z696 74),Z1568,(R u60 Z2655 60),Z3958⟩,⟨Z878,(R u101 Z1889 101),Z2850,Z4060⟩⟩,⟨⟨Z183,Z1103,(R u101 Z2304 101),Z3262⟩,⟨(R u106 (R u74 Z481 74) 106),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z2486 u108 108),Z3701⟩,⟨(R u71 Z742 71),Z1639,(R (R Z2698 u120 120) u124 124),Z3979⟩,⟨Z902,(R u101 Z1933 101),(R u121 Z2935 121),Z4088⟩⟩,⟨⟨(R u7 Z314 7),(R u7 Z1143 7),(R Z2351 u42 42),Z3325⟩,⟨Z526,(R (R Z1445 u91 91) u124 124),(R (R Z2562 u58 58) u178 178),Z3868⟩,⟨Z791,Z1712,(R u56 Z2755 56),Z4001⟩,⟨(R u27 Z928 27),(R u101 (R u71 Z1999 71) 101),(R u57 Z3106 57),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4156,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1015,(R u121 Z2106 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z364 71),(R u56 Z1201 56),Z2388,Z3506⟩,⟨(R Z647 u69 69),Z1510,Z2643,Z3941⟩,⟨(R u65 Z851 65),(R u44 Z1827 44),(R Z2801 u120 120),Z4028⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1060,(R Z2221 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z430 65),(R u57 (R u27 Z1250 27) 57),Z2433,Z3644⟩,⟨(R u7 Z713 7),(R Z1577 u32 32),(R u56 Z2660 56),Z3962⟩,⟨Z882,(R u101 Z1895 101),(R Z2857 u120 120),(R Z4067 u32 32)⟩⟩,⟨⟨Z187,Z1115,(R u101 Z2313 101),Z3300⟩,⟨(R u106 (R u74 Z485 74) 106),(R u74 Z1328 74),(R u57 Z2493 57),Z3752⟩,⟨(R u71 Z749 71),Z1650,(R Z2722 u181 181),(R Z3984 u32 32)⟩,⟨Z906,(R u101 Z1938 101),(R u121 Z2939 121),Z4100⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z1158 71),(R u106 Z2361 106),Z3382⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R Z1472 u157 157),Z2579,Z3902⟩,⟨Z799,(R u106 Z1752 106),(R u56 Z2764 56),Z4006⟩,⟨Z944,(R u56 Z2027 56),(R u57 Z3116 57),Z4122⟩⟩⟩,⟨⟨⟨⟨Z35,Z4167,Z35,Z35⟩,Z1021,(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z369 71),Z1213,Z2401,Z3525⟩,⟨(R (R Z675 u10 10) u142 142),Z1520,Z2647,Z3947⟩,⟨Z864,(R Z1865 u108 108),Z2806,(R Z4050 u32 32)⟩⟩,⟨⟨Z141,(R Z1075 u69 69),(R u44 Z2232 44),Z3243⟩,⟨(R u106 (R u74 Z470 74) 106),(R u121 Z1270 121),Z2464,Z3663⟩,⟨(R u7 Z722 7),Z1588,(R u60 (R u56 Z2665 56) 60),Z3968⟩,⟨Z889,(R u101 Z1901 101),(R (R u56 Z2882 56) u184 184),(R Z4072 u32 32)⟩⟩,⟨⟨Z264,Z1125,(R u101 Z2322 101),(R (R Z3315 u120 120) u124 124)⟩,⟨Z494,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2511 u33 33),Z3757⟩,⟨Z759,(R Z1655 u94 94),(R u101 Z2736 101),Z3989⟩,⟨Z910,Z1957,(R u121 Z2943 121),Z4106⟩⟩,⟨⟨(R u71 Z327 71),(R u71 Z1169 71),(R u106 Z2367 106),Z3388⟩,⟨(R Z597 u108 108),Z1490,(R Z2591 u122 122),Z3914⟩,⟨Z803,(R u106 Z1756 106),(R u56 Z2768 56),Z4011⟩,⟨(R Z964 u91 91),Z2033,(R u121 Z3132 121),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4145,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z982,(R Z2060 u120 120),(R u121 Z3143 121)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1177,(R u106 Z2372 106),Z3443⟩,⟨(R Z621 u5 5),(R Z1497 u94 94),(R (R Z2616 u59 59) u179 179),Z3926⟩,⟨(R u1 Z821 1),(R (R Z1787 u3 3) u33 33),Z2786,(R Z4019 u32 32)⟩⟩,⟨⟨(R u65 Z64 65),Z1032,Z2183,(R (R Z3206 u94 94) u122 122)⟩,⟨(R (R Z410 u10 10) u137 137),(R Z1231 u120 120),Z2414,Z3602⟩,⟨(R u74 Z683 74),(R u27 Z1564 27),(R u60 (R u56 Z2652 56) 60),Z3953⟩,⟨Z875,(R u37 Z1879 37),(R u56 Z2815 56),Z4057⟩⟩,⟨⟨(R Z163 u3 3),Z1094,Z2276,Z3259⟩,⟨(R u74 Z478 74),Z1288,(R Z2483 u108 108),Z3690⟩,⟨(R u71 Z736 71),(R Z1605 u91 91),Z2683,Z3974⟩,⟨Z897,(R u37 Z1910 37),(R u57 Z2926 57),Z4080⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1135 7),Z2343,Z3321⟩,⟨(R u27 Z512 27),Z1434,(R u121 Z2529 121),Z3824⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),Z2748,Z3997⟩,⟨(R u27 Z919 27),(R u37 (R u7 Z1974 7) 37),(R u121 Z3039 121),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4151,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z996 u28 28) u148 148),(R u121 (R u106 Z2096 106) 121),Z3155⟩,⟨(R u7 Z344 7),Z1194,Z2379,Z3500⟩,⟨Z637,Z1507,Z2630,Z3938⟩,⟨(R u65 Z845 65),Z1817,Z2798,Z4024⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1054,(R Z2218 u108 108),Z3211⟩,⟨(R u74 (R u65 Z422 65) 74),(R u57 Z1244 57),Z2427,Z3633⟩,⟨(R Z702 u94 94),Z1569,(R u60 Z2656 60),Z3959⟩,⟨Z879,(R u101 Z1890 101),(R Z2853 u120 120),Z4063⟩⟩,⟨⟨Z184,Z1105,(R u101 Z2307 101),Z3263⟩,⟨(R u106 (R u74 Z482 74) 106),(R (R (R Z1313 u10 10) u58 58) u154 154),(R Z2487 u108 108),Z3703⟩,⟨(R u71 Z745 71),Z1641,(R (R Z2699 u120 120) u124 124),Z3980⟩,⟨Z903,(R u101 Z1934 101),(R u121 Z2936 121),Z4090⟩⟩,⟨⟨(R u7 Z315 7),(R u7 Z1146 7),(R u106 Z2356 106),Z3327⟩,⟨(R Z540 u91 91),Z1447,(R (R Z2563 u58 58) u178 178),Z3896⟩,⟨Z794,(R (R Z1734 u33 33) u42 42),(R u56 Z2757 56),(R Z4002 u32 32)⟩,⟨(R u27 Z932 27),(R u101 (R u71 Z2000 71) 101),(R u57 Z3110 57),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4157,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1017,(R u121 Z2109 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z365 71),(R Z1203 u32 32),Z2392,Z3519⟩,⟨(R Z651 u69 69),Z1517,Z2644,Z3942⟩,⟨(R u65 Z853 65),Z1831,(R Z2802 u120 120),Z4029⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1064,Z2222,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z431 65),(R u57 (R u27 Z1251 27) 57),Z2435,Z3645⟩,⟨(R u7 Z714 7),Z1581,(R u60 Z2661 60),Z3964⟩,⟨Z883,(R u101 Z1896 101),(R u56 Z2863 56),(R Z4068 u32 32)⟩⟩,⟨⟨Z188,Z1121,(R u101 Z2316 101),Z3306⟩,⟨(R u106 (R u74 Z486 74) 106),(R (R Z1336 u94 94) u122 122),(R u57 Z2497 57),Z3753⟩,⟨(R u71 Z751 71),Z1652,(R u101 Z2729 101),Z3986⟩,⟨Z907,(R u101 Z1939 101),(R u121 Z2940 121),Z4102⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1163 71),(R u106 Z2362 106),Z3384⟩,⟨(R u74 Z573 74),(R Z1473 u157 157),Z2586,Z3904⟩,⟨Z800,(R u106 Z1753 106),(R u56 Z2765 56),Z4007⟩,⟨Z947,(R u56 Z2028 56),(R u57 Z3117 57),Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1022,Z2170,Z3186⟩,⟨(R u71 Z370 71),Z1219,Z2404,Z3545⟩,⟨(R (R Z678 u10 10) u142 142),(R Z1521 u32 32),(R u56 Z2648 56),Z3948⟩,⟨Z865,(R Z1866 u108 108),(R u56 Z2807 56),Z4052⟩⟩,⟨⟨Z153,Z1076,(R u60 (R u44 Z2233 44) 60),Z3247⟩,⟨(R u74 Z472 74),(R u121 Z1271 121),Z2465,Z3665⟩,⟨(R u7 Z723 7),Z1589,(R u56 Z2666 56),Z3969⟩,⟨Z891,(R u101 (R Z1904 u69 69) 101),(R (R (R u56 Z2884 56) u64 64) u184 184),(R Z4073 u32 32)⟩⟩,⟨⟨Z285,(R Z1126 u94 94),Z2325,Z3317⟩,⟨(R u27 Z496 27),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u121 Z2516 121),Z3774⟩,⟨Z765,(R Z1656 u94 94),(R u101 Z2738 101),Z3991⟩,⟨Z911,Z1958,(R u121 Z2944 121),Z4107⟩⟩,⟨⟨(R u71 Z328 71),(R u71 Z1171 71),(R u106 Z2368 106),Z3390⟩,⟨Z599,Z1493,(R Z2592 u122 122),Z3916⟩,⟨Z804,(R u106 Z1758 106),(R u56 Z2769 56),Z4012⟩,⟨(R Z968 u91 91),Z2048,(R u121 Z3136 121),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z992 u28 28) u148 148),(R Z2061 u120 120),(R u121 Z3144 121)⟩,⟨Z334,Z1182,(R u106 Z2373 106),Z3491⟩,⟨Z628,(R Z1498 u94 94),(R (R Z2618 u59 59) u179 179),Z3928⟩,⟨(R u1 Z823 1),Z1799,Z2788,Z4021⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R Z1044 u5 5),Z2185,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u74 (R u65 Z415 65) 74),Z1235,Z2418,Z3610⟩,⟨(R u74 Z685 74),(R u27 Z1565 27),(R u56 Z2653 56),Z3954⟩,⟨Z876,(R u37 Z1880 37),Z2832,Z4058⟩⟩,⟨⟨Z181,(R Z1098 u150 150),(R u37 Z2278 37),Z3260⟩,⟨(R u106 (R u74 Z479 74) 106),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2484 u108 108),Z3691⟩,⟨(R u71 Z739 71),Z1637,Z2689,Z3975⟩,⟨Z899,(R u37 Z1913 37),(R u57 Z2927 57),Z4083⟩⟩,⟨⟨(R Z298 u69 69),(R u7 Z1137 7),Z2345,Z3322⟩,⟨(R Z515 u3 3),Z1437,(R u121 Z2532 121),Z3854⟩,⟨Z788,(R u101 (R u65 Z1703 65) 101),Z2753,Z3998⟩,⟨(R u27 Z922 27),(R u101 (R u71 Z1988 71) 101),(R (R Z3050 u91 91) u124 124),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1003,(R u121 (R u106 Z2100 106) 121),Z3158⟩,⟨(R u71 Z361 71),(R u56 Z1195 56),Z2382,Z3501⟩,⟨Z644,Z1508,Z2641,Z3939⟩,⟨(R u65 Z847 65),Z1818,Z2799,Z4026⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1056,(R Z2219 u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z424 65),(R u57 Z1245 57),Z2430,Z3635⟩,⟨Z705,(R u27 Z1571 27),Z2657,Z3960⟩,⟨Z880,(R u101 Z1891 101),(R Z2855 u120 120),Z4064⟩⟩,⟨⟨Z185,Z1109,(R u101 Z2310 101),Z3293⟩,⟨(R u74 Z483 74),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2488,Z3706⟩,⟨(R u71 Z746 71),Z1642,Z2700,Z3981⟩,⟨Z904,(R u101 Z1936 101),(R u121 Z2937 121),Z4092⟩⟩,⟨⟨(R u7 Z316 7),(R u7 Z1148 7),Z2358,Z3328⟩,⟨(R Z545 u91 91),(R Z1469 u157 157),(R (R Z2565 u58 58) u178 178),Z3898⟩,⟨Z796,(R u106 Z1749 106),Z2758,Z4004⟩,⟨(R u27 Z935 27),Z2011,(R u57 Z3111 57),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4160,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1018,(R u106 (R u74 Z2152 74) 106),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z367 71),Z1209,Z2394,Z3522⟩,⟨Z652,Z1518,Z2645,Z3944⟩,⟨(R u65 Z856 65),Z1845,(R Z2803 u120 120),Z4032⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1067,(R u60 (R u44 Z2229 44) 60),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u74 Z467 74),(R u57 Z1253 57),(R (R Z2459 u64 64) u176 176),Z3651⟩,⟨(R u7 Z716 7),Z1582,(R u60 Z2662 60),(R Z3965 u32 32)⟩,⟨Z884,(R u101 Z1898 101),(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z4069 u32 32)⟩⟩,⟨⟨Z189,(R Z1123 u94 94),(R u101 Z2317 101),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u74 Z487 74),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u57 Z2499 57),Z3754⟩,⟨Z754,(R Z1653 u94 94),(R u101 Z2732 101),Z3987⟩,⟨Z908,(R u101 Z1940 101),(R u121 Z2941 121),Z4103⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1165 71),Z2365,Z3385⟩,⟨(R u74 Z583 74),Z1487,(R Z2588 u122 122),Z3908⟩,⟨Z801,Z1754,(R u56 Z2766 56),Z4009⟩,⟨Z950,(R u56 Z2030 56),(R u57 Z3118 57),Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1023,(R u44 Z2171 44),Z3192⟩,⟨Z386,Z1220,Z2409,Z3551⟩,⟨(R u74 Z679 74),(R Z1522 u32 32),(R u60 Z2649 60),Z3949⟩,⟨Z866,(R Z1868 u108 108),(R u56 Z2808 56),Z4053⟩⟩,⟨⟨Z155,Z1087,(R u60 (R u44 Z2240 44) 60),Z3253⟩,⟨(R u106 (R u74 Z473 74) 106),(R u121 Z1279 121),Z2469,Z3666⟩,⟨(R u7 Z725 7),Z1594,(R u60 Z2667 60),Z3970⟩,⟨Z892,Z1905,(R (R (R u56 Z2885 56) u64 64) u184 184),(R Z4074 u32 32)⟩⟩,⟨⟨Z287,(R Z1127 u94 94),Z2329,Z3318⟩,⟨(R u27 Z499 27),(R (R (R u27 Z1367 27) u59 59) u155 155),(R u121 Z2519 121),Z3818⟩,⟨Z769,Z1657,(R u101 Z2740 101),Z3992⟩,⟨Z913,(R u37 (R u7 Z1962 7) 37),(R (R u121 Z2945 121) u122 122),Z4108⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1172 71),Z2369,Z3424⟩,⟨Z602,(R Z1494 u94 94),(R Z2593 u122 122),Z3919⟩,⟨Z805,Z1761,Z2770,Z4015⟩,⟨(R Z969 u91 91),Z2052,(R u121 Z3137 121),Z4140⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471845 ok2471845)
