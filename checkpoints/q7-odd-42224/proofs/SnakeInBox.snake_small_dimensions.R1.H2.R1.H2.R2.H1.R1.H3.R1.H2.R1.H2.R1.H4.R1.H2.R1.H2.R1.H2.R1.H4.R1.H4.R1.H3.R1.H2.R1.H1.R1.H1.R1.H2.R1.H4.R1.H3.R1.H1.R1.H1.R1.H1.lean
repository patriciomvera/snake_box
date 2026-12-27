import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2479176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15436636262) (lf 155653) (lf 155653)) (lf 216195324652584968) (lf 50583239802900) (lf 8523800663)) (node (lf 5436088337) (lf 97318390276241) (lf 53332690034775) (lf 3244303)) (node (lf 17593863929864) (lf 12819292335) (lf 9076870068535266394278) (lf 3309935)) (node (lf 53330676293649) (lf 745551) (lf 69826438324327) (lf 11544100904))) (node (node (node (lf 73735) (lf 14362001487) (lf 73735) (lf 73735)) (lf 11745468587) (lf 531472590289027094) (lf 8523833435)) (node (lf 10403094675) (lf 303125) (lf 1843297) (lf 3211559)) (node (lf 1270031589472165906) (lf 680003) (lf 128108608659657) (lf 1597575)) (node (lf 11208532131) (lf 7315628109) (lf 62129722499121) (lf 1409088))) (node (node (node (lf 40134926082057) (lf 139652204838996) (lf 40134926082057) (lf 40134926082057)) (lf 1062944631225090188) (lf 123709622509721) (lf 572022031244836926)) (node (lf 86321931657363) (lf 135802505322647) (lf 6913024035) (lf 3211591)) (node (lf 720662262378037388) (lf 1026932878649893058) (lf 16040960235) (lf 85772107743256)) (node (lf 94569275629730) (lf 62128917192781) (lf 9445818463007429755056) (lf 12214460470))) (node (node (node (lf 385041) (lf 138553901154406) (lf 385041) (lf 385041)) (lf 16040452263) (lf 53332555817045) (lf 141304157569248)) (node (lf 100615582834835) (lf 104465551409306) (lf 9003074083391570215076) (lf 3244381)) (node (lf 12819095703) (lf 44535120437257) (lf 132507057823949) (lf 11544002588)) (node (lf 100616656707747) (lf 1728595) (lf 2023651) (lf 14362001472)))) (node (node (node (node (lf 1204359) (lf 16913031292) (lf 1204359) (lf 1204359)) (lf 468400752277356552) (lf 119311307415701) (lf 7986667575)) (node (lf 11879456909) (lf 1080961229026295952) (lf 69825498701855) (lf 3211543)) (node (lf 119307280507017) (lf 17114325151) (lf 9076870067985174806694) (lf 3219847)) (node (lf 88521357631641) (lf 1679555) (lf 132507192090855) (lf 13087604776))) (node (node (node (lf 1122439) (lf 16107044943) (lf 1122439) (lf 1122439)) (lf 11745452195) (lf 122610110881943) (lf 141304224719085)) (node (lf 12013756563) (lf 34638307581975) (lf 53332622934096) (lf 3260721)) (node (lf 120407060603027) (lf 1728707) (lf 128108608430249) (lf 14227767303)) (node (lf 12013854883) (lf 1062963875027648652) (lf 508966138500743216) (lf 1409103))) (node (node (node (lf 92919001391241) (lf 131955757547606) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 119311307448473) (lf 1153061708850118878)) (node (lf 116558434312338) (lf 9076626847213796245654) (lf 15772475619) (lf 3342663)) (node (lf 87971467526284) (lf 56630687899719) (lf 1941613) (lf 10201071640)) (node (lf 1368103) (lf 62127843385361) (lf 974899) (lf 123157516910646))) (node (node (node (lf 647215) (lf 139654889193596) (lf 647215) (lf 647215)) (lf 62125695688745) (lf 68725718605853) (lf 3219847)) (node (lf 100615985488019) (lf 173731159212060) (lf 61029808365639) (lf 3244383)) (node (lf 1318945) (lf 468418346611146760) (lf 132507057627309) (lf 13087506460)) (node (lf 127005875314855) (lf 6107619411) (lf 1859763) (lf 16107044928)))) (node (node (node (node (lf 1597603) (lf 117661166649416) (lf 1597603) (lf 1597603)) (lf 101716168335497) (lf 9002984002601856041108) (lf 16577781975)) (node (lf 11879587985) (lf 417811) (lf 123710025195735) (lf 3244315)) (node (lf 119309428007061) (lf 4362592305) (lf 7047274569) (lf 11275395112)) (node (lf 123705863938201) (lf 1925315) (lf 140203773485287) (lf 116559507521576))) (node (node (node (lf 1122313) (lf 17046683727) (lf 1122313) (lf 1122313)) (lf 130304007577771) (lf 9076798002144061571222) (lf 17181941996)) (node (lf 5704425491) (lf 531454995955236886) (lf 141302345490649) (lf 3211583)) (node (lf 14698111123) (lf 46734143692805) (lf 132506789159081) (lf 15033491552)) (node (lf 1351717) (lf 909391) (lf 141303419347153) (lf 15033794656))) (node (node (node (lf 900803498022609030) (lf 126458870415456) (lf 900803498022609030) (lf 900803498022609030)) (lf 7449600047) (lf 1008925627905540248) (lf 1148553160883421374)) (node (lf 30238650343447) (lf 12416630936) (lf 130307497681093) (lf 3260747)) (node (lf 4228112407) (lf 127008023060679) (lf 1639378441399517260) (lf 116558433779736)) (node (lf 30239724216359) (lf 123709085556881) (lf 811091) (lf 138550679928886))) (node (node (lf 1433745) (lf 62125695639569) (lf 68725987057741) (lf 3326211)) (node (lf 7895918115861830975622) (lf 69823350956087) (lf 4353927054535982596166) (lf 3195245)) (node (lf 53330676293663) (lf 7969930299079227113608) (lf 139104127393965) (lf 116558702215196)) (node (lf 6715398561535624495238) (lf 14295916691) (lf 16980549845) (lf 1597519)))) (node (node (node (node (lf 4630585349) (lf 138551887888456) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 47834326425623) (lf 8523849851)) (node (lf 1204243) (lf 12282388627) (lf 140202699579551) (lf 3277089)) (node (lf 7969822190145161576596) (lf 35738289045536) (lf 7584161833) (lf 12214919222)) (node (lf 1008894837821472912) (lf 6241787981) (lf 9372022478413690945710) (lf 126455112319016))) (node (node (node (lf 40134925950981) (lf 15302557780) (lf 40134925950981) (lf 40134925950981)) (lf 130303739076749) (lf 123709622509781) (lf 572024230805094494)) (node (lf 46730922074117) (lf 135802505339063) (lf 1153045214564843680) (lf 3178821)) (node (lf 6241394717) (lf 125907840344261) (lf 7315742819) (lf 16107233392)) (node (lf 95119098552483) (lf 1958095) (lf 9445818464107210014896) (lf 16912842876))) (node (node (node (lf 112711552868493) (lf 16107995248) (lf 112711552868493) (lf 112711552868493)) (lf 11745452199) (lf 4501428942933745877018) (lf 141304224686305)) (node (lf 84022336846697872777953286) (lf 12752142506) (lf 9003074085041039229124) (lf 3211601)) (node (lf 12819112095) (lf 1646665) (lf 139104127639781) (lf 131951596797976)) (node (lf 88858040197222780681601030) (lf 132505178546321) (lf 2023669) (lf 13422362688))) (node (node (lf 2214731785) (lf 11216124835161333678096) (lf 105180088500219139439820828) (lf 3227913)) (node (lf 18143619751945) (lf 69823216672799) (lf 4353927053985891008550) (lf 3211631)) (node (lf 53330676293661) (lf 8560262142083443753096) (lf 69826572574827) (lf 126454307012636)) (node (lf 26940786663461) (lf 8043744303020015894674) (lf 974951) (lf 14362894422))))) (node (node (node (node (node (lf 286725) (lf 16107044931) (lf 286725) (lf 286725)) (lf 468400752277372964) (lf 46734747664404) (lf 8523800631)) (node (lf 5436219409) (lf 132503030833321) (lf 69825498701915) (lf 3260687)) (node (lf 101715094462613) (lf 12819292319) (lf 8781695141208057757862) (lf 3342703)) (node (lf 87045020344130017658339344) (lf 876623) (lf 69826438324271) (lf 100066832859176))) (node (node (node (lf 188423) (lf 15033172047) (lf 188423) (lf 188423)) (lf 11611234467) (lf 531476438915268630) (lf 2072701)) (node (lf 12013707411) (lf 3355738132) (lf 53332690051105) (lf 3227943)) (node (lf 87421711769747) (lf 811075) (lf 128108608659625) (lf 13422878792)) (node (lf 11476967587) (lf 14027432133) (lf 508967238281003088) (lf 1409091))) (node (node (node (lf 79790579942186610048679940) (lf 123159664394326) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1062946280693858444) (lf 119311441666201) (lf 141304358953151)) (node (lf 117108257235091) (lf 7010591510958326464662) (lf 15504023779) (lf 3227975)) (node (lf 87971467575444) (lf 1026937276696404162) (lf 15906726115) (lf 92369177608216)) (node (lf 125355601207458) (lf 53331750395921) (lf 1007735) (lf 13893025846))) (node (node (node (lf 647185) (lf 139653412798566) (lf 647185) (lf 647185)) (lf 16040583343) (lf 68725987057755) (lf 3162371)) (node (lf 118207768879251) (lf 532509) (lf 9003074085041038983332) (lf 3277149)) (node (lf 14966579351) (lf 468418346611163204) (lf 132507057823917) (lf 100066027552796)) (node (lf 127004935774371) (lf 5839167571) (lf 2023635) (lf 15033172032)))) (node (node (node (node (lf 1335431) (lf 17047249022) (lf 1335431) (lf 1335431)) (lf 101716168335525) (lf 1098997070630109380) (lf 17114783975)) (node (lf 10805715081) (lf 1466419) (lf 69825364451415) (lf 3227927)) (node (lf 119309428007063) (lf 140200551833775) (lf 1908841) (lf 10200743943)) (node (lf 123705863954589) (lf 1794253) (lf 140203907735787) (lf 109962437656616))) (node (node (node (lf 1237127) (lf 16107823216) (lf 1237127) (lf 1237127)) (lf 15771984035) (lf 122609976533143) (lf 140754468897004)) (node (lf 7748434236364146507923) (lf 279253416822489110) (lf 53332622934048) (lf 3309873)) (node (lf 14698127515) (lf 1859779) (lf 132506789388489) (lf 14228185172)) (node (lf 15235080355) (lf 663631) (lf 132507192107185) (lf 1695916))) (node (node (node (lf 110511187435657) (lf 138552827412566) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 123709622395033) (lf 1153061708850118846)) (node (lf 116558702747794) (lf 9076653869361651826838) (lf 15504007331) (lf 3162443)) (node (lf 2214846487) (lf 98530627489893313900199942) (lf 68727060930667) (lf 10201096216)) (node (lf 25841275035683) (lf 62128917192721) (lf 1007715) (lf 15302311990))) (node (node (lf 9961593105864873607174) (lf 62126769446959) (lf 53332555767885) (lf 3227907)) (node (lf 118209782145171) (lf 1564735) (lf 61029808365607) (lf 3277151)) (node (lf 53328528793629) (lf 119310502125765) (lf 139104127590605) (lf 109961632350236)) (node (lf 100617059360931) (lf 5839151123) (lf 1728691) (lf 16912449600)))) (node (node (node (node (lf 106663500726406) (lf 15302459464) (lf 106663500726406) (lf 106663500726406)) (lf 128105521160359) (lf 1098995421161226388) (lf 16577781943)) (node (lf 14027071633) (lf 3691405331) (lf 140202833862875) (lf 3178785)) (node (lf 119309428072601) (lf 4362592289) (lf 7047274537) (lf 1409031)) (node (lf 123705863938193) (lf 1925339) (lf 140203773452463) (lf 117659019165736))) (node (node (node (lf 13745036271621) (lf 17047347326) (lf 13745036271621) (lf 13745036271621)) (lf 95119232770189) (lf 9076770979996205891734) (lf 16980541676)) (node (lf 1946361877) (lf 531458844581478422) (lf 1153045214564909264) (lf 3277119)) (node (lf 981871590655615122) (lf 11953832472922519257092) (lf 1080992019110232232) (lf 1867783)) (node (lf 2751766563) (lf 1712335) (lf 141303419347121) (lf 1867948))) (node (node (node (lf 900812294115631238) (lf 138553498501216) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702699) (lf 1008925627771322520) (lf 141304359002353)) (node (lf 47832447000599) (lf 12416516248) (lf 125909316706469) (lf 3293515)) (node (lf 6375596055) (lf 7896134315035445444742) (lf 132507057873125) (lf 117657945423896)) (node (lf 56628540153895) (lf 132505178579089) (lf 811059) (lf 139650191573046))) (node (node (lf 1433759) (lf 62126769446929) (lf 53332555702301) (lf 3350935)) (node (lf 1253401) (lf 69823350956079) (lf 4353927054535982596134) (lf 3244397)) (node (lf 35736342732825) (lf 8560226109437932765320) (lf 9298240007368015970476) (lf 117658213859356)) (node (lf 8486285992611741450374) (lf 14698602707) (lf 16443547861) (lf 14227767363)))) (node (node (node (node (lf 2483200005) (lf 139651399532616) (lf 2483200005) (lf 2483200005)) (lf 8560118005452542083208) (lf 52232641372183) (lf 8389615723)) (node (lf 1543675923) (lf 1466531) (lf 8265145767599913156766) (lf 3326241)) (node (lf 7969822186296669536392) (lf 1597507) (lf 62129453998121) (lf 524295)) (node (lf 2617548835) (lf 7315529805) (lf 1974385) (lf 131952670539816))) (node (node (node (lf 22541666230281) (lf 126458065109076) (lf 22541666230281) (lf 22541666230281)) (lf 792728653582860428) (lf 119311441764553) (lf 572024230805094462)) (node (lf 5704458261) (lf 135802102669463) (lf 1153045214162190496) (lf 3195205)) (node (lf 6241361941) (lf 125908377215173) (lf 7449960547) (lf 16912449543)) (node (lf 125905424130211) (lf 1712209) (lf 8892402629997261095088) (lf 17047060606))) (node (node (node (lf 112711552966797) (lf 16913301628) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 14967070931) (lf 141304291885296)) (node (lf 84023517438318590189256710) (lf 12752142490) (lf 9003074085041039229092) (lf 3342673)) (node (lf 10671579287) (lf 44535120453701) (lf 130307900350637) (lf 138548666662936)) (node (lf 88859811084653856798556166) (lf 132506252353681) (lf 2007267) (lf 647232))) (node (node (lf 3288473609) (lf 97318524526761) (lf 105181121531399715726917660) (lf 3326217)) (node (lf 17593863946260) (lf 11732417495893667069982) (lf 131407277777095) (lf 3244399)) (node (lf 35736342700049) (lf 647245) (lf 69826572574823) (lf 131951865233436)) (node (lf 22542605918217) (lf 1744981) (lf 974935) (lf 15033983072))))) (node (node (node (node (node (lf 286739) (lf 16107724912) (lf 286739) (lf 286739)) (lf 468396903785332744) (lf 414377900465750036) (lf 7986798679)) (node (lf 9731940489) (lf 132503030833297) (lf 69825498701911) (lf 3293455)) (node (lf 119307280507029) (lf 17114325175) (lf 9076843046387410583718) (lf 3252619)) (node (lf 87046200935750735069642768) (lf 876635) (lf 69826438291503) (lf 11274813480))) (node (node (node (lf 319495) (lf 1867855) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 119311441748167) (lf 8389501021)) (node (lf 14161191059) (lf 1499191) (lf 53332689952801) (lf 3309863)) (node (lf 10671595675) (lf 1614019) (lf 132506789404873) (lf 1105999)) (node (lf 15235063971) (lf 15906480325) (lf 508967238281003056) (lf 1597612))) (node (node (node (lf 79791760533807327459983364) (lf 15302574166) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 123709622493385) (lf 141304358887647)) (node (lf 117108525670547) (lf 9076653869361651925158) (lf 15772459235) (lf 3260743)) (node (lf 87971467575436) (lf 1026937276964839618) (lf 16040943787) (lf 11543969816)) (node (lf 125355869642914) (lf 62128917192777) (lf 974947) (lf 116560447045686))) (node (node (node (lf 385055) (lf 138554572243056) (lf 385055) (lf 385055)) (lf 1450033) (lf 53332555816989) (lf 3187075)) (node (lf 100615985504407) (lf 1024065) (lf 1892455) (lf 3342685)) (node (lf 14966841503) (lf 468414498119122952) (lf 139104396091597) (lf 10469507100)) (node (lf 100617059377319) (lf 6107603027) (lf 2023603) (lf 1867840)))) (node (node (node (node (lf 1335443) (lf 13422420040) (lf 1335443) (lf 1335443)) (lf 101716705222823) (lf 972894631594852500) (lf 17114783959)) (node (lf 11879456905) (lf 450611) (lf 105784551419033653416149022) (lf 3277079)) (node (lf 101715094446217) (lf 140200551833759) (lf 7584161895) (lf 10201653272)) (node (lf 123705863954585) (lf 1925325) (lf 140203907735783) (lf 11274936360))) (node (node (node (lf 1368199) (lf 16912449615) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 9076798002144061571270) (lf 140754468897004)) (node (lf 1220629) (lf 531458844581576742) (lf 53332622835744) (lf 3326257)) (node (lf 10671579283) (lf 1613893) (lf 132506789388457) (lf 14362001415)) (node (lf 15235113123) (lf 647239) (lf 132507192074417) (lf 14228488276))) (node (node (node (lf 110512261177481) (lf 139652339056726) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 1008925627905638600) (lf 1153061708849987774)) (node (lf 1237015) (lf 9076653868811560468630) (lf 15772442787) (lf 3195211)) (node (lf 4228128799) (lf 98531217785703672605851654) (lf 68727060930637) (lf 13087473688)) (node (lf 30239321546787) (lf 101553310987325458780586000) (lf 1007699) (lf 126456051843126))) (node (node (lf 1187975) (lf 35737416572945) (lf 68725987057749) (lf 3252619)) (node (lf 118209782210711) (lf 35738356211759) (lf 56631493189671) (lf 3318163)) (node (lf 35736342749209) (lf 128106595147913) (lf 139104127590573) (lf 10469629980)) (node (lf 127005875298467) (lf 14430150867) (lf 1108019663920054450) (lf 17046683712)))) (node (node (node (node (lf 1409359877) (lf 126457259802696) (lf 1409359877) (lf 1409359877)) (lf 6789194545579406164104) (lf 1098997070629994644) (lf 16577650871)) (node (lf 14027202705) (lf 1499315) (lf 140202833862871) (lf 3211553)) (node (lf 6789122479188201341064) (lf 35738356162593) (lf 57731273269289) (lf 1409159)) (node (lf 123705863905425) (lf 1053962173398220994) (lf 8855513644349823500462) (lf 123156577386536))) (node (node (node (lf 22541666164741) (lf 117661971955796) (lf 22541666164741) (lf 22541666164741)) (lf 130303739125901) (lf 9076798002144061472918) (lf 2089087)) (node (lf 46731190542357) (lf 105015777091751) (lf 1013431976446263456) (lf 3326271)) (node (lf 1286173) (lf 11953868503918561476612) (lf 1925227) (lf 1867911)) (node (lf 2751766533) (lf 1695943) (lf 141303419314385) (lf 15436447846))) (node (node (node (lf 95118293082253) (lf 139653010145376) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 1794139) (lf 141304359002337)) (node (lf 47832446984211) (lf 12819194011) (lf 134706081112293) (lf 3342667)) (node (lf 6375858207) (lf 8486430125394151096454) (lf 139104396091627) (lf 15302066200)) (node (lf 56628540137507) (lf 132506252353737) (lf 679987) (lf 548928))) (node (node (lf 927837191354318982) (lf 11215908654132681310224) (lf 68725987057693) (lf 3178761)) (node (lf 18143619768341) (lf 69823350956063) (lf 4353900032388126785574) (lf 3309933)) (node (lf 53328528777241) (lf 8560262138234951729288) (lf 1957999) (lf 123155772080156)) (node (lf 8486322024707295297670) (lf 14430134419) (lf 2023543) (lf 14228676692)))) (node (node (node (node (lf 4630683653) (lf 14227767375) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123400) (lf 531476438915366982) (lf 8389615707)) (node (lf 3422740499) (lf 1466515) (lf 9371954918371161129118) (lf 3227941)) (node (lf 7969822190145161576584) (lf 565315) (lf 7047028777) (lf 1105984)) (node (lf 6644080675) (lf 6241755205) (lf 62129856946257) (lf 138549740404776))) (node (node (node (lf 40133852274697) (lf 131955623329876) (lf 40133852274697) (lf 40133852274697)) (lf 1062946280693907620) (lf 119311441764505) (lf 572024230804963390)) (node (lf 5704491029) (lf 105015642742935) (lf 1859683) (lf 3227973)) (node (lf 88521223397517) (lf 125908377247941) (lf 8255299691) (lf 16912539772)) (node (lf 125905692565667) (lf 53331750395977) (lf 9445818464107209818288) (lf 12214337590))) (node (node (node (lf 112161729937549) (lf 17047519358) (lf 112161729937549) (lf 112161729937549)) (lf 16040452267) (lf 14967070875) (lf 141304291885280)) (node (lf 84023517546408279781031942) (lf 12752076954) (lf 8707908163813707907236) (lf 3178845)) (node (lf 12819095707) (lf 40136939708425) (lf 139104127639725) (lf 139648178307096)) (node (lf 88859811120685952352403462) (lf 8265082710607389065360) (lf 2007251) (lf 1695808))) (node (node (lf 5435957257) (lf 132503030849709) (lf 105181121517887267174711324) (lf 3162383)) (node (lf 13745371906056) (lf 11732696719620923834398) (lf 131407143297191) (lf 3260783)) (node (lf 53328528744465) (lf 745549) (lf 62129856897071) (lf 138548935098396)) (node (lf 26940786663433) (lf 51132995510293) (lf 974903) (lf 1867843))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 468400752277372936) (lf 50583239688212) (lf 7986798647)) (node (lf 10805715085) (lf 132503030800529) (lf 53332690001951) (lf 3326223)) (node (lf 119307817394327) (lf 17114325167) (lf 9076870068535266164902) (lf 3187075)) (node (lf 87046201075363972919820304) (lf 12175328519692063703106) (lf 110620845065368920025317422) (lf 11274838056))) (node (node (node (lf 581639) (lf 1867983) (lf 581639) (lf 581639)) (lf 15772000427) (lf 135804653084887) (lf 68727664902236)) (node (lf 10403111059) (lf 34638307680279) (lf 53332555735073) (lf 3178801)) (node (lf 10537361555) (lf 1630403) (lf 132506789404841) (lf 1695879)) (node (lf 11476983971) (lf 13758931085) (lf 508967238012370992) (lf 13423181896))) (node (node (node (lf 79791760605864921497911300) (lf 126458199326806) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 123709622493337) (lf 141304358887615)) (node (lf 117108525703317) (lf 9076653869361651925142) (lf 15369789603) (lf 3293511)) (node (lf 86321998758028) (lf 1630279) (lf 1071986469458690218) (lf 100065759117336)) (node (lf 125355869667493) (lf 53331750363153) (lf 974931) (lf 117659958689846))) (node (node (node (lf 647199) (lf 139654083887216) (lf 647199) (lf 647199)) (lf 35737416622121) (lf 68725718605909) (lf 3195139)) (node (lf 118209782161559) (lf 1024029) (lf 61029942616135) (lf 3211615)) (node (lf 8191210140627843104918) (lf 468418346611163144) (lf 139104396091565) (lf 10469531676)) (node (lf 127005338443943) (lf 5704933395) (lf 1859795) (lf 15435874368)))) (node (node (node (node (lf 1597587) (lf 116561655005256) (lf 1597587) (lf 1597587)) (lf 97318121824393) (lf 1098997070630109332) (lf 17114783927)) (node (lf 14026940553) (lf 417827) (lf 105785658223678075989245982) (lf 3326231)) (node (lf 119307280490633) (lf 1144019320927797406) (lf 62129454243913) (lf 10470088732)) (node (lf 88521223381137) (lf 1794243) (lf 140203907735727) (lf 13892911144))) (node (node (node (lf 1630343) (lf 16913129596) (lf 1630343) (lf 1630343)) (lf 97318390292621) (lf 8191327264458147414166) (lf 17181942004)) (node (lf 46730922074131) (lf 531458844581576726) (lf 53332488618016) (lf 3195197)) (node (lf 120407194820755) (lf 46734412161093) (lf 128108474212521) (lf 14362402902)) (node (lf 8338730055520019054755) (lf 778319) (lf 141303419347177) (lf 14362706006))) (node (node (node (lf 110512261243017) (lf 15302656096) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 977398781112287384) (lf 1153061708313116862)) (node (lf 30238247673875) (lf 101717107875993) (lf 8634112179769926238370) (lf 3244363)) (node (lf 6375612447) (lf 98531217821735768159698950) (lf 1639371844329750604) (lf 10201194520)) (node (lf 56627600613411) (lf 101553901283135817486237712) (lf 1007667) (lf 131953610063926))) (node (node (lf 1302673) (lf 62126769446953) (lf 53332555767837) (lf 3285391)) (node (lf 6715326495144419672198) (lf 35738356211743) (lf 61029808136231) (lf 3342687)) (node (lf 53328528793625) (lf 8560262142083443769540) (lf 130307497500845) (lf 13892812828)) (node (lf 127005875364007) (lf 14698586323) (lf 16980549861) (lf 13423370312)))) (node (node (node (node (lf 2483101701) (lf 131954818023496) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123428) (lf 1761367) (lf 1144050110474928310)) (node (lf 7674638256168252833928) (lf 12282388643) (lf 140202699612375) (lf 3244321)) (node (lf 7969714099905612644488) (lf 4362477601) (lf 7584161865) (lf 12214255623)) (node (lf 1008894837821505680) (lf 5436448837) (lf 9372026984762365821102) (lf 15302197288))) (node (node (node (lf 40133852209157) (lf 123159530176596) (lf 40133852209157) (lf 40133852209157)) (lf 130304007577765) (lf 9076798001593970114710) (lf 69827243663423)) (node (lf 1677893637) (lf 105015777091735) (lf 1153045214564909216) (lf 3350935)) (node (lf 2214830101) (lf 117111747322053) (lf 7449976939) (lf 15436144742)) (node (lf 1315073083908046852) (lf 1827023) (lf 9445818464107210014928) (lf 16107536496))) (node (node (node (lf 112710479126669) (lf 15436906598) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 6376104027) (lf 141304358904033)) (node (lf 47832447049751) (lf 104465551409306) (lf 130307766132933) (lf 3178833)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 132507057873069) (lf 126454038577176)) (node (lf 56628540203047) (lf 123709085524113) (lf 549504032302579762) (lf 1597504))) (node (node (lf 1187857) (lf 11216124826914795094032) (lf 68725718556749) (lf 3211529)) (node (lf 13745439023113) (lf 69823216672815) (lf 4353927054535982366758) (lf 3342701)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 62129856929895) (lf 15302098972)) (node (lf 1384489) (lf 14698569875) (lf 1040503) (lf 14362001475)))) (node (node (node (node (lf 4630814725) (lf 14228774996) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034107016) (lf 531476438915366934) (lf 8523833451)) (node (lf 10134659219) (lf 417829) (lf 9371954918370892693662) (lf 3326245)) (node (lf 7969822190145161560200) (lf 581699) (lf 132506789404901) (lf 1105987)) (node (lf 3615787041520735256611) (lf 7315497029) (lf 62129856716849) (lf 12215222326))) (node (node (node (lf 40134926016521) (lf 138552693194836) (lf 40134926016521) (lf 40134926016521)) (lf 1062946280693907596) (lf 123709622509769) (lf 572024230268092478)) (node (lf 5704425477) (lf 135802505322663) (lf 7181492323) (lf 3342661)) (node (lf 86322065875085) (lf 954875284611965122) (lf 7449960491) (lf 17046757502)) (node (lf 125905692598437) (lf 62127843418185) (lf 9445818464106941382832) (lf 13087719478))) (node (node (node (lf 253969) (lf 131956831289446) (lf 253969) (lf 253969)) (lf 12819226791) (lf 122060489244826) (lf 141304291786976)) (node (lf 87421443301523) (lf 11946770586) (lf 9003056068993060733092) (lf 3195229)) (node (lf 14966579355) (lf 44535120453641) (lf 139104396091621) (lf 92369446043676)) (node (lf 96218610196643) (lf 8855378520966094717072) (lf 2007219) (lf 14227767360))) (node (node (lf 3288604689) (lf 132503030849705) (lf 1826911) (lf 3211535)) (node (lf 17593863946248) (lf 11732696719070564040734) (lf 9076870068535266394310) (lf 3285391)) (node (lf 53330676293657) (lf 876621) (lf 69826572574767) (lf 139648446742556)) (node (lf 26940786647049) (lf 50583239802948) (lf 8523800679) (lf 1867971))))))
set_option maxRecDepth 524288 in
private def p2479176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18442844a0b92de0cfc2714a0980d6060c349c67d0e0e1a4a503c6110a0128162b181bf09c5280e3f6865d0c7615d42dc4a018a5a1f9221ac52f09c510be21785e3086927fe3088351086927f605d840093f709a413882fd12cb259403546838dfe1a0a4fcc6270362152412149f78362265a4fac1b11111261e2fb898693e70a3444b49f1923608fa3e3c5fb0bfa1f1a44dc3d9113527be02a8140868b0c941a249ed87c60ffa4f5c8ef05b127a6173876493cf23bc16f49e58b9a189a26ec1bf098613724f1c0cd126925f62fb897c93c3033420f49df8bd610c24eec5fd0f9916b62d6851d0a221e622d6c5ad0f15276e388851d0e45276605e898c861b0c2c186807493af039c08e49d5852a0b6a271c4e30bb613724e9c3e3084127461e285a8936b130c4da49cf819a11fc21849cd80aa004c4e5c1b91393088c11d49c7844606ba4e2c1b10372222400980ad1387049c0a1404d850e013410e494b8bb2176c4a5448187d2120420e49c18c3218f24dec055137926fe2ef892d126226f60c781488cc71c1c33180068d7b1c1435e49bb848e16924dcc0d30f7926de05d80bd030519e63828678936b182c2c684fe936710cc21a83f3093926c62f88413081a0fb422849af85ca1fb236ac6d5070d26b62a4863293570a341584211858e084416649a9878e0d9a467c2c9058e097c467441581760402206c40d0bba10524d3c101054600c40d88214934b033407d49a3897e130444249a188da10024ccc999133f1734200499d81a2033c446499b878a0da24ccc4070c4e0cb42a484e0932f0a8c2ea8400932b034c30482ae9327106c1b3487d84ea21f4035467f8cfe01aa4c8c05b0481263e2b8896e931b0f8c200498b878a12ba4c4c0eb0591261e2fe87d2930b1b3c1c3498381ce10ca4c0c17f01f525fe020810092fb17e4431497b81ce0b3c16349798a46136a4bbc05b029125d605d840292e707841624971867a1382368c6e30cdf0e1c33786d092df016c1214955808203f240ac4c30a4625520c6c18d102925b607382c892d7130c30883510a42141244bc607112d25a6291821692cf008c01282b085ff01ac17f89658d061bfc3594963837a004a4b0c33d0815257e1f7841292bb130c19d852109bd256e2aa85b692b312441f9842c92af0a3415741c5838a08624aac1bb09b5254e178863c84ff09fc03a49518efa0b943b2494f8c32189a436c5f310d925362a984c509b1252e0f485048d97189c2e6861d0c3610041ff8387017e0ccc36587070d71199633286cb070d252607383510865251e2bd84850b85251615782ad01aa075c0ea888c92871c24333494184e60f2c2d4493f86ae14a41a9493d85b61174328493b8a82165c131825d05b124e603d8079063124de0af845d093924d61f1841e8c830d9403e83628c7f08cc1108149031e062403a45c38c82170c31f49338b92173c31e49318bbe01544964905920a1e82497c1910fc524b6490890f00e9248611089209237088448d492b86761362494c57b0b45249e1a88436924b049c45c49238d9a0e1a490c30105b12416477818911da01d413d8221120922061838880923f195448ec4950c1a1932482c127027a241248dc12500e924660dc8214922f088c16f4905920a004a48ac0c7122717c41f6840e92230a54487c12506060b6a41bc449106d19ce33986d4921b17c4207490b890a18f2476c2db05be0564476490984f601d2483c305058d24160dc823a9207079418082c29203179c20748ff83220f5422584ba91fb1dd43be877f0caa232247dc21d0342087a47cc46d095d23de172875a91eb0b943dc48f3850606fc10f48f185d60b6a477c29d0536004a476c25b00e923ae0dd821a91d315b426d48e7874a18aa472c1e90435238e22f839491b3163432548378896110c46c88368d8b1bfc36248e186a2184421944fd89fa194246fc5f30676137a46ec1e1052e0b2246dc013064a0c9c1ba48d99176210a46bc5fd11ab0a3415642cb8bca0b2a469c1e1052e0b0a468c255119f056403a48cd843e08740d081c491970fbc20748c98be218ba45ec5f30bce131c45e8410918f183421848c58bde15b431648c3837e14bc10c48c18892030c08d48bf88de101a3fac7f50025207e395881f00e922f6061801291770f8c20148b987e202aa45bc6550fc522d63c588130a5a205a459c15f026515f62be8577116301ac1c3867f0e121b32457c3ed086522b62378179095522ae26185230a0122a60ad80a701dd229e0e984f2914b0fb421648a385ca206240ac19500e916b628988148b5709942d685ab040606c426d404780d6011c33e87070ce9228609282da913f181c27985d30561227602a82428d0f01ac33986869137015404b4899834e07d244bc1d3055921de3038876912b158c26d4893850e012410e489187c6175a447c3f70bd92236003806b0cce1c2433f466d800e19b4335488b87e610da444c28d0545221e2af862a910b001c1c3866b0e0a1b3a1edc3db050e16fa441c0070ce619c2440c30900e921fe035827710fb19f438386a690f7064c0c5807490f3149c0f4821c87230e4400946698cfe1a04334866d0cce1a2c00381cd01b121de0e984f30ba60ab243ac1d70afa13ca439c0d7090e0bbc438c41f0baa0aba437c3c108e612ba436c33b081521ae42b850d10b1) (q (ReplayFast.packedGroup 6 0x13b406086ce827b16d411a86a8821b27a43de810d05a204f2118c49507aa10fc259413d8e921c743eb83fb027a1a8c1178253012205a43eb87dd0e3a08bc05d85fd082a03ec44481b104fa1fa41188241044221ec14487e308da12bc20383c5065a1f6421a87e484631f743eb823105ba04ac13a427d81a2034c00b816901760a3438e87dd0fb61f5438d828304fa1e1443d803b036607ec3f1899d055a11b425582f70ce11b2e3ee871d0dfa1fa43ed87d50e3611b44d085cd0c4e15242a5854d048222141108785050201d2351c74901761c743ee87d707f622240d8866b0a9208d411d8253044221ec3f1846d13ca2682335c23d0446004c47781fd824e0b6a09ec71d0fba1f5c1fd813d04aa07f403a80550122094e0a48145024e032209ec2eb0e9204f40b480bb051a17f41568415111207240fd89a70f0904f63a482eb01760a342fe871d0fba1f6c3ea87d70e36265415682af1112034406781b109da016c02a88810fda186431d89c108fe094c236813c84a7189c200854907c208f416a822711c504f6127819b08ce11dc24686e90dce1c14384866b0d461b340038387036a16040ed410d8f7a04343eb87dd0e3a04f411787db0faa1bfc0b4892f0122062423680750dfa094c3f482dd024e23e44c583c10fca1b2c4b18549048108be11789ea8dff1c743eb86a98d52052237ec28504fa01d231fc1c9056104f638e87dd0fae18fc0c7818900ea088416e813d024e08ec367c9630fc91aa6060801311de19a611182d88b6b16d433486a9046627aa354c9f1028919a602a89bd047e0304508463f851a1c743ee87d70cd21aa40d8863f054519a638e87d70cd11aa62da86a9046b08d44f546a9828a246c11d466980aa26f405680c11112004c0d889c88b6b090c02a85b48c7f02b431f89ea8b6b08f44b782210446089c477807500260e5409280c101be0fdc05543df8096226a086c10d07be1ef2112c225035d0f7e12a871d0fba1f5c0fe807500aa02444de8145015a04ac16a88890362090413ac7e50ade156c1ca41fd82b205740a2822f13cd04363de810d0e3a1f7431181fd0322063c440865c83fb16d43de810d0e3a1f74334827505d607f43de437d88fe18f20fec6230cb6166c3f68619094203cc14685fd0fb61f5438d82ad055e270431d8627019a11fc0a9824f0a6e0f7c0fe8785112e07342c386fb0dfa1c1437f866b0d161bac354848d01b60df405888848d53263406a80bf000d19a638e87dd0c46197413ac275110116d62da87bc8b7b0f5c25a45b588da24bc3f1847708ce0434175828d0bfa1c743ee87db0faa188c15682af04ea072406688810fda196c30c89c10c76166c23f8575049e0f7c0fe8785112e1f9c275853b0bae1f941f184c30a3e281c3f044eb870e161c36687090df10f7e22583d5096907f62ba81c90e3a1f743eb81fd088210bc25a83550b6a184421885e70a0107f62ba81c90e3a1f743eb87e106a60f8c2eb84bd09d61f9c2938502821b0f7c086878505d60a342fe871d0fba07f40b4892f0322063c44087ed0c32189c44b863b095e1f9c2ce85bd0fd107f61ef810d0f0a0bac079828d0bfa1c743ee87db0faa1aa415682af04ea22043f689c108fe12dc22584410fb21f8428e899303fa19a2354c3df021a1e14175828d0bfa1c743ee87db0faa1c6c3f18897055a09d43f381c911021fb430c89c10c76120c24284890c4e1f8429b85bd0fd2153428c859d110a12bc3f280bf0d9e25ac3ec45bd8fda186431385490bfa188c501851f0fc90f7e236892f0fc604343c282eb051a17f438e87dd055a0abc13a88810fda270423f84b70972112c22083bb0fb21f8428e841b13260d8c0fd83fd111109d602a89bd09da02b44fa410d84ea043425083de821b273417585fd0e3a1f743f1810d02d2063c0ac84af110201d41dd87ed04c6186431d86270a9216742de87e8821b0bac2fe828d0fc60ab40e489cd04ea1c743ee87d707f62714276805b00aa04343f488810fda18644e0863b090a189c2bd87e10a921f9c3f2852312d6282a086c2eb0bfa0a3415681c90e3a1f745008219021a013c0a183dd024a16fc131807489db051416a823a84eb27341758a25026a0a342fe871d0fba1f5c1568275138a063c4824275839207dc07985fd042a085c018804f0a1628043ec87e90fca0f144c5896909520d9c0a787e709da21d427785a700fe09d40c186a90dfe1a624e6c46d144a0f7e49787e305d617f438e87dd0fae27141ef847f02ca27043f6830700ea273406089bc87bf12dc25c844b022226f40a1814902560b5402d823d072a155c1ef4a25925e1f8c175828d0bfa1c743ee87d7055a0abc4e281c9042a085c0188049009e142c3ec8993138222043f6499388fe12dc25c84410776264c3f04a2388fe10b2510c61501da0b1a50fc02b005a1cfc30782cc943b0a54015802d0585286e073811694330a5450bc22705b1285614a892c942702ec4cb4a118446004a4dbc56309c522164cb8401036a06cc1f383e5110919a62fe828d12ce0f8c4f6898d066202c41508209040600fc1ae81d10842035c334806a8ce70e1c339869a8d271a4c0354671932e10040da81b307ce0f94003848f0ce21adc37746cf8162189c2a582a1070e1b3c36687050e1219ac34a8007136e073401f8204941f03344aa4a0d8986) (ReplayFast.packedGroup 6 0x14844f34a3d8fda194c3f44a3b8f76217451cc56d146f17bc3194a3584da05ec18c4a3382da054c07d4a3187ca115c2004a2f890a0372003c3e307ce001c06e4a2d8cfa19fc35c84ed07ce1004201839d066528ae0a6814f0c79061e349818694530ec41d7863885af0c8416b49c98b5216941e089c88f1f1e3c008800f0e09289e2bd85ff0c7128961dd84ac942312b42cf85c294170f942308400940f169c25285c294070ce429084d894031564319472f8fba1cba4fdc023004203f24fcc48901b927de17982f50d0127c61e786650dad27ae0bf81730ee91f0e3e18011001e1c924f4c25f03e5279e1a884c312d613fc130859703e215040d084da93cb118423586d4939b0f1c1de899c939315e436f49c5868e0d8a485c601121513562ff84d4934f1a04361834c9347159c318499d890612244584993807605f408049658082146c1044963820203ec01d88d092bf11bc255495d801e1c224a2c3e708011cbe008872e927f10bc2198645127d250e03587010b0d24fe2f384fe92770f044584937801e0044378492d8082146c1e2897f06d20ff425749238022003c387491b83a2246a490c47f0c99246e0e688d0920b137c26d83a5067d240e305859109fd240602a823a91e71a1c37748998bb62402405c295044606e40f081af0bc20b2416280e5060201d402482810429202606180e101be0454442804900e9201614a82c3058e184c16c822303e5200614e8a17001d07f614e81fc8fff04c4248845e8ff710bc218861106a91fe62f987f5898a17b23f8c29d05360e3a3f7c28f052219b23ebc76905b51efe14a830505b11e962f984e081bf0a741f880df025a02aa3c4c29b05bd140e28185e10a0d1da6098838e8e9b177c2f5829b0e730c942094557847e08ec2ab85630022070a397c00f0e451a8e30486a280271ce4009472b8e621fc2393c73d0fdd1c36386874c8e4b1c643df47238e3a1f5a390c72b0fe91c7e39787a48e2b1cdc3c4470f8e1e1da2384c7350e111c1e39f87068e0b1c4438246f18e2a1bc2376c7230dd90ed61da8898872b1c9c1ca46b78e4a1ada193c02f064d0c6e38f831a8b2b00b42ca4357876a0d5a1a9c3b506a50d561da8354869f0eb41a7434d875a0d321a5c3ad06950d3e18f834e869b0c7c1a6434b863e0d2a1cac721072900460088394801f003c1ca4013900a004a3f8c7fb00251fbe40480128e9b1d3400947bf8f7e004a3ebc7d700251e963fc80128f13200400947698ed2004a384c7ff00251c1e40580128e0b1e2400946f18f4a004a376c7ef00251ade3f88012871f0e3c0094327864e004a18dc31b00250ca6194801287130e240094325864a004a195c32b00251ad635b86b48d5b1adc356469f8d6e1a7a34dc6b70d351a3e35b868e8cf71adc33d43878dda0e1a035c6ed00d51b1e37686c68d3b1c1434e468b8e0a1a2a361c7050d851b7e384892289db1c2427646d38e121bc235dc7090dbd1abe38486ba8d0b1c24357467d8e0e19f21c3c6d3070d01ae342806a8cfb19f403546818d0201aa477c605128912e626184b891c709bc4fd48d180462672439c60910e513ae1d884ea917b0c8c4d143b9877224ea454c32b1179011e010804690eb181c43a404d8a62013226ec52309b9226e1f7845e91330c9c49f4897852a2482442c29512051bfe29688f283bb00940ee41d9804a076206cc02301b1076e01281da879f0eac1e74333863a0cca2c3c3b10b0d123e1d7848e891b0ebc2464335863a0cd2022c0210089010e0108042869f009c1a7434d804e0d321a5c02706950f361d583cc81bb008c06e40db8046036a335c3050cd51b3e2f9895c87bb17c44af433f864a0cfa029c02900a50146014805087670ecc1ee40f1805603c2077c02b01dd165612c889883e700b40f9449d877216520f8c02d03e107d601681f4876f0edc24e43f986520fe21a0c32506810d0e19283428b2f0ee42cb44cf8656133a24dc3b70935127e1db849e86af0c9c1ab4353864e0d4a2ccc3b90b310d5619383548d9b0edc49b46cb805622a2354c61106a213fa351c3e301a6107a341c68d0ce31a0c0354007800e250c344466b8c1e1942333c63b0b4a09a431c85a502aa09c42dac96505f513f62f085d909c113b6333800689ab15ec31d44b98c26140426a85ec886b074c10242d78646175a13ec51910b1094e2d185a90af209c4458423588fe1942119c46d0c4d08be2368996821b04344f4413d81222342086c13d045e0244086871d0fba2852117c9e90fae08cc38e813d045e0514093814907f6032438e813d0fae08cc11786a8846727a409e825505d6043438e87dd0c460c1418187ed0dfa01d42fb865b011202540a480ad138211fc25c87e308da27dc365413d85ce1d94119810d0e3a1f7414a813d08da1f8c0c9892c827b043409e874905ce1d9412982950e3a1f5c50981b10cd608d411d822305b6049c00942538466056409e874905ce1d94086871d0fba0c1418087ed00ea21ec30c80870fc611b44fc8a12846704f4086871d0fba1f5c1fd82e70eca09f414a8a19086a094c02d8233072a04ac16b44358cd608d4129427d827a043438e87dd07f60c04181807500aa094a13ac4fd059904f609e810d13d20a5438e87dd031e24b209ec9e90e3a1f743eb813d021a1c743ee87d706020c0c03a8055137a))) (q (ReplayFast.packedGroup 6 0xa3430381d305612d9e095845e8b3f0eac2cf4a31947e28c25a6c03d135120260048808800f0c84003480b8016202a4a4c615129104c60048130954b13345524a9d805a00bc28149c9890a2722333ca290ccd28b651f8a2c84a729f41294405880a2a7236ec3af0db90f0652a83c094630ebc5184155949605524e6c3af13992d163008b4495db0ec4576493b875624ea438c60910e12c060128b00958f18245634809859e20224cec3af13392b363028acc927f182c49f448b8c42122a003c023000d202e167880a919f2cf44674949888625223b7c5230edd25be2b4896e8e9b0a743a64b0f8c1a2c3a4c1c61513052a9614d8aa49407130c50147ff87ea1ffa491c61512452c5e30a8b4c94d3157c58b4a018bde2802415c55d105529962ac8a6894a3294453249038992240a49bc7ab126d037e06180de876b00bc1da4357805e0d5a1aac02f06a92d960a18b63824e1c1a51dc2e5147621a25b0c1a703e524162ec85e112092d7e11382de96bb0cec208450f878a143c1b14833878a0d8a3ebc8330022003c383422d8aba18c20b2c16508b60eda098c131053a00341c987d7045a0b7a5adc50f06922b36566842096b317842ec84da96af07a43098ab896ab18540ad4b538a5e136255cc52315710d4e017835296a30234028821a969f0a540f2830105892d361fa80eb086d2d2e1e384ac9693049c0a34b47878e0da25a2c4851216173420e4161859205841624b4382ca10da5a0c75b05ca1d2259fc6190c712cf6015802d059125ce14b8972951f2a3c210437387b20dca59dc0550289056e053815a9673186426a4b3788da121430c86270952167454f4b358dae0f3a12dc6ad0da908b612d822c966700a4016821c9663122431e440586420c742024b2f82fe25fa0adc15b01e12cb6249864c96570a5c0f682c896530a5c193408d842e023410d498985ce0b8c3f54923853226223b7c4c303760c9c28242cb8ede248a161c2cb0585254e2fb8952964f07c430981f28a0f184429483510a0d26662368998964b096c12f81ae94ef183453b40a187ee028422f4b23933e189a232c465090612aa590c3c509512c7e0738615087a22ba58ec465090612a258dc9a50599239616788e482ab092425784ab010605543404b198be218aa46cc6530c16236258bc51f09862c562f784d89627159431945898b121324280496f850625ba588c5f3074f0e9c19f49b58a3e26d2587c4950cae1922495c5f312552c362c6860b0c9205943254b0b80fa01e42564b09951e1072583c28d13292c161a48422960705f407f4b0183a207344464aff87460cfa57ec1b109bd2be630380d306922be249fc351127d2bee23684aa95f30ac457bc5d508412a3654680fe95eb0bc430188d495e7031c2064af188c62612245c48b0c0215ec31c4aef85e60bd44584aed8afe15e44584aeb87c602ec4d04929878a143c4944ae981360362573c50f06920d9a572c5cb0c4d2b8e14b861303da0b32077c3c50959027e219842d02c6027c0774ae189aa172c278459f8b3e24ec30f863a93930c642e1890b02e206042bf85790c4222c44e4893b074212a2510c42f086626cc2f5816514412b7e1a484f695a7187c5694add87c6107256dc93305592b66179826b0631027604e80d895af0fb42054ad58af613542e1861f13392b4e31088b095a303342174acf8062099410a4acd8ba213c2565c4c90bd92b26310863892770f2c49d4ac781a626542ea841e958b107c2e6890a95870d1c2114ac1869213c228dc3c50a36169a55fc17f06312af62e68a9e957709bc4b24ab98986141255bc44908212ad608e811b031e032a559c4ed0d820d2a557c259155d2ac60fe87270cd30a6c3344aad8c062ab2557c1a7045909fe143827e955b0a3417882ae95571b0c4c24aa9818e103a553c5cf0c752a9611581ae95470a5c14c83249543074c1034a9f8c02121431c4a9d880e282c19788b0953709840f84a99815a268254bc0eb07ea238247cc3cb02fa23e22bec53b0bad0f062d485a507960f042be4a958296054c2554a93849613aa548c817109225ac42f4a8f8ba213d2546c2a9040d2a2e30984cb03da1402544c47f0969153e2a783870de92a1e03f81008da31b641e744798da211e2542c04106cd11de23b8a838a9a189a540c3ab075e12a253fc0f704090ffe190831d07fd291e52383328e2f259c38b4a7d87560ec42d14a7b8986148426d4a798f521c4c3d188b08e6720943fe8733116129de1f985ec924f1844493491b855a246c1574a75898e1382539c2090336081a538c24f040d29be4178011001e1c9a536c5ef110d2576534895c94d71cbc2b287e89057159c2b8882a94d3157c2b5882b90560044007801292bb2164413856500222572528c56714a1299e2fd893494cb1edc2af87b294c709bc3d04a6185f20bdc33f4a5f82a203ea52ec03b02f604024e4c5a913920f2c33f4a3194621004521c4031485296e1018017040d296623084aa94af008c01080fe916f22dc3f64a5587560ec42d34a5387320e5c2034a518ada2162527c26f06312936194832b0bd9292e1d583af0959292619988ba948f00d400f8208948b0f0423584a8880710041ce8402948719bc371847a8dbb28c433e86710dba1bac24683e3117610041ce847a948328c42464a3f86420c7420149e78c22) (q (ReplayFast.packedGroup 6 0x2e564d087ea90231f9451c87a08deb17f42d68bd901e60b4c2fa817f0dea1e443c180bb052a269448346f5902205fc2fe85ad17b203cc16982e511ea2e6c41f80bb0de920460bf85ad10222f642fe85ad01e60b4c41c80bb0f961ecc37ac305112e1bd2496c351136920462fc8b95102217bc0bf8bb1147218cc3d3892d14a12e5651c87b49023130c29085ef0b922ec22d6c5ad10222e5246cc2e50f39204640887e50b5a23625efc2e510a5236646c8bd8975f0b9443048d98bfa254417288f517362e5c18281fd0e4d20462d6881110a60b943f148118be617f42fd85f917b217d440887e70fc21ef42618be4902317e45e488d90be617f42fd85f5098620441f68abb97c62e6a46cc5fb05ca1e5629a884a8b5b2f642f88baf0b5a1e143ca878b0bf217ec2fe87990f261e0c1f68abb0f360c1446c4abb82fe03bc23f82e30ebe18cc3c085710aba2d9c3c745ad975e17c45ec8be10b5a17e43f38abb10a116b65f08baf17b217e42d687e710a22f7c5ed885e97c32ebc5ec8be1109e2f645d78be117d21f92535c7e90aaa29aa5f4c5f115772aec5f3c6530c5d2aee4098b2f10b20a8455d4be18bfa17ec2f885f509862f843e4884307da17b414b82990e552f8626185fd0bf617c42fa8be10fc21ef45f2c3ed17c70a542f64be1898617ec2f885f510220fb42f68bdb0bfa25945ef87cf052e0a640094bdf8be22f7613789d18c6628e42a489d10f4d259628e8519102d20461a98811136a2124137896505422cba5edc65314d92ebe5d785f917b614d442b4bdb975e10ec1f688e1019a14d43f2884f02fe03ec0568912975f17e42fd8847108a14842618baf12552f662fb87ed0bee28ea5ebc02b005e10ca2c7c30d0c9a192c24c858f00e92f5626181bf09bd2f4e0e48bd185d60b0a5e7c58d0a012f361f7878e924324840774bbb895e115c2474895837e130c44a453587da2eea1d4c535075108e629a8238970f14d45c34b838a6a2e0a11bc535046d2e5e29a8b96944314d4510427f8a6a09fa007c535001d200629a8800901314d4404480b8a6a202a008c535002104f629a813c861b14d418648818a6a220237ec5350df9233e29a88ce936714d44d949bf8a6a26fa498c5351261063629a818c91db14d44764a158a6a285203ac53500e921ee29a887a9797130c2b1892a97932e4c4304b9b97361f425e3c6cd08612f1647a87a092a326244a84bc38a6a20045264bc1865a10324b4c76f12d1252e29483511295239e20588e706812efe047809504392ef614d8724977710ec4364bb989222ede1f98b66976b29443dc856310c92ece32f863097631eb451c8838975f21142b687ae975b12ac1cc84ac975729443194ba987ea209a5d3c0cd15fb0a5416445c98b8e172405d897505460cb457e450f8692143a4bdc615052a25ea5d1c27306312e8603e85a6973f0f142d3405180a208522abc349083914d62ab8534973b05a407f4b99817a10025aac2c516aa0b0a5c6c485126920be0ba84aa8a6b14d44174b858b9a289a544c485115907c60d381f0940f033421149cf81c20b2248bc5cb09e524262f88632906f02ec4c04827824e07f415b80aa8ffb060434347dd8d4e09e23d5c41909e91bd607d80cd100917161758b8a85270a4c06782b08aaf0b943ee4535904e17bc319856d0f550ea60b08b4f00e90ace41c80bb0ea90aae15985c9055508e6111800b122e08e45c68b99046d0e1e30981ed15c6040c1624343817608ba144c5d30b8a0ab212bc9cf0c79095612b85968483281c18c4237846e002c48b822304722e342ab8858846f2e5c0058917044608e45c6829b046e1efc16c82eb06122204484807710b61e5c41287fd0fca20e43e58b8504de17f412081b112ae235418c8ba3111108de0058917044608e45c68237173a08fa11bc59b172e002c48b822304722e3414d800d04ca2e7c0d881a5037208dc5d0851910b620943fe885d0bee0b64175813d04aa0a2404a83870022052431883a9015a032432f832d06860a8c2508837151224ca1c3c5350a8e15d431d85a50b4e18841cd83870dea15425d2c4ed0db20f325d1c0bf0162052c5804ba18016245c1118239171a2e7c0dc8796973f002c48b822304722e341208b9d970a216a5cdc2e50f7908e611c86689397078c4e349098016272c1408908972f19a40058917044608e45c68b97170f17c45c34b9985ca1f925cbcb890fc92e563ce82e50f092e4e17287e6972326bc4344b8f85ca1fa25c6c1bd170609025c4c2e510b5155e14d822305b20b7c0ae82390016245c37e8b890aad25c60de856f12e12e2e30c890a8f131e2418c4b838ab62e0a3c4c17f11ed08e6111800b122e0a6c02d805500222204266878902ba28541878b2504c608e42a34b898446002c48b829b0372272c480805b002213343c48b2502ba01d25c3c00b122e18cc5c2c5710aba00422abc23f0ad2155a5c1c56f002126a601f89a8933b050c0a3808700b9245e09587f1122d02be05789448b3b16742bf84af095205f44ce4b818c42120c31c859d09512dfe50086330ad61f0a5bec2eb13812dee095814496f315543184b778c7a094431c45538aa6136a11dc22104752dd609582da96e7217417887ca96e306d40d9866c96df12545b6c441096d2dae0a581d10d271a4c0c249c78536132c0dc89c696d3) (ReplayFast.packedGroup 6 0x1954462475383ee0b4c0e285fd0e8e17ec3a98bd90bea0c1414a8907058a03ac0f6870c93630b8c3bf4987859e07a4161494b94761fb2490c4970ca124664bb833e91d317bc0df88e89227003c38648fd831e01d2475c00f00221c2243cc27f10f1163e14283df831e0f7a04ac58d0a3e157c2c785b7012a16e2470c56d09c119ce339818490bf07b4282464f83c223aa2e4c2eb0aea11fc327404b80961722322c04b00e917260c7811e8b7f09bc28d44fb81821c8a1dac18f14290cde4de8a14861b15c45d9430b8caa192215ec509076a140215bc51706c5071615b81c50bf227720e2c2b712fa0dac0e285f90a4a2f2215bc2b7057a17f45cd42bd856e261c0e282bd01e617d432a85fd11fa1ef424a82e30c921d8c3cf85910c5e18c42ee857116ce1f0a15bc1c5057a17dc07985f50b7e2e4447e830512a22f1415b85ad06160b94086430b978a2ac44a842b788720fb45eb8495087222941f6833703d21fec07580ed09f61944185830d056e21ec14084b5064e023c48c44fb8b2613ec03a887b050212d40478327037208622dfc1c5057a17dc07985bf0caa217c47e45bf8e7e1fb4171877f0f76272c50a819300aa2d8c0a2450780121c520e2c5fd0bf22ca415e81c510a21f243f182e30eea1ec418281fd13961caa0e2c5fd0bf22ca40e287e70f9a0b9417187790f6a08dc182842983fa1c520e2c5fd057a10a45cd81e9038a16b405d85fd17362ca42e385f5172a02ec28345ad8fbe10ae172883e885317f45238429060a2ca2214c5fd057a10a43de82e30ec61e7c4e581fd0e4910a615e81c508520af42d6842b0fc916b605d82bd03d22ca42fa850782fe2aea215c52309861722214c7df05c61dc43d689cb03fa1c821b5c5f90bf6211a0e2c5f50bf217ec2fe81c50fce1f843de83ed0b5a1f920e2c2e503890cde0f483ed0876252c54b83510a522f5c28285e909962932143c40f06d6104a0e2c5fd0bf617e459482bd0bea0a1c3f387e10f7a1fac1f681e90be210a419b87e90a4e163454e8a8b03890cde14382bd16521fac3f185f50bf21f9c2fe87bd0bf61f842f881e9066e1f641e285170c6615242d185750f4215c42ae872f092e19aa214c4c311c217b219bc5f107da10ec1a88507085a1914317428796520af40798429066d0716329858f050e16fc2dc808f0ace0712214c5fd0bf217d417188fd07da066421481e90a4e16342818b7f085619aa47ec5fb0bf22faa19bcbf307da17f42fc8b290bee17d4171819908520cdc42988fd0f6217c418282950c660b6c50c8571025624b2214c8610ef21ed42f88b87060a2f8c51c8a19099d0cde5948bf3066e05fc2fe82e303320fb415e85f701e617d455c81e917ee02b449088650ef61edc2f8891316fe18cc2148b67105524862fa89b10cc220641828920936317d42f887b310261ddc4e580ef13620c1414a847f0c660e9450f8b67178506661f687d10ec61e7c2f886330ae215740cc87c297ef05fc0f48aba97eb0e741b14b7f860a2c6e14a82cc95770c1414a8b1a9573130c2f98abb0bda238438c87f116fd23860f489ff15710cde0bf83ed057a17d421d8bf506a214a4470842d120602b424b840d081e0cdc2f88a6e97eb0b8c1f685fd0bf217d443087cd0ef21ed429a85f1060a2e1c50c84cf17c523861f6843b134a23825f9c5fb0bf22ca415e80f317d717d43e3884703d20c1414a8beb05b52fc60f2807497db247426f4199892e2d9a0abc143028e055c043819897d7056c1664be58b2e1422594c5f7165221725e0c0cd106d2ca62fb87ed057a25f429184c31652210417288690b9317bc2e44b298bee25f426185f5057a261c0f48ab90bf621341f685f3152317b44ffc299165126d62b8863092b7003c008871e925b003c008872a923b0cf41ca800f00220c9236cc00f00221c522d6c5f309862f8a15ec2bd0f0a0b9415e85ad17b217ec3c985fd0f061e74292c65510bd0af62d68bd901e60b4c15e85250fbe02ec36c87d90bfa1ef42fa8955019a241e14a89068db317ec3f0843f0bea12542fc87e706a210b42ee85e70a4a1f7c3f285210b9114962fd87e1092a17e43f385f507da10e445288c7068e0d4406687d9008214744aa80ad17820d9215ec2e501e60b4c2d684a117d61b642fd85f917b217d45f682bd0a4a125448e88590c92163442b491d8bf217ec2928bed123a29b45878860923b17e42fd852517da17f43e7885f860a2472292c9b510890af65ec85ad01e60b4c2508beb0db22fb42fe85fb0bf2149415e85ad087e2f6424a885f07aa12ca443c2e30ef1217e2d680f305a612845f586d910b10af65f682bd10c224b443242bd887e12542f7891d110e0d6442f87cf15220af44ff452597da17ec2fc85f510961f1c42388490a4a16341ea8a8b12b619245f284930aca003c38f46d9817617f42e385f504de146417182e514ba27f44ba84030db201044aa8207019a072457e8bef9736291e3e586f394721e7a36cca470d5e1af436c86e10de60f3423d85a9070a1542587c58d161d26d61a98847136a21225f6c6550cae21925f5c2e50b5a2f645f5885b0caa232441c4beb97d617f42fd85f90bea20fc430884b0be60fb42618aba97d719545f4c5ef0c5d2f962c685250b6d16b62d68be18fc62f7c42786f594721ec22d6c5ad0b8e1bd43ef80bb1022)))) (q (q (ReplayFast.packedGroup 6 0x42e085844908860c344d3c95105c61dc43bf876114722a22186c30d0c2623d417282391652276c393495b890a2b723c3c3ad134d0c36085830d0e7e1eec5b184a38bde2172186c44908860d6427282a501e6128c3c687870f221e4c3c0848507c6299c20e834d0d821b24361868f17f60c342558bad05d6118436f861f1215128e22484a30f5a0a5411c890f112e2a644de881e894703cc15284e506b2110c04e84a3061a0bac4e98bfe861b0a542218613061a121453380cd059a0b1c0168111137e2d8a186c29505b604ac50c8bfd12b6166c1864bff949e0c645fe84851216170c5d6861f0c422a4a5fec2391092163c555ca1500121c7a251c31313a6128c1d68b451041274e18f8b450fed14ee011802713a61cb2251c31306b2139429d846b08c2128c51c863d0b9a187c36f86c1069a1074422453b86260d642728397147221121cbc48512162d144f684a90c3e18841a68397155502763d787a30f5212141f18a67083a0d3436086c90d861a3c5fd84ab175a118436f861f153e242c29d82f5013a175a5fdc3e302e20c4c574890b1416100c30f89848217042c4a8810b12912fe6171877117ef2fcc3b0497d92fa18ba4a4c2e312331ddc51c87608217042c48c85648b8b031c4928295172e26f450a802b005a1cf438f85c5059915962d688f505ca2522085c9190215127e3c8843d0be2232424f86330cbe15542b289870f1d2fce2f88b95919225f631985670cbd042e14a861302161d4c4be80e7020a2e54226497d965625f45f5c0c7153125f614a885f121e25f42f8897282170a5448781110226042c42f8973172b17c446481430c66197c09585550b3625724b9c81f137a1eb24b5c62d078a25aa48cc3fb089a039c48c897302222cac5ee4973972a246648c861307f6113407385df0f8e17744878973022203045958b3d064e0e3c1db843692e717bc2ef85db01ce2fac11c81c712e52fae2ee85df01ce184c5ec8b3d022a231c04281410d9a049c193843697b317bc2ee85df104e1c2248cc3fb089a039c48c811101822f625eec2e516512cae3098b2a97b3184c14a8afd167a07b4526491992322e561fd844d01ce0a545e282e50e7a26f4463423f8ace08fa48cc623172a044c1fd844d01ce184c14a8ba91232132c0f6823712e617b40e38425141a0dac0e2c51f0cbe071248cc3fb0de224643848bd794d2197c4624ba9852a2ea25e3c17109552f0e1728726972b0fec22680e7052a25f63098b3d0ea60b24163811503de07b41818075010a25f45264ac585d62b1212ac5050a06132412a4a89908a2a243bb4b878f261e44544875e96df184c14a8b3d14291d4e083875296c70a543098239142a26f40608a4c965303043934a9d81821c7a54cc0c10e41276e14a80e1024e1f1c0a1498787de2d9a4bec1270281249614a80e1124925ce0f681af15c6244e16a8142918f217c487807490bf184c0f787cd86020b323e3c1130ea7063c467471987ea03ac05586cd162d17d614c83f501d62f1c055436b8996217a0e2c3b90c59025604a836b0bf217f43e681c50eae039c4be85f50e320b3c4834719812a17e43f380950bf20dac2fe87cd038a1d5c073897d0bee17d41718779060a0a545bf8a1f0f6a08e450a807103e5164e09380aa812b17f42c9809517351bd617287e0812b164c2fe80950f061f2c261852311d21e7a2c9cbd9060a164c37a80e7012a261c571878505c61d7c0fe87048deb164c5ec83050bf602543c982cf0bea261c4b986f381c21c7a2c9c1c50e922f6418281c5012a1d0c17187410e8a272c0fe870c8a4b15c412141998022244a04acbd90bfa07140cc8593012a11043a38525168102562c9819917b217f42fb81c50bea02543a487bd01ce1bd43f582e70eca1bcc3d046f5812a1f9404a8593033207143a484430fb2276c3f1409597b217f41728095178a254455c8b9a812b02542fe87cb0b2606643a9809517b217dc2fa80e7152e1ecc379c305052a241c50f8111066d02562c981990ea6110c2fa85fd17b21bcc2f780950dea2f745d545938bf609d6548884483332f642fe85fb0bea1d4c0cc85930fc21ef424a80e7118e10bc2f5830504e9164e5ec85fd0b262a645cd418d892a1954217802f031a2dba2c9c75303322f6432a85fd0bea1f1c24a86490b26149438c818d096d1f1e32a85fb0bea1f1c3d7822d060a18c4596857112b528f611c81fd0e4506660cc87e50bfa28f45cd8a3d17b22a661728b28947b06642fe87cb147a2a5e1718776947b2f6431187b3060a08dc0fe870892931cf40638336927f0b94425419983322a7449f87e317b21d4c2fe87bd12921f642fb85c713b61fac4a88bc5060a0a5450f8a99066d276e2fb89db0fd228f453649db8bde14741e2863312d715242b68a630b5124fe2fe893f0de71bcc5cd494992922a5c4b58965805a07b4194409583ee25944ed8653012924fe3a98a9d17b20b9449f8b2992a22f1455cc305156127460c78116927f0b945ec85ef0dea24fc4e88bb50c6527462f7826f0a32274249fc5ef01ce148449f862e953b17ec548ca9d0fc106663a985fd0bf617d40cc87e10f7a2a443ef41999572066455dcbb10b5906662618bd90bfa17d42f9819895230fb42f984c315222c7a0ccc3ed05ca0b8c2f6829503312ae62fd8a9d85ca212c51c87ae93bb) (q (ReplayFast.packedGroup 6 0x1dc2322c48514ce0a9408982eb0cd209f42d54113875a0c7c1f18485128e242c2e1861f0c4216140898266899f0b8c3b9409d821e02745f9878107f317c406389250c6618bc32f859b0ace2c4c2aa83f908070bac16d812b126d0fe64e987af090a242c5a285c30c3e1884133816902861bc4095801084cf0eb418c8bad07f2099c1a484ea84fb17644be411382e20604120409d821e11341ac82a501e6044c11c822b05d61e0404e87ac84570b6c0d282d90256176411580110c5e2c4c32f409d8a76274c3d7890b168a12141f1861f0c420eb42e18a670dca0fe40b881810482161404e424195a619c4201868d15d1044e487810f089a000412087990f261e0444b8113100a0bac4a3879b0b1e2854004870482271e0408881130b6e1c12120c90f021e11341ac800104fa209c0f982b505860bac4e98645048212144858b45099e170c2e6861f0c42009c1d686e507f205a40b88181022a02b406084030e2a161445846458f5e1914242890b168a045430f8621004e0eb40b486e507f1209e18082c304b20b62322c0c10de10fe618c8bad095a09b44f842b58052191213ec001021e11340888113056a09f42ec85ab05d6274c1208b45090a009c1d685c30aea1b9448982df02560fe2372c26f0a3227221fcc5ef0bb620ac2a389bf072a070c4c8427d921e225c2db83f905b604ac31985490ace15b4415827d04de16942bd871487f3243c44b85b70572244c1fc45b78012049c4f78074899f20ec40f89470b1e20f2120c8470a2609021fcc2df02560fe42f686330aba15b42674241908e2ff4137857b04810ad6088810f056a17742db42b58222000422682b503fa1bc2342ca8105ea12144c68a6709562ba40c0868b13ed0ad617582b50b6f209c37842b58bce1ebc3da89470f6e07043d981c78abe14ac26d410f852a071c000844306aa185416482c704be07cc08782b48b630b8c3af42b5801a0ad209fc2390f01043e30a81c705920004163825f16c218543a982c9058e097c59e844306aa243c16f80750d9a10dc2ee85b7021e04fc31786330cbe16cc2d880968b6f04540428148838f0a54088800108860d5438c85b7038e0ad630a81a506061a6411186e505bd071e2db81130222000422183550c2a08e40d2868500ad069616681a705b1015e487800b0c2a0ad41808075034a2a940a1812b00ae05220d2c1c7034a17b41f981491402015e02b80108dcb1b3444581328d8f0b8c38746b58ae218ca2c1c56d118a160c121469985c61d822dbc1110002110c2db46858bba10dc36681428b6f0d5438c870914721bc22d5c2cd05b209640f945838dfa197a2b2c48514cd14e64258b8d107d14a631d85c30c32121442544a588de2762212c7e1090a07a4309821d84aa17345d3841e800308743f187ed000212943f08485059e07a4309829515fa2cf41628161019a042417588790cbe10942248a670fbd129616781e901ce248c5958722884b1f843f1844d11922e2c3f5421d843a000416781e90c261ec457e89c701c21caa10ec001043a0f9e16781e90c260b8c3b08afd138e0d3e070870e84ab12140f48613121618e41758575058a17a415e421d80020b3c0f48613043a1eec57e89c701c21c1a10ec001069e087412a82cf03d2184c14a8afd0aca232459e8161021221e432f4255859e07a430987ad138e2bf40708720843b0b3c0f4861309ca0a9407983fb089a0d640278529013a0874141827b0502095401789ff02c201d21a7c2cf03d2184c0738afc821705dc5a5400182161f8c00089510eca1e845f987df017a22fc1968bd70fc900060858001069e1f7a1c2c6e50e0611f41c28586869f10f43098295069e041c3e3434f8fc61fb40638613038a07762e28bc4838b17c446481430cbe18cc095859b14d5000609a810b0fc61fb43c287d50fb613941528001038a0d6422187e1090a256c533834d0d821b2418686b50c3e242c5bb815105f507160858785026a00043f187d90a3a1f940e281dd007e0f1c257836908da0cb43f58a690bde0ba632f862e838b042c3f187ed0fca0fec2268489095611b40e287ea83bb042c3f187850fb21fb43ea871b0fb61f941fd844d026a000415281dd0ce21acc17d81c50fd618642368233138218ec2578537139907163098295098617bc2f683f5084a25942f784c3141a071428241dd8c260fec22680e7052a1f1c3f187d90a3a1fb43ea87db0fca130c09a8001102219745e287eb0c3211b41198b77095e262c2a4848307760ef43f4854f0a3e160c2db85c10c760a14175824d0d8e0b342d5802d126100063f187ed09ca0a9407981dd06b2110c3f0848507c6256c533834d02961b0436486af0d1e2ba406c84031176000419941dd87f61f8c27282a5089a1f6420b851d05d2018403f803f135229cc0ee820685d31f8c3ec851d0fda1f9426183fb089a184c14a82e9091205342e189c10aea1fac2f785ed084a13fc28f865f12d61fa2174c51d0faa1c6c3ed841709ca060c34b86950d321a6c36186850ce20d3c17487eb0c3208cc5bb8483094a0d9c1b18039065e1fbc36a85830a7218ec2eb8249049a0f9c5b8820285d3188c174410b8216276a5fdcbf30f611b1e0a4811116dd07760ee834f0d8e1a924edc2e305ca1dd442987b10472276c5b185ef109d276e004872a861b12ac5d684610dbd) (ReplayFast.packedGroup 6 0x1b4621e876b0fbd0f7e06c871d013a0f7c12f87de87bf036400087e7013a0b3c1fd876b0fc2113402783d905d6234c16181e50e3a1c8c06089cc87b3013c38e82cf0b86251c4e085750fd21fac4428531122209fc03a83df119a0f642af85ba861b187c1208a95029611ac18686d109591dae04e876b05d625ea4e6c2e9022a20d60c480748ed7000422183550c2a027438c876b0eca11bc5cc476b859e185414a8b3d110a25ec181807511ba13ec174425f859e031c174888508ca0c0c03a421b8b022a7a06cc21b000203643b5825f019a039c3b9c7730f8f2f2449f84230692228a3b5c4490b59097e06c821b013a00041aa825f089a1dac3b9c485127d1dae4a882cf018e0ba4442846505d60c0c03a89c10e79119616782e912220dca12fc25f1399036610d809d059e000406c80cd0056039c07080e50212119422488351076121420f85cd144e20f4298827f11f61c82232c46508991b1e26784230b670b8c3b544658be218bc08386330cbe159c2d985af1199036610d809d000203642218449106a20ec44582cf110a244440f82e915320784469804d05d6251c41e40d9843603643e38485139a133a06cc21b013a000406c883b110e0b3c36340d9843602743e389cd089a17c4167888501b2096c17588d305861bb438f81c906921444584425b8b8615ec17186330ef6159c3b040d9932207dc15280f30012026440480df02d201d45258077095a2eb412d82f505e6119445f8ad30d0e27dc51386db0d160f3c06c8b0488cb2eb4525872d0ee62b4c34384650c72160436a425b85c6096c3b949cd887a222a3e3c00106aa086c04e82cf04be1134363c0c705d21b1a1b2c34906c91ce619487388d8f17c4442862f122218cc32f80750b6616bc59942e98092063c08a425f859e185421e88dd15320a544f7421b843600045d7821b04be110c363893f090a0ba40668a668d8f0b8c29dc2e50ef90ba604e84430582013c167888505d22f7408a8529831223f2174c88503c2234c175830300ea013429489c10af62192160c2e50e79097e1fd809d059e00041aa844d0c2a039c46e825f08fe10dc58b85eb0bba2cf4526425f813a0fec226821b01ce185414a897b04be0bac0b487c713822734255425f81ce18541678295110a25ec57e8303167a01d417581e10092270408a8b2912a1086e04e82cf0d8e086c01580e101ca000422180cd141a22b416085d90bca14ec24282cf04be0ba229dc53b14ce01d450ec2d904521c7a506c565108d22b645682cf0a7627a65a780748a7701dc4c8853b14ce208412f88490af6289c52285c30c3e1884577425f809e14c413f88fb0e3d086e12f821b0ea709f434c42bf81060c6210dc25f013a086c17582cf058607f415f421b813a0b3c363804f0ea6045406080ad04be110c15f821b115b121438f876790161eba15fc5e5005a0afc0f0839105b209f4557421b8bb224cc15181b1043614c4174475384be0274167858f831e062444280750012002c13e86f084bf1b1c04e8001052a097a1b9ca1d17e20b0a12fc44306ae013c16781f7167a0b1c16482eb03c2097c2c784cf110e12143a98115015a22b41818075128e22ec3bd832d0a620dca3a9c2c705d612140b488cf095601dc237825b890a1d9c3b689470c7a170c18c8bad0c3e18842c2825b04ed163e16382c904be0bac59e84430ea60454060871f0e2a0c0c03a89470026163c37846c7852a0fec000809d13d20b3c36380ad089a039c30a82c705d60d5438c840108de041c3bb471987c217341be84368d8f0a5404e82cf07f6113407386150592078400083550e321b1c4f4c3fb089a039c1aa82cf13d227c606082950c2a2cf416382c903c20ca41c7843706060eda4f4c3fb13d211324f7c0e70c2a0b3c59e82c705921d4c38c81e104be04540248329168601d24f4c29501ce18541678b3d058e0b243a9825f022a0124488807493b70d244ad49cd88de1df24b5c46d13991bf62b186fd0485259614a8afd13d20b1a087c295021d0276000809d12d61fb43f187eb05ce1fac30c87e70e361f543ed82a501e62f144ed87e1090a2e2c54f8b7713b21604238846d08c61b7c3ef86b108920bec4b287d893b71d9411c86190e361f6c079843d08861f7c1aa846d13b211fc58b872293b32ddc25584a914560204504496b813a25ac4a849cd9382271e18984aa92d702744b549bf961608224c8c31f06421fdc242841c92d70b9439e87b904722ca419b409d813a2042462ca9f09d2175a24fca390fc9060e4c684ab09522a5457480810d161a5c0c141118fca041e2f786330c5e157c32f409d813a00ac08281070b560cdc3d84107820e26c404e80e7020e033448984cf090a299c4454107813a041c08281110f7608e45b24111813a039407380cd02221e4c2428a67093d044614a809d020a039c01580cd066e0fe43d685650f5d0276000809d022216ae171877482231cc408887b1142a2fcc226858f0cbe2314427407980f21a4a088c2950f62185444b823903e60b240888ba90e55043e11585aa813b027408789b092cb0544582410f813a043c3dd8bf3089a1eec39f8a150b1e197c462885c926306942d5409d852a027408789a712270fec5fc4179890a274c4858b450b86187c31083ad0dca099c0bc876b8ef20d243b548bf8046009c211488b85c6))) (q (ReplayFast.packedGroup 6 0x3cc06c84cf0122046407087af020708dc38f40738c2a039c08d81190116233a029c00100a601cc3ef82b90206031c061872312a206b62f881ad0fc21e8433482eb128e18cc2b387e8835b0a5c30a83ed08620a1c36681ad05bd0ae603982b9009b26243f586190e361f543ed84e500020a940798765009a1f842428b8b153e2ddc51389d90b0211c423186650cde1b5c35982fb00be28ac0a884ad08460d241e7404d81ce013215cc0730221099e415863280e7014c039879104ce031c2d842878be217b2133c0730b62014c0398791000208fc46c425f810612b212dc5f316b908fe2f88af3119218cc207865f0aaa0e945e6407380a6000403981030436254410d823f0483086c26782e3090a1a643b885f101861c3c33482eb04b508fe14a861505c61d843b880c307da1c3c21882230d9a0b7a10dc0c7153208e43d6407380a6000410d802b01ce0aec0398951021303342678485083e0f84171890d0ee101ce084807311e904260008109066e1eb210dc21b12a2086c0008053047e1a6444b84e50002133c4c88485117e05e413e810482f3121427282eb060605e44858947168a170c15a861f0c42099c0b48116847f139430a8105060626cc1aa82e30ee217c41f682868437014c10d822b89ca000447a804d0b5a01cc2ec85e3081d01ce2e285ac809b185402681050c2a0c0c039802f1365043e14a890f0c2a01344d9810f005e01ca10dc295121e000408487ad0472225c10ac81f031e16dc3904109852a24541fc405380a604240dc81f38eca0b9c0e7c1110fd506e6060872304721e82084c0530212068e171875f027f030409f870482130424171853b032f1a640c1ca390eed042607982a501b20b94029810300020304089810902cb2a7411c87ae82272ca411c88f482131854272810f060626cc1938239017b041c3d9405380a602f406680e70aca1f8205ec05309ca03cc05e81130eca129408487e082270a9409a81090fc212145338811030611b43f541098c2a041205ec00105d60ae40848765017a11bc25284010fc20f842e6837d0861042638e84e5000201cc02687d913b61f82082c295126101ce181830100ea0ad44e8405380a612141f189e100a601cc20b83fb134d01ce029807308ca0a9407980d90f0209f43ce40d992b60eb42428a67117e105c4c883e302260bd41798685062211ac23080d91616090410d88b081b31184235851306920eb42428209040e06d427786390c3e27944c2868f0d7a2ba4524407380a6256c1a483ad08ca121453388bf082e26441f184e500020a9407980730f161e043ce8295021e243c44b82eb056a242c4a385c3022e16140b4830d057e12b2039c0f3054a256c2428a67117e119420b899109ca0d5c00081130a260bac17a80730622036408b8169095a0eec1b8832d117602fc05882a115d2080c34481cf09d90366018820703922c6a039c34909ca20643d382950c89014e0298072813b041c4224073899e0a5448780730123063c3d78239155501ce26787af112e16dc11c871e80df120c52c405381ce1854272809d00a60a541818073059a06940f9405381b2039c30a800113660d1c2fa82e505c604243be80530ef601bc08b81970122021c082876080df13940738615000226cc037835481b313940738615000226cc1aa85f500de045c0cb8091010e0364084c2e30a261d7a06cc347064e068c17282e30efa014c3b0823f0ef5027606c809d09ca185407382e500e60a5418182cd03e608dc11587b8813b0004272804d013a18542fa806e813b027400084e5009a18542fa80e707f6045c0b48189031e26cc017807511b627fc0f582cd164a179c263843108fe0edc1c58345144a0de2082c5670485027600084e5009a18542fa80e7013a00a4037810513fe0c9c0d08303059904160738615130610bc2f5832902ca0684166406f81ce185400089b300de0ad206cc00109ca013430a80e701b20db44c189b3085e17ac03986cd02ca0b345b082e081b3000404ec6150bea039c08b8189031e26cc017807500df27fc19381eb0f99014e2bd861509e213dc2e581c909aa18e4175847f13be0b32026c0e70c2a0d544d9806f0312014c08b400181b21fb4000809d07be2134026810510c62104224881b0692144439f82cf019a038407281090842174427a81c9037104164d888410e7e097a026c0d90fda2154000809d07be213439f82cf07f60f8c171844d0efe1dac056810501822684383886903c2234c46e88850606176403a862f009a197a0dcc7070f7606e410a827b050201d23b5c04f0ed60384383880b0f751dae39f82cf022a221441a43df88860d5407382cf05c61dfc4f8861501ce0f7a2d5c0c10e291196242896a87bf0b3c1748295110a11941818b3d00e9036606c87e3000202741ef80e10f62202c39543df87be16ac3b5880b0f6116ae39882cf139a013c08a88850b5620d61748834939b11342d5873104bd0f7e1678615088623741aa83df0ed716ac368c0c10e550f7e14a89ef0b55036604e82cf0002036438e83df08fe12143f0861501ce110c46e8355086e2c5c19443df81b200043f383df019a039c3f086d10fbe112458287d88da3299c3f043df81b200043f3809d059e0f7c3b286d10fc21dac3ef84490fb214441a488cd883a17342e8863d17a613d23b5c4a50fc1) (q (ReplayFast.packedGroup 6 0x1bc451804f03460334172853883470b3c46e811b97ba046a0b2c02f000218540898950809b2304193402b805e0b3c000802b009a02960458424809b1c7401782cf00021f9c02687e1090a01bc3ec80a50eca12943ef8165009e1c74167811d11821c8c46982eb02b2251c06587e882cb033407080e5083e032c2e68133944e1fa2052c2cf090a01bc3ec80a50bb2178c55487df13c60366167848500de1f64027811d031e06241b982eb07b1029602780a5019a299c20f87df07c217c455440a5859e045c46e8722809b0b3c000861501ce0364026811306aa1d94027811d02d202942ee85f108621f7c23f895e814b185400080a50fc900ae09981650055060e242841f0b9a09520bcc1e90c26148c3b788e482cb0f9c0174133800200bc01582cf0c2600b40458133059e184c016808b03d2176c2ef82bd02c20b141318075009221e41dc8bb2826707a430982cf0266121410e413396c61eba045c1e90c260b3c073804d124605e2015c02b0bde2a5c01585d90bbe00bc0008113026612142ec82cf0bbe17bc2f88839126a033448788dd011604fe060870882670b3c59e8b4f121e01d43d78049031e08e454e811e82270b3c06c80c10305032e0278112813b013c19d852f06e900ae01587530195022e0458029023500ae065813f0002178c5548615013a1214000802f059e013c08b8165019a00ac5338133107104fe00080cb0bc62aa4065813f020e215a09fc02f0346012401486150bca0b3c4878075110a0c0406680e1143a121409f41a38c2a0274242813f019a059601782cf0002163c08e413f94ce108c1a4880e827b1794487811d104e23f2089c53104fe23ec46d40cb805e0b3c0168001022605940658357152e013c167852f0c9e0ddc1ba88db1546038408e8093119d032e167800101b22a5c052c2cf009e039c01680a5118204fa052c52f059e013c073811d052a25ec467813d0126087c1bc80cb09a602942f64165805e0b3c0008355009a133c1678295090a1b1c06682c705d616cc5a24113805e0b3c01680010226013c08b816510ae060c14a8b4f121e01d4025818f018e047441c80cd1159060e16780e7009a05e646e832682cb0b3c0278117026714bc32788da805b00ac0168afc822f0384060811a822700bc167800106aa0134083884510ae204c242806f8a220d240374103837e14b44b7833f136d01be50388cc80a70f8420e404d81ce2882017c053005e0134037810303e5043e17387ea82071f9c309800102061fac30c81dd018e249430980e7115e0fb4218847f0c7a0bac57183268207031c14a86130e3a17c457981c50c66243c317840f031e0e9403a865f07de1cbc0f785af0b1101be017806f0fbd0216585820680df00bc02687e70c261c7438d87db000203cc03787eb0c320b9c23689d912a22f1423f848504721f84073843107ea0ca2037c111005f01bc0d1802e80df00bc03782e30a760b94089406f810a00bc0268103018e221c2678485117e264417186130186031c14a876d0e1e0e1c2658303050e1a641f7813300dd040e042802f0206222c0838a888207041c060870904721eca042c949052a039c30a8623005e0004060890f13660c9c11b80bc805f00bc46c802f020e1e5a017c2e3005e01ca037c5f105b60bac3728266805f00bc037808511e9024603b8a14810b0b94042873d024e0ed40a1406f817a013420b829507f202444878991090a000444b806f019a299c4b9406f912e184c14a890f12e601bc59e808a80df184c2428295020600a40168117059a05a41758bad00de0c64527890b0b86187c549410384722f645b14091852a243c3da8239112e141c50a818f0b6e1c52017c02f00e71d840c18950805f0a5402680010122188c017890f00e6211c3098b3d011603843d7829500e6040a048c93f000218542fa808591ea015e17282390e4d00be01788470f5e08e4379889704720a54487871f001216dc0c788c6805f0a5448786230c2a039c2fa810f1366217c0178075031e045c0428141064e1b3457182370862177402b404d809a014e3f1805305c61dd436882390f61014e17187750f621cc419b404d8122013402987e1090a00040b287df018e030c3918951035a1e840668ac50cd105960dc84a50ec9014e026809100a61394000861501ce28841aa80e70c2a1c74272829515fa2594163800d03d60c0c03a82b5023a063c065813f12a1036630a80e7144227fc039404d81220134088809181220364063895101b202440618053027e0fec120413f8be20a5430a80e707da2bf459e8a4d03560a1a084c33b0a560dba06cc053012203644a88001052a01cc49f848507f6139411580cd00561f1c0258a1511e90366000809101b208fc2d840d980a60a54000807301220fe41fd829500e6133c24288bf13221a6444b8109052a01cc0bc88048123024406c82e304361dc206cc00109ca014c10a8091054a036409f8b8681b303cc06c8165099d085614a861501ce288459e896515fa0b1c1aa800d03d60c0c03a82b515690246000805301220a94079829500e616b4172893f01b21e72048c2e3052a188c04887710f5a243c44b82370429024600080530121022e14a811b0232209c045807481230a5403980910ebe1e4c487848512b6299c1a480cd0f16046c41382b481230a540398623054a) (ReplayFast.packedGroup 6 0x11a003c4c509b5001603285ad00ca00045a082e512a22f1405d8853100e1cec416817f13020404083829f002e001417882ad0f1224e4036400582fe02ec08082e5100e1cec4168107002e0a7c4c0873d0fa202f417a82f3000e11ac08c809105e60bd44fb8ad30d161a740db8005033a224406e4119802e02ec01d8041036628b2003c017017627f420384af000e0d8403e81b3008d02f617287d1036202ec0bf8101105a1cec4038789127209940ff88d9017a11ac42d82950e7a20b439d8807121e285402a889d0dfa2ed41dc8ad915aa218430981e9115502f605d8a0b02fe27f410d85cd0179041e05d817f020226044448a13054611ac08c40bd838a18ea032c065023d02660808acf063101961718065032d01b60cd824711a1019605e8001056a09dc0368bb100ca0bc457a8aad05f60acc0bf841501760c6449c8889048e005c0cd88d080cb041c2358623056605fc20a8837017603343cb87b3046e09f408c82a30362019417587cb052a286416d82c7059a04ac106898f11d50196525893901321224143806481330c640e180990e11070e0e1890b0c7603741258682838711ac30f8ad313ca092c3478a2f0b8504662ea828f052225d400c84ed0cc61a2435c833306c20d74256895b13f101b605e8001056a09dc11f806d05e22bd408c817f0385046610d8a81042901b608c80bd052a243c17087910f5a225c40f806d00aa20e40df858285c3086c0f982b302fe105441b80bb142612bc00b898d080e294c06e83610d121abc19942b38002070e0838754817b02f40838a96817b000405e811905e22bd417d81cd03a2041c5d882b50eaa0acc0bf8415006a258a057c0af16e2284a05ec00103ee0b4c08380bd04fa00b40e18a14856b0c8418e87f312ea1d2a143c61f0c79070e44b8623046e07dc3aa883902fe20dc066880505d6293c55f8a5104ca070c44e427780461ca441b870a847f188424189c70c79000600082e11721087e01f8b0081172fcc3dd40578af62b82000c00100ae1f8c17187750f62046c037c2390e55015e037805701161fac38e821d043e08fc173876517160bac2068bc50cd207f4192423f8fc22f1414382b4843f1fac21e82e70fc21d945c582eb147a2f1209ec5f11195022e037813d00ad01be045800100de015c045821e80df2e6c172806f109504ce1a08ad6811708fc045805700020b8c5fb8915026508fe0458057000210f4099c13300df1214178828d12ce274c57a82fb047e21cc5a285c303020c5c277824f00de1e1c28b89c8826717c45ca87ae81170004099805785c216b4170800100ae1fac173827680af2e6c02b82f113a6022c49f405791ea015c4a842778fd611b430c87650e361f6c0798bc50472276424287e1005e1c8a02bc02f00ad05660cd81da80cb1184032848902b1085618c8215095d022e178848501162b6a12bc3e10b9a095a10dc489178d071618c84af0496071210ac2470389022e17882fb004a121411f808b10e6256c2e181810692093c10d806e82b3170c17d89e5042a1ab40ac857b0632032c13b421588d6170c17d89e509d6056410a408b85e21214045895b0b8624cc27782ac85c302f424f80bd000228e417042fb87620ebc2e142e18c462a5c11b811b0e110b5e2f787b2857f06fc5ac423b84f608ea15dc51506922c2215cc4851641095e12b8956856b043c3b24287805e2e5c391425f972e0fc41944255900e186416b4241926e28043d9423f890a0bc44a985cf0b9a187c31082ad10e610742e184ad049e13bc115c93b0b0e13ac38183c30d0d087e17282e30efa1ee40178b970e4d08760638950805315ec014421b8b8618f42bf8a4515a50856508831883e702c44a241ef853a223a08dc0c1053a049c0fe82df0442046c0a141eb853a049c5af800e83bb074c28984f7113e0d1c56841c7954e0ab20e2c08300d6167c35582768373081c022ca5b008906b612782ac835708e438241838bde060a0d1c2390e290686334872483070d4430885210986279c08181c6805f030401741659022043a0acc1710ff900960118025055504f62f8897d0f4104ce2f8897d0f3d047e083884e805f0a74071802e823705641874119820e1f2a089c12b0285040e28284ff03422a6a06cc0810d25032e03f825e814b15d40e485028117105c4e9895b12160eb41a6861f0c420e5c360846b0dbd01be4a989330b86187c38b83b11285012e2eb863709e500be1fa8592800300044a5402989e6172c513400180521f8c5ef802900021dd417187e280572e1420f400180522fec000802f00520b3c01587310f6208e450a86d1009500ae0178029109e17bc317865f02061ec2014c02f059e00040158029014a1fac4a887e70c321c7401782cf0002022c3f0848501b201bc07080e50fb2032c099408b8c2a044a014c02b005e0004014808b059e24fc08c80cd030504660f48613059e2cac1648299178500a601589510002047c2ec85e3155200ac0b2802f059e000408d80290092013c3b980cd110a01d40c483030232234c5ee411b8056059449f811b019a121453385ac823700ac08f802f059e000408d800b0279047e0158165005e0b3c000802d034606ac072811f009227a208fc1ab01ca031c167811f031e27a20d5c0c7059e046417488cf0bbe17ac5518410834724fc24282cf1792))))) (q (q (q (ReplayFast.packedGroup 6 0x2bd40d581cb03920cbc089815301ae170c3d785750af61ed430888ab0f65044e17d802500d61a1c35286ef05aa045c08981db015a03660cd888880c3166c03c830d038a12841718179047e0bec311831902960364030857f030a18ec2d285a70d2a1a6c30f862107361aec36a847b07fd03662cd830d038a1284171863500f200b41a78179029600941b8823701b215242d386330aea176c2ec85ef15ea07243d9811b04720c9c284871483571e0408d81aa847f166c4a48078846f052c06c85a883a309bc171802d038a12842cd830d00f218d40bc8519027e009418c814b01b216a42a482b3038e24640e5c11b04720b820e3ca370f65052e0a58a2b0b9e0aba0bcc59b00f200b4523413f8afe07440e341178af6072c26a40b98a460c3a016c1c50b3601e4186837105c602e41678635022e04fc0bc880b112e08dc48883930c2607a411f802d01820cac193839117c908de1f3877882f3099414a82cf0f6a184c0f482c901c225a43d9413f8c4612842bd84d50b86173430f813f0f661d8408f8191048228c40568112822f07142cd807906e20b8c05c830d022e08dc18c4117859e143428b813f0f661e9c3b087b50896013c08b8178846f0a5416784a10b3618d41a7823712220e1c11c88970726184c0f4823f005a0b2406080e706560e442cb82bc87271cdc03a85ab13790e1e14a82cf0f6a184c0f482c9067e038402481790f650d3e17d857b09aa169c2d2821b0b86187c310839b0102053c3394237852a0b3c3b087791396184c0f4834f059102e617183710b3601e40e28295046e1464286851701721d7c38887990f2e1e2c18183010322184c2f784c3089601d4500811f0bda0f5c3c7845b09690dc62cd82b300f1077630381dc867f0a541b841198be60cfa010c02102310df601288ee82231864088422b876208aa15dc60505750de62e38718831b11040c643758be2239a06cc3ab01b100a62ff802880af17fc02b41a5852e06921b8cb3d07510dbe3028b5a86db18044ad436b812a26aa074c29901d10d86013878686bb147c44a43458c1e2f8a1a1c52317a90d0628f8bca867f131c4b8432f812a255a191c60d12410c863078b7e863f183c483431d8c260daa0f8c25903e108de171807905660c7409fc623123208dc51c831f142a04fc4de431f80121c2218ec07905c60a5431a87610f0209bc16a87b3072604c45ba812b0bde0c0416f86330de2165c5578549098e16942bd87b50c262a2c25c85090a420fcc1a9430f898623a2186c2eb05e20b8c18681a18ec61e7c0fe81a0861b0b8c03c829505d624645ba81fd05aa19a4170ca390e110b5612087b3023f17bc08f42b38e8a28e43aa40b98a321d7c3cb82db0bde047c50080b8826f146410340978b4a169c1cd83cc80f30714250807905ca1cec403882d10ca095c05d809702f60b8c091c1110c7a28cc09b40978e7a071417582f10fa20a54171877d11ea0c4c50c8415024600c402d8897142a21ec14083d1012d0a1e05d831301f5095e17281c50eb623d44a88191046e2ca44e187268397170c02b85cf0c420abc20d848c82f705ec5d140798c6a196c0e284a105ca1e7439d8807105a219413782e3053e0c6403c80bb02da05ec09b81118c3e188408841378c7618f42bf86dc80f31e7439d882d100e1464171877d038a0a7c47a82370eb62ca4137831902d2128409b861f0c42044405f80b10542080c104803112720a1c3e88079029e052c49a884b0882286a03cc079030a072c33686968223173408841378eb614640e2829f11ea09bc18c873b105a0b8c3be873d0942135431d863d145621842bc857f00f21a4c104807710b60a8409b8a310bb20f8c50a884b0fa2110412b429f8e7620b440382e305e60bd414f80bb0123297418989f7012210543f7811905450a7e17887d1052a0bac3be875b03221ee411b8a19165225dc09141378986146413783190eb620b439d81c5094218ec31e8a2b0afe04dc06c80790b5208242a481b109c229ec1968369103104de23f8169026e04e44c68b6d109501e60108078852318544b6428f8ad624da0a0c2d502810a1e46a8b6b12ad09f60938012828b21ec0a242778082081a091cb7514dd03a60748123015508fe4de8b6e84370c7c19184f082af049c0ab8b490156016c1fb81ea838b18d41fd8004817304ac3c74091817202420e1c5630b810446521899e80cb091c43f4005800200143ef81110fd6071403281c2842b04ac3f882da83871fa40d887e30e921f7c236861901761f543ed82330a922bac50589a1080e1f841f0832d073e1f942a784e309fa14dc28f852b167e114c1aa8a2280cb001400087490fc61f7c08881c500ca1fac05d81b108da186438d87d50fb608cc2a4854b0a9a16743f28b81080e23e40e18985065a007c45886bd09c60924199850b173d01963f580bb00ca11b430c87d50fb608cc31d8a0b080e14dc1cf854e80cb11b403241c580021f8c3a483430fd5070e244814d15f5065e12684f2823f15ac3194111800a0442083c67b0db5019605d8a0b0e361f543ed8401131a0f842e687e10c7a18ec26a847f091215fc2bc87e7045612bc0be840500ca1f6407e80cd124d037658580fe817b07240188218812300d4080406d84721cc449681eb0721019600b80bb0802101c2e683e50c7615fc5768119065e) (q (ReplayFast.packedGroup 6 0x293c0bd826b0132033c12286330ada1f2a067c0c9002e19541d38be9136a1774116814711d5005e52b802107f603cc1b880bb065e105446b8889056a0344067819b002e223204cc0210f3e1e0405d809880cb295c010831902821f3c401882900c90506064820d04610196197841511ae0504068893900c908c606487b705ae2f9a064c95101e60b94416880701922364169823110a605045cd8bc1063d08c607980c905a62364172873d178a02ec1338295060a225c50a831f05b621ec066815b092a08c44aa881884cf032446c82e5100e20b45cd8141851a02ec04a8141028b06d44444141804228d448d40c985ca2f14064885302fe2ae405d802101e62e6c168809991ae22240e481b1013103261728bc515720b945e280bb00420fec5cd82670e7a0c2418380f3160e222442581b1092a2edc0a081450191099e5e282e51561051e2498b66828301d443d82810281021e0a380870285051609381fd03d60c1c0a242458fa217bc3e54231887e16f210fc3f3092e087a113ca6512ba155442c41a78c12069a109c6570461044618282c4804301e4172802110d2128c171802100f2084c18982e510d20bac3bf80bb0c6603ec3dd855d0ae2034c3eb81110fa5084e03c80210e7e0bac10985df05b20b8c3bf87bb16ea07f4334822707121f5a109c02100f20b944348213109a0b8c3bf87bb12fa15742b88bb90fad084e010807905ca18cc4344021862602ec010807907760bac17180fb019a034c109841701e60a541228033123109162cd82238ca60aba109ca470775083632989a2820b0b1c166821305a500ce3df831f05a60c840f282950c1e24445ba81a5053e194432586550935008618982eb0042133c3d7823903fa1c7a010c079077602ec1fd80f304460c441718a570042105415a8a0b05d60f0c07d80cd063a183407980330ec61dec3b0834f063e0c840828295143e286444b849d0ef2082c1068651064614341e084990596152403a8059048500ce17583c30c1a07f41c38033052a2ef2019c0f305d603ec06681fd05b200cc122816d044e06943e1811f0f95069616c822705b604940fe834f063e0c840828a1f093a082c10680750c9622742b8862900c105b63cf81a50de100ce17582db14960c7417f899300660f32023c7cf0f6e0a540b682da8043088c52b82e305d601e41dd891f0c1a02ec1fd80f305da0bbc1b88287019a222420a8a0b0042005c1e18919070e0f442ef85eb04ce0ea40238b0b076a11fc218843705aa28e4229835110d5099e13387b687a30bbc17682eb11e20f3616c8b75024a0f341d4804700ee2c2c23f865105aa097451c873500e90f360b687b6878718342cd86530c9a192c24b858b12ba18c2111c2eb0776247c17187750f62088c2ef86b5070e01b2111c73105b20b6c11382230256049c1c4892c875303bc01e83a88777254417282eb15622f121dbc0b508de263211ac5a7095a15d411a43b5935a25021d4c8f3091d0e4e1ca8392874f1954317439787ca10021c9c00f00c10e1e24b8bb686e3208c142c17f149506ae1e9828503550c5e1d78316869f0a5408d82d3063d0c760a68a5e85e720841794317875a2b74410430f8bf62b72186c45d11650bd6307866b127a22ca179c7f70e5a22c214fc545155d09f651486191059077e32c862e835f077c0d741c5828e050c02a88ec82db08e413e4111852a2dd203cc0790bee071402e82f3171201e62fb81c507f60bd403c88f505c6044415588d9037e02ec172830f12a1044617282f511ea17dc03c81c5094220b4403873b0efa02ec52e8111061a0c3c40c851d008225fc14f816d062e18ec31e8a710db90c3e11c852b136e0cb419c88bb0e4e07ac3ff884a861b02ec11c873d036222243938b9b024e28540c98b3a85eb01742f78baa8557236447a852d0ac606fc1418243074e26da12bc2ab04ae1d44171877103221eb411c8beb13861c8212bc05d0556095c179c8590cb2268c3d942e184ae017415587590cb2268c3a242c98cb223fa157cb790c62159c4ae8b750ec1095e2fb8256855717dc31a8001038a1d4212cc485158d08fe3da823903d61c5211bcbad166a12b210fc4370d96117a0a2c05b0289050602a8141120108662b084d883a312fc27841a781a6069a0e5c095000906ae2b485c0834f2bdc4ca41a1881e102c0628324830b0fa420f40a588ae0fa420e408981a6022405282aa82f313142a94123867614bc45488de822f130c28f84d9063a0c92089c039043d0246062870c80bb00b4171805d0176044a02ec5f7005a0714171805d01e60fec17582f105ea0bcc05d82b513f60244188831301f6105406681a10942188c2cd82950236048c3348a3910d62954088811708521de2091c7a90f6a044428681168237184c0f482cc822f15ec51385a700fa1b72048c02d017627ec07983fb056a0bcc17a82f105a6045c3e080910f05045e07982eb052a0b6416d8b5504b2069c59382c7019a0a1a089c02d13f628fc01685f702f60bec0e284a100ba188c09140898c062a9c4ca40618022293202ec59b0bee01e2016c5f706e218d40e2859b00f200b40e8823f03220184285850d0a2e06ac0e587b50f661e9c16a811f009e2dec09886f10376078c02e8089043101862cd8079047e07141b8819102f218d4186802d03a21284030827304d6) (ReplayFast.packedGroup 6 0xca60048328871300241c4443580121fea219c009110110c600488ec80eb002403a411b8be2046a217c489145612aa0fdc00907f61c3c5f5873883bf0024214870d07120e3c1c886350bee00040ef85f103f5077e214870d0bee18d4000872104ae01742f781df002510a600b8721178617c413b41fb888e07ea13bc6330e1215b43784057869214442bd836f019a2f4402b400584ee0012064c0c90009056e0ad8004811302240024117822e0012212cb57000902e605c80048207040c00241838306001220ac8ab00090d761ae8004880f2c3c00243438686001215ec2bd00090d061a08004880b272c00244018ede00121ffc6a900090fe6534800487ef2c3400243f3940600121f3c90300090f9626e800487bf205400243d98d9e00120f3c1e70009078e0f1800483db07b4002435186a200121ebc59100090f4e265800483d307a400243d18c1600121e6c61100090f0e29380048777148c00243b58c2600121d4c52100090e9e2728594872f139424e41f589ca07d21cac50900090dc6281800486af140400243558a0a00121a7c4ff00090cce2c6800486471324002430d8986001217ac4e506ad0b4e2728598859b13941aa42bb8a3e001215cc4e50a650abe27286168447119c1cb421585ca1c8a03dc20300f608120d1c041086903760be80dc801702ec4c640098016002411186f114721cd2002c7e7110e1ed410a800510a206440d181490286016c157421585ea20ec5c98214800b2e4c002883b042b0b4c3bc82cd0e6e21842f887b5038a242435a82ba800b0fec002886305a61de416687b5042a08e45a4871482d70f1458e82b9090a11cc256810b02d62bb406785a685ff06fc470409d8892027216bc12b13390b3616b82cd10761ed40d182f58eae005c3f34005812a128431a800485c3110c4eb41a38182068a166c2cd0f690b5e3bc82d385c61f9a166c7e7110e03140d1403383c200ca11fc3ed087a103a10ac7b50e6e015402d823f11020852165c52b12550b1e30e84630c4d04fe17b813e858b0f54222810885831b2c217414f81a203ec18e814f10e10aee2ae86d8855f04ac11f42878bd2177c4cc4231878e12a2117cb8314e908362f881de834f17e42888349034d07ce28e85fb03a60d2415d806d090213dc24385d3098212fc14482b104a2035411840c98c162b2a032cbc50fd608343f187e50e361f6c3ea80c90fbe06ac236823903e60abc03280ad09f608bc5058b23080e26844c68749036a06cc5b88549065a0e7c1f087e11106261427184fd0d7e152c19987e906b2255428f8453019a0d54219406584721c741438723053a0192157c2390e3a06c44cb8a130e4602b43a481fd137a2202064c23901921c7415782c0841b083415ac10d0fd508363f287df0be60ad438e87a1058a05a443d820d088a10e43ec87e10082225c4dc80fe858b1f7c3d082c18472032414342b589421d24497829f853e2f12157c74d0e4601960938064853f08e427d82878472050c093872284ef130c4bc404d809e0b3c30a80e7163e2374026426b8c462f12086c623021a2f12133c09507e610b44ac84970001091613482710ce1038e1fa80e3086508c64d488b10cfe0ef4276803906cd071609587f10389036e15882ad02a2036a111c2c10e390866091809d03760c9a0fdc3950022003c1928329081505660fd815880571804015420d8e3a2f144a8823903420fc4391420b84e2081a0e8c56f0ab61cba01ec03d1605070e28a8276834f034c0d38acd0b92108a0d5c1cb0fd9069613882691161065611c874482f71214211417382f618d40b9417b85c21d420b9c74517e62d02088c60f022105b62bb81d082bf08e4030872282b7182c5e7415787de21b20a3c55f0c6505062b7855b001d046e21c8ad6820b107c20e80d706c1033e31c85c304922b4a064c0c50e4501860628060813314b40e140798f5a04d40bf85f10c4617dc3d487a30c66089c22a83ef02562d9c23f84ab175a11f4371866f0c3e254c31e879f05d62752037c195000101b62fd83490a2213d2032c08711d9018614e8156800f156c00340598a6206fc19d89b6808f247410c40338376085a010c60f052a0c1408f8a0116ea07f40304017802e01e451d40178192005c3078295060a0b6c010803313d6033c34c4033804205fc00b8079060a032407981fd008e166c019891f00de1ec2010c0790192005c14a830505b6287c307802101e6019434c8897143201b404c8a4f019e0b8c3ba875f063220dc13280cd063e0c8408d820b093a19ac17a815f00ea24f440080590a49033e32a89b5165a1934400830c80db225c14a830505b6183c329864d08ba057c18680751002029c08281aa80cb005c18282950c1e01e406480f316ea011c2cd8065112e01b40d24065802e011c07980790192166c0198305123e07f430782a50f6220dc066816c80670a5418282db02b600ca023c017052a0c1406482a500ca0834023406d81762692032c13504461eda00bc0c900ca005c0b989eb0caa2fa43bb401780ca01b406782e300420c64135817b002e1d8a067c0650d320324106809985c61dea036c065019219545f48a9680cb0324010806502fe02643e48b070f62210c1c3806d023e213a04cc0c90caa0e9c5f485dd028e1ecc4da822d11d5019607982d10192188c010831900ca))) (q (ReplayFast.packedGroup 6 0xd241e28ae70842108c01b83eb090e0d3e336818c82d715d41a74001800205aa0f9c00103e509160008244834b00040d240cf8002033a089c00102250f560008ad2876700042da43b1800228221d7c00110f90eb60008b00830f00040c3438b800229821c1c00111610e06000847886fb0004337437b80021b7a1a8c0010d0d0c2e000867085e7000433f406b800201aa133c0010cf906ae0008984831b000434041838002238a0a6c0011179046e00088d0822f00041be40e383d21052064c06114d9024e397800f0022077a034c745002e1e82033c0010dd21b9c36186df069605b2000c7db00020b94416406387da0324186846080a70ea4186892a80330c5c049830a8003000402980191019014e1c1838106f601a403380630fb6046c0d583fb002e05343a782f3079a0d4422180e304ce014c31a825700ba17bc0c18829044e045a029c7db0356005c3a7838300c601a4033837b070205341798443079a0d4413388310e660ea40c683e700a505361d783ad061d04163048104829705340a542d794720b5a0d1c515034504fe301813e808f0e2c02341238892048a0bdc60102f5038e22180e2875714b45024367894219721aac4a108a10cd6250865e86671284330432f89420eca18bc4b717c10c2e2598be085f712ec5f0418b83162f82165c49117c10b2621c8be0858b11045f042b788962f82142c3d517c109f62498be084bf12545f042138cae2f820c8c19117c1064e0c98be0841b12c45f041e7888e2f820e7c65917c1072e32a8be0836f11145f041ab903a00644068001104a0c341d481b70355070631780618ca6196403041b78ab224aa0d5c5f1023600644068001061a06341ec833b1256014c0d883dd0ada0fbc05681c1045222243e0418d8bde15ac1f9411b8002209405c87a880a7004400786b6809f0f341a883548033013c28b80190f1a000453e854900a61ea2002c5f3037e0012029c3ad07560d8c19683e51049013e0278be100321e341ac800110520f0c02988310666195c1ed840706a60dc40f383f700e9014e00c878d1052013c5f083af075a025413e87db08f61f0451482fb0b9a0bac20e882112f61d3c00b820d1039013e250804f0c6a0182027c3ad0756013c1968053056e20a2029c83100321e341ac8001104a11943d4404f80321e34000804f103a20942f983430f51013e41280190f1a00041dd818d105a0c341d883ab07f22c5441485490a2e168a00cc001075a0eac04a851d00321d3c1b1832d009e207418b882500a62f8408d882d031b11b4540411b87620fe441485bf0fb5014e000805307f220a408d805d0fb5046e00083cd1062125448f830b05d6098c0c680cd01ce0cbc3e040538002025413e88310fb6101c0e58828809f0254196805317c2013c0e74053812a0ebc1d68053104210741f081ab105a17c41d783ab0952292c09c811b082506ae1d683af012a014c410841d07c20eac25484750eda031c20985f31049014e1d783ab087a014c41684a908ea103408dc0c70ed9014e21e85f115ad013e2f883af075a111c08d882100a6102a00cc51d150900061bd83af075a0eac04a80010ba6174426081ab17c2013c40685110aae20841b18367003206dc10983350d7a1b841c0837b075e0eac2548a4b027211f20dbc019065a20941bd83af075612a4236881d066a17cc1f68ad70d7e104c21e869f015a1d3c1518041036d013e027881d042706ac5f08825150211b44168a390f51013e02788310002209425e83b1075a0eac04a85f30676084c414850d09ee168c2a48b5309c21e340e987a90f8206f435b83f10689084e16585630f51073e41682e50fb506ae0278831104a1f6c3d482e513ba20b2027c0950002172c5144001904a025400088290a1a06aa000c1cf0f1a0ec41d68095035613e428881c9101a013c31a821305920002109c74f0fb60b14030404f812a20c4027825f103a084c18b404f97c2013c3a782850fb5013e02782830f51013e02788c30f510b263ed82e505c620b4164876c88f70bc417d42c5802e207412fc2c50a6a0bd20e7c0950a2606aa0e5c3b1075609bc2d341ab875a0ec42784155949605542388af082e708e412f81a082bf0ef423884ae81170a6c391406180c2057c0e74079863a2cc2030c061136201840e5891312a101860af8079012a00040b98017107e1ee411c8061085101e60b9801700f2022c4204079839617c44be8be102e6072c00b80790b36197c4644173812a00040b9875c82bf0b9404a800108f606ac0af87a088f7188c4a8427b850209ec03a425d837e158c296823d04ba16e2235c1270863021c218814288cf0b3c21f44658ac614b40df89b705060ccc1ae85bb0be62bfa21fc0e1063d104614c89ce82470cec2f9804f024602740dd82f5087e0fb4061841088c329dc48e432b898e0caa0adc2bb061a056a071c35101c50b5e1c582d687a7156448442198892086214bc2f70afe26ec46b422987a60ed414b85ec809b01341668b1e835f0a6c11481ae838b0fb41e685ec801300240e2445d801214a210cc009043100860048020834300240d041238012048a08bc009022d097e004825e88b7002439c433780120cda13fc00904fd115e004876888a700243f8444d80121d32192c00906490cae004832a871f00241c7443f8012236a1c8c0090721) (q (ReplayFast.packedGroup 6 0x2ae070829900920b3c06188b9015608441b985e1025e0fca055c049059e02ac0ae821703ca01d2055c0e105320b3c13f820f02c205742f18905018602aa019c2cf03c200cc13f80e506060b0a065c5f90a1a15ec48b84d481830d2428885f9151d02e616483ed0c1a1032048c3f10651021611386308103005c02f8a510c5901ae03587b714720202035c06b01030b94432406b8f6e0b8c3bd823900d620f400b875904ae219c032801280d708e42f88909044e0024062827680cb03040fe8433060e0c240c785b680bf17c42f7825680970354015cb7103190076030862a8007000c17882f905ee17f4146800104aa0a9438b801d01e6012c24282e7005611c4231806b02d212b402f863506ce1d943f48065178a11743c2828304ba1f92035c001003a012c173800305e20a7c3b2405f890a0f2c07c83d5153d012e000800300730bc43f5402b80720ec4255401d854a0a342fe87170002095400182f9090a01ac59f82e70aea012c040875101a60374015836b083e108c00e808503920fa41a384ef03ee11c41b88aed00bd02060358001090a02e406580808097000c1788749012217f4242806b167e15d4001841701a600ac1b5841f08460d641a481c907c20d1c1aa804a812301ac17385fd090a2cfc152828d0e2e000412a8003015a222404880d3019e066c1b540918e82065404840cf890a107c1f580dd005603f41c5803709d901ae152828d0bfa1c5c000800305ee0be424284170eb6034c35180dd06d6107c211883f00d607241f085cd068e1a9454f8575005613bc1ac8355009602b4444815901f9012e20788990bb20e52021c0650ec900ae24280d301ba108c242804b05ee0be41b0802b09ce13bc02140cb861e27b41ad84a881731a8c236875a803b17f42428003009622fc20b899100020be441f87910ea2021428e804101a603f407f80dd083e0ac425383eb06d200741d6408580060bdc17c82f1090a17f44a784ab007212a429b83b1077a034c0c283828103186400182f705f212142fe83e308da012c1b688c5061e00e41b04025889221b2000c00300020bc401287850fca02e43d04039810212aa000c0d9004a188c00182f705f20bc424285fd117e000428c851d00720e2c133806b06c2041435d86d70e02033a01cc0010bfa009400182f1090a032c5858085153e173420f82a900720802042c001090a2c2c06585fd000600942858575010a08041788038810b07241548ac306e100e60d885190a1629443f2830d0bde136a000c5fd082e264406c80250c46000c17b82f905e2121401c8001010a09c41e582a90b4e12a42d48a67083e14dc1d083e906fa1b8c0894001890a22fc20b899100020d840828481157a03e62bc8aed12762eb425484730761000624288bf082e264400083b101dd00e601c84850bfa22fc20b899101b20094311800305ee03e40428b0b05520734533841f084617341f58a9f02721b0437c834d0b0e042c1188b4706fe0e1400f8882827306d42764113895212b40bb847c81f3121402588bf082e264417b82f905e20e2c13386a701f2044c20f841d01aa0aa413c8a5b040e13b41af819d095212b42eb83b108e60f52089c18d07d62dc207cc2f905ee099c353867505e20d840bd82a904f206e201cc5fd090a000c02588bf01b2009431182f705f20bc4104838b04ce01ac35d86d70e02044c15882050406035401c8361020a033e56e84810b9a2a7c2c3837f01f20f3c09c4039890a22fc0358701082e264401c84ed019e10742e685d1153e067c29f8586819f121445f8417132210641af84a9095a0ec458e847307aa0dec2be80ce8227000c17b82f9090a17f445f8209082e264401282a9083e108c1f5811306c1082624280cb137d044e00182f705f20bc408982090196076e13387dc827312a409c84ac81f30ec423e84aa81b3000c17c8485082e17f406989910096107c06e82b107d6036405b83ac81b3121406985fd08460d1c001804b05620724012841f0b9a2a7c2ba83710a160bdc17c88bf01ba01ac352836107d2105c4c881db0336017c077844701f2222202fc05f0f2e0f0c42c405f87760aec3cd404b8baa0a9c20f404380860ac2015c4850ba200ac20e40438f56012a012c0250c6a000c17883350fd229b43f2402b8b9613a454f402580061214015850d055200a2001c259090a105c2fe8025132221c448585c31266035c06a85cd0c42187c2ba82ad083a0724127834709de0dc4115850b0952017c133806b020a0f5433a86a5073a0da408980430006076a02fc4850bfa242c3108025082e26442e1861f10e2035c49982ad049e173420e84ef045612a425681c90aea0d1c1b8850b01aa2e2c02f8b0b02ee0da41ce837d03561b8c23e83fd066203643364081810212a202fc05f090a105c4c8890b0b86032c2e686210c3e1074115834d09521b04361837b0df60e842d48586888f0f145908aed073a0da2042c485010a032e24280ca888b09b4550444386fa1baa05bc1b5016e2222105c03b04150bee1428191056e0bea19ac06106690ba629788de85c30b84073806f119d03a607080c105d203a403a444181922e4221cc0c10e0d10b62888ac08327064c03a440d84be10b2203c1cb0c5d038e1da80e287f304ac21843f7839e29b21f9c5f302f22fb21f3c06111910f9636286ea87b7) (ReplayFast.packedGroup 6 0x11409b401d8f661edc311801c80031eb43d982e3001a1e7c3b082d507a6000409583ef0f4e009429a874508a61ebc4788b06806f005c12b4029805211fc0ee402d8b46092c1d7400181d600b43dd80370be600041f6860d0826031437884c7053617b2000c02d0f7600dc2f9800106b2015c2058355080e2f1202bc3ef126e09ac08f87b8805b00dc2f980010e8a015c016800d0f3e1ebc0698aad0f41015e006879f00021d1401b80630f72186407487610be617f43d1871300061ebc1f68ad7082602b406280790de2015c263829b14ea137c2a4850b129e0b1c2388083126e15843db83c512520a5c1dd82530f01020e1f68987084e17b2031c0e90ec217cc000835912122eac31782d50a920fbc09889870816083422986f112520d5426381c480af00344fa879e806f00343cf80010e8a0d6448e80370f76020c04680630f6e02541e682bb0f5e0d4c02b8088812b00343dc85e5055e00343cf80010e8a1eec1ac85fd012a02740ba8761130e11fc5be8b74813b00343cf87bb0c3211542fe815f05ce1d844c3847f13822ddc31c84ad05f216041e38a78812b0fbc04a4063801a00043a2891d006e1eec04687b90c32020c1f7833d065a17cc1ac859b0ae6018c1578a2708fe117c5b386cb0ec210d4164817508ea262a031c00d0f3e179422a83cd0f5e034c04e854b0a9a02843c083df00c5028628b800d0f3e17f4020813f01fe0da40a583c914f10276006879f01a6253c09886f107be1e044aa80ad02760fe43b0408d8106179401b87bb0be600043a28359001a1e7c0a386330f6e152426b83b9013a0a34046409d87de0d641578929012b0b24165889b0d9610d2046c00d0f3e17f41e687af06a6034c31f837081070fbc22985f30bda131c031c1310de100de1f7832d0be600043a28063015a102401b808308a617b2041c3ef001a1e7c000874506b217f418684c7059a1bc404f80a10f5e11fc0698b04806f00343cf85fd0f461c4c1e8860d0a221ebc069834915f207540eb814f084203f432083eb006e0d3a031c5f31196018c04683d101061e840e588f4811b0fbc13e845f08ae17cc263808c80c70fbc19685f3001a00041ac8355092e183422f821f068e0b3403180a90de206a40ad87b70a2e20ca046c44d0bd900065e287b3000217c431980e7012a0f72000c7b30be200043db851706b202341a987af001a1e7c196833d048218cc04e8003078a1eec1b1834907a2021204ec1e7012a04f2042c54909ae13440b585a2800302343d78359001a1e7c2cd8bc50be2027408587bb0002079c0e780dd01090276006879f14da2f6c0e780030f75023604685f3047e025606380ea811b0d645e2843d0be22b5c0558132810700343cf82c903ce1ebc0d38744803718340604015802a006c10240218b4a00842d1406f8d1209c40fc82f301b6035c15840698bfa144c453405785e21e82024c625015d00ce1cf839b06d1008604183ae801b00343d987a105ca1edc3dc801d976a17bc00e400d8f6600343d0851914c62f1434c8295023e00843a2806900661eb418c8049080500865e287a10d321ecc08f80210f76090402e8abb018e0b5a019c7b3023e17bc00b817f0f5a101c46489090f7609042a483ef130e1694106857b01f1003600687b2805b0b2456b400d805a01a4019802d00d21eb400683ef178a039c484400d805a01a43d6800d00930f4c5e2400d8f6e1e8400686350f02012417583010b2e038c2bd8b390f72170c23f869916ce0b52024c29505b61e845e28699023e04ac120400d805a01a43d687bb060a183c2f9829500ae1fd400682d9155e0c8405382da801b01243c087bb005a01a43d6800d0de1015e3c0802d00d21eb43dd8049001a0fc4378400d8be6003426381bb03c22a941a282e9035e0c841f6835301e210940b183970cd50126016806900671eb45e280610abe2c62016c02d0f6603245e2402d809207243c0804d082e1ecc04682f501e61e8404a87b70a1a015c3dd802d0af600a43d684f70836027401940578f0201240f082cf087e1bc2024c7810f66023402682cf052a04443dd80490a5e14b43d380570f6d01263d98781059e044c2f0804900de039407080750de206ec0d7406f910a033c16140498f020b3c3d9829502221eec07980950f42012403788930c9e1edc378802d10121eb2089c2cf08220cfc024864f0de1023616783b5077607a4208833f08020232085cbe70f6d041626382e881f308a40d080eb8ec203a617187a081cf156414740dd87de0dd206cc0eb01830b244574033809a030401940ab874a18ca026c0d90156185407382cf012a0a544bd831f169e2bf418182eb0fda07240f48075009a012403787df05c2045408e82cd015a0b1406587e906f226843f280c90fd502ae17182e50c2a0b3c0738afd03d201344bd8303169e01d4024831f012a01bc08a811d058a02ac3be87710efe020619a805d010102ae167861501ce23740558b2903be10e206cc7e10ece1ebc2678a9d066d00862f78020819f0c0c03a40ab85320b3c14883f503ca03a2019c5f901561e9c1678033019e10fc40d40cf8532030c07088b9059e18d4404806f025a221403a40338fb20b3c07981f7101e119c40d825700ba205c45a80330dfd02ae376880b0f4d00ce01981bf0f4d00ce01986ed0fb207dc05580c90555)))) (q (q (ReplayFast.packedGroup 6 0x1e1200fc57b0029006e0b98000802b007c00d8015004a0b142fe806903ba172c23f825f0c7221742208866803f006c07981d30a2617f4013802305de007c27b40278036005401282c50052077412f87ec804b00cc28981d3004a081c13787e104d209c410280230bfa086c27b889f004e054402540258066005400d80f303a6144c2fe803f09ee01142d3835f004a041c04b403f807e00cc1378001093e1faa022c271174100fe28981d3003603cc01980230bfa13dc44f8151003e009c03484c10b96086c00a87e115be035420d8639007e060c103403f830616942d38a5b0a9a01f45d2401f804e0bb413785a7040e01f41af801f004900ce01986f5171e00fc00a81d30a2617f41098b6900d213dc2e5841b0c7226ba01fc5fd0a26074c56f801500360b9c172876505f61f62019c2f5002a006c0e985130bfa00cc425886515be206415b828510b614ac1bb80310fd6081c07880150426008c1788868806701ac07c8015020900ae11780008047144c43b401f8cf2063200ac1d30a2617f444f821b00d213dc43b802302a2130400a82ed003e07cc06a841b005609bc136831504ce08da015ca5b040e19b4585818c803f144c43b801503a6227c2fe84f705da0bc40a8802303a6144c189802b06160d4437586c9003e0d2c1af8311040d00ae222807d007e007c1f2834a803f2eec256401580d213042e9851310ee074c44f8151004617f410d801b01e6007c0d88203008a0914346801501b6026c444401582a2008c06a8014803f01bc000802b00d2130425e851310ee074c44f8151004617f427b821b003603cc3f4803301aa005400f8202802b0924138818d0cda00540a240338a2607dc03d8265049209c41a886c906960d641e282b90b46152412184db1622138a00fc069097e172c289887703a6227c0a880230bfa13dc10d801b01e6007c06a807b049209c40ff835100fe1b2437b834b078a168c019855080ff02ac0c18089034901ee28d85a706960f2c364867b0049007e0da8069097e13042e885cb0ba6144c43b81d3113e054401185fd09ee086c00d80f316e213b43488689003e036c05582e708360534090846308b101be01580c900710116101807b0492076a01cc7eb006b0b9c021401f8bfa007c124806e80571f945c48069097e144c0e9801b01e6188c3f2802b10b229440308630805709bc00fc51b040e16942d3807d073600942a886d30ced006e0e98513113e044c2fe821b0056006c27b82930046034403484c110ee03dc12481170696068c02080350072266c00f80a68057074c28980d3113d006e089801b0056074c28985fd0526227c10d806909ee21dc26080358a26074c01180f704920344022834b0d821b242768351006a005454340458492034401181d30a26068c01c80f503b60c544bf403980fe0a844bf402b83a6144c2fe8045113e086c03488770416025401180d10b96130425f80410386068c07a810104d2061c053801f06d20efc2d0838308d2189a00dc0390036201c39d85130226074c10585fd012a0a4c44f81c303460344134802a8037038c00d40958a26074c10585fd0526086c03484f7113e130401380f70696034413480948073006c08981f7054a03942f9811506b2068c16681b100720fdc42482b907da0b2400e809f16b2089c16582c1113500e600d80e5022a212c1ac82cd017221a4289803910ed039608980e50036044c1fb883d002e1fa208ac11d07ee045208ec795103104564248535102d006e089811503a6144c2fe82a510ee227c27b80cd01a60d1c42287e5002e2dcc00d8838822b074c28985fd052621dc44f821b00d213dc01180d301a2130407b8249022e04541a541178d821b242768351002a264a08ac11504da1f9208ac1d3113e21dc07a8b2f0fc9011613781d3008a086c1058a5b014d03de0e18a5b156503d607b80f5002a2a34124811a82270acc5a0410b8216072c3ae811181fe1d22085c7490c5e177407f875d05c61d04000822d0c6215c40cc827d16cd04160e7863081ff23dc02f86330eaa03f62b6800081f3159c000408d8c2a0232078c2650b8203ae2b1800081d314b415f40e786820002035c06b0fd1039641f80170fd5038e51c800081c306f400040dd8022003c19340d7802e1d52067c1bf0001023e1978bbf00e2023c47d81f4815f118c5c082c6815711c454140a98446110c52040a783a6181c453889f0982046a050c349169a181457c80d303aa075c1ed409d860e0b6204ac6c30319023616488a48113120c564408784a2065a041c18b032501e60dd8104800300043d040298a3215ec0e9802880c7034c5b4401d87da0b24207400d836e055a000c8f5010e071c3d980e708aa15642f7800100c600343cf8549003a01743dd85fd0f461c4c14682e30ec20e1c095862f0f5e02241f18873012a0c3404687810a3216942d4808300f224ea046c3d1070e0af4323808c812b14341e04087838e1ecc2ac80e70bde0004031800d0f3e007402e87bb0f4609cc1378781051a0b8c3b08387025618bc3d7887301120c4404686470c8610cc20a8087022e02b4444801f117502362298b748113072455788d705d60b72041c53d0af901e617681ac80ef05c4177831880c7000400e805d0f76072c5f487b280af01dc1398181079610cc11a404590ea075c1768288804b) (q (ReplayFast.packedGroup 6 0x1408880090fd600243de82e7003a00a609680c4803b0024029801d0fc204b4583807305d600dc014808b05b1001600487eb00a60b9c001804304ea02e4035800502260f3402787d9078a145c042416180a608fa0a3c053028e001c0a7411d86560472056c0ad0239011e023811c809b013408e4085810a047208cc1190239030e061811c827304e408e402b80560472067c0cf023903f607e811c8003000408e4005800a0472070c0e10239038e071811c8227044c08e40b98172047203cc07902390036006811c804b009408e415f877604720aec30d0239056e1d4811c82b30f6408e4157850e047207cc0f9023903de07b811c80bf017c08e415394ea0472003c007023903c6078811c80b3016408e414f923a04720a6cbe90239026e04d811c82971fe408e41498f4a0472044c089023901f603e811c828f137c08e407b80f604720a2c33d0239050e26c811c8283136c08e413f89c60472093c4c70239047e262811c81d703ac08e40ff8a5a0472073c3390239035e19d811c81ab14bc08e40538be60472027c11d061a014c1d480e7009d01ce06a807280df047c037404f87fe03fc027826101ad00b60b7817d094e00b2092c09d064603241ab40d1927612ba03ac391053a0342037c125024e01d2028c06900de01541d38050805b00b42d44137821a2aea099c2b5157604ae099808b026e04aa09ec009026904de09280be805f00bc09ac0390f0902fe05f80c700e904c609b807e825702fc063812b0269047600487e481ff150c2a083fe817f02fc08e40c7818e03fa08ec11d05b504ae02a807481ff00a416c40a380121faa00bc0ff002e2aea007c00f0e5d022e22680a301150426099823e818b031439140e58a1e1f8206ac1090e45034608480e4807f035401f80d082530c0c08e816680330c5c00c812900e901ce0a180728253062c0394127831201ca02ac05500e504960c78072818b0314039405b80b601ca08ec12500e5042e09480728213049c03941078c6a0d9a079c6350cb5037e31a82d281af18d42cb40d58c92252a068c64d129503261eb894a818f0c1c4a540bf8612252a054c4971295029e24c894a813b0f444a540998c1a252a04ac60f1295024e51f80a8810717dc31c40818c0a10b203fc29f12a1019630c863a805717cc015405f808a0262000c0eb000101360268425082e0d4a01bc08300e5004e13e894a80130b8c0398081002600dc2f88909001203540984009814e0024062838e806f2aec00b80370215004e1718073002601540c780a716f6017c1c680c90721017e17180730026063c02a808116f603cc02f82e300e601fc063806480ff0b8c03980d70101004e079808105c601cc0098093020e01fc21989091296038c12b409385c601cc009808101e60254095812500ea027402fc94b00be0354049409585c601cc0098081014e03cc16d82df086600a44a580e300ea017c12b80df03f50206171807305ca029c0408b29002610c405381270e4d0206171807305ca029c08e80810e4e0a742354081818a1c9a032c013012900de040802f85ca2aec00b875b05c601cc0538065165200dc393802f152202fc0fe8301060611740684065814e252c0328726812b027404a810881032aec04082e300e6035e05380d6810302044a540d781c6035c0328708821301d421988a0813b00a404e40dd80c201aa023c5f3001a06dc19d82850a5604244a680dd008e179c056413b96ea01ca09ac14900e5045e0f885468203188c1738042817f000c3e840b18c322a7a056c5f312c101de056801c80bb04743f540578f0a005c3c8401385360a74009894b042a0e241c8838f01261c9a009c29b053a004c2ef872305ca101c3934013853a0a6c1c48391071e177c09a8723027a004c02b894b012607ec02e405785360a74080870505161c8c14a8725027a004c28c826f063617942ef85e902760b9402b8727022e0a8c10180bf016201dc1d64117864a06c408b8708827b0a7414d87230bbe0b940e0872682771c845f5845a82030a7414d85df0bd2040410a872682030c9408087088087010c3c2405d80ba10aa09cc3ed0876096a015c33b001a00aa09bc19100e5006e00d89508267031c039413180fe003a097c1b3039a222453f836a818717cc19d821901860fc455b412d814e01ca091c0270b4a091c12488d6810b0cb44e28084814b02941c0839917e9036e30d854b0465018603080da810f174404340358c4600d2015c0e1005504860a9848e823f00a4037411d8eb6005c41f400f8022003a08cc52d02f1045e07e84e081d31ef43e280170e8d035e06b8838801f003c214870c81af035c3f2400181d20002032c0650001045613d8000800b0014000411386860002083ca1700010416202800082030bfc00040098012000207cc1d1000103de0a08000806700cc00040998132000207ac23b0001001e003800081e30eac000405980b20002072cb5f0001036e4d1800081ab1ad400040d18b6e0002064c1eb000102e61ae8000814f08e4000409b8232000204bca19000102564de800081131bfc000405580aa000203fc55d000101f62ad800080b7016c000407b8ade0002037c23d000101a6121800080970a0400040458506000201fc263072d00ce2668224805308840004027849e094446b40258a5e048a011c7bd009a) (ReplayFast.packedGroup 5 0xc07180a30af602c413a83ed0c321434041848908fe07dc38d80150f7a185401582cd017210dc1e280cd0b4e00f404883ae805701e40628138802b000c38d8619015617fc2bd850d0436020c24480af09aa0bdc010854b12760e0c0be803a8003000455d8017021a015a000c031002a044403180010012000c02380b90a220b343c2804100da09d41b2832d0c46014c075898900560314024406d8c2a01dc05b400180c60054001859b0052011c05c8511059a014c07580f10002033c022807b065a050419284bd01b209d41b280bd00d9018e311810700be0024080405f8006166c014805301d6017c07880cf008a01640a281190b720cbc03880de802b005402bc0610145005600a8017026d005600a803187ce028a00ac111002a00c400d82750012000c3de80630f09006e164862300a6006a018c003002a011c05c851105a2015c13a800301e20224196803106c9015e00a800307da0b24056859b0052011c166805301d600040678141013e232c02b40158c460b440888107011e00243de87d50e3600543c240b980121f62047c0030b3600a402c805f01e201141d1808e80ef014c03b40b7941e030204ec6a10a9a0dea04dc32d009100b600183c50a1a03bc01684a88123000c1238249019501ee09380e1028100ee31284ae8043048c010402b81c2054a013c05301ae06dc01580910815003606780d500f6003200ac0030bf2144c05b812f03a600544f98b690526009c0a8811b09da19b401d817d0d62081c0aa858105f9015e2f4811f0725013603c80d70093014c04884128067015c3a1401d8092152c0d5400381c6028c0048003026d0046086805c801b039c09f400381c6000c04e813d00a605740af80cf022604140a381ef0649000e051800d00060044026801c80230034061813c801b00340ae83b500a60a542f683ef0122026c0f680e100660042006c0b3001a028a059c0fd12110036311800c805303fc035400d819206c40148003019e00345f7888900121d2405980f6801b056c00680b881932fbc4c4800300520b440ac80c9168203de02980090fb21e14020801b025a0b2406287e100e6034c5ce40c982b20574029815f02262d440a381e307de004c192810b08bd00a65f78029036200244448749019e02cc021402985a2000c064800905ce00a2064c009026a0b9c0ac815d02be2d440a381e3000902e607080cf013a05740298103064e03dc0a1814f0192045c09240058122014c465838f06aa042c054845e8007028c0028053000602160f3801a80072e6c0018004803b0b9c027400385ce000c00e404f8012010a00ec05302121bd2002c0090f7a))) (q (q (ReplayFast.packedGroup 4 0x55c2a480bf00aa012c034400782ca001c005c0e30085001e002800b0fb20f1407187eb0b360ccc06781f70e921c6c0008007012a003c006847f09521894016400f812a01f4001811f052a05240a5832d07da0392006c003000200fa003c0030fb2033c3a480050a1a166c38d87d500020b443de80a104ea0264003803f0152029c07c811500a1001e0968074800b001408780610fd100160028abb0fd20184008400581c6010c02987e901d6000401480cf01e20164003807b0282053c06285e7023a0014085801308bd000600082e701c6028a005c079018a0132000c00300362aec00080e300ba01ac088861908ee14342bd80170e361f542ff80bb0446002c019801f003a199a005c003019e07dc00d8abb022202ec000806b0a1a15ec00b85ff0c46186403280f3010611dc175831d08fe005400580e9052a025c09d80f9001e003402d80f500d200dc00c8115089e03b4094400b81761c6c01086250a96002c0494015800602ec2ff857b00ca0c74286871b11f200544d080870765006e071804f0006044407180a3000201ac0fb802b004e0b3405c8009000617fc2bd850d04361864041847f09aa0fec00d82a5011a09d42458349010205b427b80a509822b94126809d03b1006e00187bd003609d4069836e80570444000806b0012) (ReplayFast.packedGroup 3 0x114037400b800226240984005800a00ba003cabb000b038c000800500a60212002c009000a02cc3f540058c46001410e8000800b188c00280090071001600280090c462624003800300161f84287812d0135002e0b08000800b00140048034800f00040018785004a1f62002c009000a188c4c4812b000100160358623020e002402f878480030024003800500020b9c3f588b70299001e0008005000e2aec07182b4800f04b40628073006e022c06340058006001428685f90e921f5400080071576002c0ba80b5076e21bc237898b141603ec0338121105d002e005800715761d2400080bb01c6033c3f5846d1646)) (q (ReplayFast.packedGroup 1 0xe0038003000200343f585f901b611b438d87d5166e15ec05786190046019403f842f05ee05a4068400d81ba002409a800100d6262403f80eb019e) (ReplayFast.packedGroup 0 0x480e30016000407180048003038c00580010fd607dc00182e70265))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479176 : (runProg 6 (evenMask 217) (s2479176,get4 s2479176 0) p2479176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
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
  intro h22 h26 h28 h30 h44 h50 h58 h60 h64 h66 h90 h93 h96 h110 h125 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4094,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z991 u28 28) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3011 57)⟩,⟨(R u7 Z343 7),Z1220,Z2383,Z3385⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u93 Z1590 93),Z2642,Z3824⟩,⟨Z778,(R u37 Z1879 37),Z2817,(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4116,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u93 Z1051 93),(R (R Z2194 u44 44) u171 171),(R u57 Z3117 57)⟩,⟨(R u65 Z418 65),(R u30 (R u26 Z1305 26) 30),Z2435,Z3500⟩,⟨(R (R Z620 u5 5) u29 29),(R u37 (R u1 Z1677 1) 37),Z2676,Z3914⟩,⟨(R u65 Z840 65),(R u37 Z1913 37),Z2875,(R (R Z4002 u22 22) u96 96)⟩⟩,⟨⟨⟨Z161,Z4139,Z161,Z161⟩,(R Z1127 u94 94),Z2256,(R (R Z3236 u64 64) u191 191)⟩,⟨Z467,Z1386,(R u57 Z2503 57),Z3644⟩,⟨(R Z699 u94 94),(R Z1761 u66 66),(R u101 Z2729 101),Z3939⟩,⟨(R (R Z911 u66 66) u90 90),Z2025,Z2911,Z4039⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4160,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1174 71),Z2330,(R (R Z3316 u96 96) u124 124)⟩,⟨Z522,(R (R u93 Z1499 93) u125 125),Z2592,Z3745⟩,⟨(R u71 Z748 71),Z1831,Z2791,(R Z3961 u22 22)⟩,⟨Z945,Z2064,(R u121 Z2936 121),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z996 u28 28) u148 148),Z2158,(R u57 Z3015 57)⟩,⟨(R u71 Z363 71),(R Z1233 u96 96),Z2392,Z3424⟩,⟨Z581,(R u93 Z1595 93),Z2646,Z3868⟩,⟨Z785,(R u101 Z1890 101),Z2833,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4124,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u93 Z1060 93),Z2203,Z3195⟩,⟨(R u65 Z430 65),Z1358,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3548⟩,⟨Z632,(R u101 (R u65 Z1703 65) 101),Z2683,Z3921⟩,⟨(R u65 Z851 65),(R Z1957 u110 110),(R (R Z2885 u64 64) u184 184),(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z184,Z4143,Z184,Z184⟩,(R u7 Z1137 7),Z2264,(R Z3258 u125 125)⟩,⟨(R (R Z490 u66 66) u90 90),Z1391,(R u121 Z2525 121),Z3651⟩,⟨(R (R Z704 u94 94) u110 110),Z1773,Z2753,(R Z3945 u96 96)⟩,⟨Z917,Z2030,(R u57 Z2922 57),Z4043⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4167,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1189,Z2339,Z3320⟩,⟨Z531,(R u30 (R (R Z1524 u22 22) u29 29) 30),Z2606,Z3753⟩,⟨Z758,(R (R Z1844 u44 44) u164 164),Z2795,Z3967⟩,⟨Z952,(R u57 Z2076 57),(R u121 Z2943 121),(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4106,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1004,Z2167,(R u121 Z3039 121)⟩,⟨(R u71 Z368 71),(R u57 (R u26 Z1245 26) 57),Z2409,Z3445⟩,⟨Z588,(R u30 Z1608 30),(R u60 Z2655 60),Z3900⟩,⟨Z797,(R u101 Z1899 101),Z2843,Z3990⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,Z1106,Z2219,(R (R (R Z3208 u94 94) u110 110) u125 125)⟩,⟨(R u26 Z450 26),(R (R Z1365 u28 28) u155 155),Z2467,Z3608⟩,⟨(R u93 Z644 93),Z1727,Z2692,Z3926⟩,⟨Z864,(R u37 (R u7 Z1974 7) 37),Z2899,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4148,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u7 Z1149 7),(R Z2274 u124 124),(R Z3263 u125 125)⟩,⟨Z499,(R (R (R Z1443 u90 90) u96 96) u124 124),Z2573,Z3666⟩,⟨(R u7 Z722 7),Z1799,(R (R Z2778 u22 22) u50 50),Z3951⟩,⟨Z922,Z2052,(R u57 Z2926 57),Z4048⟩⟩,⟨⟨(R u71 Z321 71),Z1201,Z2343,Z3327⟩,⟨Z541,Z1560,(R Z2615 u179 179),Z3811⟩,⟨Z768,Z1866,Z2799,Z3971⟩,⟨Z964,(R u121 Z2100 121),(R u121 Z2978 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4112,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1019,Z2185,(R u57 Z3106 57)⟩,⟨Z387,(R u121 Z1277 121),Z2427,Z3472⟩,⟨Z595,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2665 60),Z3906⟩,⟨(R Z809 u96 96),(R u37 Z1907 37),Z2858,Z3994⟩⟩,⟨⟨⟨Z157,(R Z4134 u50 50),Z157,Z157⟩,Z1121,Z2250,(R (R Z3232 u64 64) u191 191)⟩,⟨Z455,Z1374,(R Z2485 u110 110),Z3632⟩,⟨(R u30 Z668 30),Z1750,(R u37 Z2706 37),Z3932⟩,⟨Z891,(R u101 (R u71 Z2000 71) 101),Z2907,(R Z4015 u22 22)⟩⟩,⟨⟨⟨Z289,(R Z4154 u50 50),Z289,Z289⟩,(R u71 Z1167 71),(R Z2299 u173 173),Z3304⟩,⟨Z514,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2588,Z3690⟩,⟨(R u71 Z739 71),Z1818,Z2784,Z3956⟩,⟨Z938,Z2056,(R u121 Z2930 121),(R Z4067 u96 96)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1206 u22 22),Z2351,Z3353⟩,⟨Z557,Z1572,(R Z2620 u179 179),Z3820⟩,⟨Z774,Z1870,Z2808,Z3975⟩,⟨Z971,Z2112,(R u60 (R u57 Z3001 57) 60),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4095,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z992 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3012 57)⟩,⟨(R u7 Z344 7),Z1221,Z2385,Z3386⟩,⟨Z575,(R u93 Z1591 93),Z2643,Z3825⟩,⟨Z779,(R u37 Z1880 37),Z2821,Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4118,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u93 Z1054 93),(R (R Z2195 u44 44) u171 171),Z3158⟩,⟨(R u65 Z421 65),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2439,Z3501⟩,⟨Z626,(R u37 (R u1 Z1678 1) 37),Z2677,Z3916⟩,⟨(R u65 Z843 65),(R u101 Z1932 101),(R (R Z2880 u64 64) u184 184),(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z162,Z4140,Z162,Z162⟩,(R Z1128 u94 94),Z2258,Z3244⟩,⟨Z470,Z1388,(R u121 Z2516 121),Z3645⟩,⟨(R (R Z701 u94 94) u110 110),(R Z1762 u66 66),(R u101 Z2732 101),Z3940⟩,⟨(R (R Z914 u66 66) u90 90),Z2026,(R u57 Z2919 57),Z4040⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4161,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1175 71),Z2332,Z3317⟩,⟨Z523,(R u30 (R u26 Z1512 26) 30),Z2593,Z3746⟩,⟨(R u71 Z749 71),(R (R Z1839 u44 44) u164 164),Z2792,Z3963⟩,⟨Z947,(R u57 Z2067 57),(R u121 Z2937 121),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4102,(R u65 Z26 65),(R u65 Z26 65)⟩,Z998,(R Z2164 u110 110),(R u121 Z3036 121)⟩,⟨(R u71 Z365 71),Z1235,Z2394,Z3425⟩,⟨Z582,Z1597,Z2647,Z3895⟩,⟨Z788,(R u101 Z1891 101),Z2834,Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4125,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u93 Z1067 93),Z2214,(R (R Z3205 u110 110) u125 125)⟩,⟨Z436,(R (R Z1362 u28 28) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3550⟩,⟨(R u93 Z635 93),(R u101 (R u65 Z1704 65) 101),Z2685,Z3922⟩,⟨(R u65 Z853 65),(R u37 (R u7 Z1962 7) 37),Z2889,(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z185,Z4145,Z185,Z185⟩,(R u7 Z1139 7),Z2267,(R Z3259 u125 125)⟩,⟨(R (R Z491 u66 66) u90 90),Z1392,(R u121 Z2529 121),Z3661⟩,⟨(R u7 Z710 7),Z1787,Z2755,Z3946⟩,⟨Z918,Z2031,(R u57 Z2923 57),(R Z4044 u50 50)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1191,Z2340,Z3321⟩,⟨Z535,Z1553,Z2607,Z3754⟩,⟨Z762,Z1846,Z2796,Z3968⟩,⟨Z954,(R u57 Z2080 57),(R u121 Z2944 121),(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4108 u50 50),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1005,(R Z2168 u110 110),(R u121 Z3040 121)⟩,⟨(R u71 Z369 71),(R u57 Z1251 57),Z2411,Z3469⟩,⟨Z591,(R u30 Z1609 30),(R u60 Z2656 60),(R Z3901 u22 22)⟩,⟨Z799,(R u101 Z1901 101),Z2850,Z3991⟩⟩,⟨⟨⟨Z152,Z4131,Z152,Z152⟩,Z1108,Z2220,(R (R (R Z3209 u94 94) u110 110) u125 125)⟩,⟨(R u26 Z452 26),(R (R Z1366 u28 28) u155 155),(R Z2482 u110 110),Z3610⟩,⟨(R Z647 u69 69),(R Z1735 u50 50),(R Z2698 u124 124),(R Z3927 u50 50)⟩,⟨(R u26 Z866 26),(R u101 (R u71 Z1988 71) 101),Z2900,(R (R Z4011 u22 22) u50 50)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4151,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1158 71),(R Z2275 u124 124),Z3292⟩,⟨Z503,(R (R (R Z1446 u90 90) u96 96) u124 124),Z2577,Z3668⟩,⟨(R u7 Z723 7),Z1813,Z2780,Z3952⟩,⟨Z926,Z2053,(R u57 Z2927 57),Z4049⟩⟩,⟨⟨(R u71 Z330 71),Z1202,Z2344,Z3328⟩,⟨Z546,Z1562,(R Z2616 u179 179),Z3813⟩,⟨Z770,Z1867,Z2803,Z3972⟩,⟨Z966,(R u121 Z2102 121),(R u121 Z2980 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4113,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1020,Z2188,(R u57 Z3110 57)⟩,⟨(R u1 Z389 1),(R u121 (R u93 Z1279 93) 121),Z2430,Z3475⟩,⟨Z596,Z1659,Z2666,(R Z3909 u96 96)⟩,⟨(R u1 Z814 1),(R u37 Z1908 37),Z2859,Z3995⟩⟩,⟨⟨⟨Z158,Z4135,Z158,Z158⟩,(R Z1123 u94 94),Z2251,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u26 Z456 26),Z1377,(R Z2487 u110 110),Z3633⟩,⟨(R u30 Z671 30),Z1752,(R u37 Z2712 37),Z3935⟩,⟨Z894,Z2011,Z2908,(R Z4016 u22 22)⟩⟩,⟨⟨⟨Z293,(R Z4156 u50 50),Z293,Z293⟩,(R u71 Z1169 71),(R u101 Z2313 101),(R (R Z3312 u96 96) u124 124)⟩,⟨Z515,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2589,Z3696⟩,⟨(R u71 Z742 71),Z1819,Z2786,Z3958⟩,⟨Z940,Z2057,(R u121 Z2932 121),(R Z4068 u96 96)⟩⟩,⟨⟨(R u7 Z340 7),Z1209,Z2353,Z3359⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1574 u29 29),Z2626,Z3821⟩,⟨Z775,(R u37 Z1873 37),Z2811,Z3976⟩,⟨Z973,Z2117,(R u60 (R u57 Z3002 57) 60),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4096,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z994 u28 28) u148 148),(R (R Z2142 u58 58) u170 170),(R u57 Z3013 57)⟩,⟨(R u71 Z361 71),Z1224,Z2388,Z3388⟩,⟨Z576,(R u93 Z1592 93),Z2644,Z3854⟩,⟨Z780,(R u37 Z1885 37),Z2824,(R Z3984 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4120 u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1056,Z2198,(R u30 Z3178 30)⟩,⟨(R u65 Z422 65),Z1341,Z2444,Z3505⟩,⟨(R u93 Z628 93),(R u101 (R u65 Z1692 65) 101),Z2679,Z3919⟩,⟨(R u65 Z847 65),(R u101 Z1937 101),(R (R Z2881 u64 64) u184 184),(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z163,(R Z4141 u50 50),Z163,Z163⟩,Z1129,Z2260,Z3245⟩,⟨Z473,Z1389,(R u121 Z2519 121),Z3647⟩,⟨(R (R Z702 u94 94) u110 110),(R Z1763 u66 66),(R u101 Z2742 101),(R Z3941 u22 22)⟩,⟨(R (R Z915 u66 66) u90 90),Z2028,(R u57 Z2920 57),Z4041⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4163,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1182,Z2333,Z3318⟩,⟨Z525,(R u30 (R u26 Z1513 26) 30),Z2594,Z3749⟩,⟨(R u71 Z751 71),(R (R Z1842 u44 44) u164 164),Z2793,(R Z3965 u96 96)⟩,⟨Z948,(R u57 Z2070 57),(R u121 Z2938 121),(R (R Z4073 u50 50) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4103,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1001,(R Z2165 u110 110),(R u121 Z3037 121)⟩,⟨(R u71 Z366 71),(R u57 (R u26 Z1239 26) 57),Z2404,Z3427⟩,⟨Z586,Z1598,(R u60 Z2652 60),Z3896⟩,⟨Z791,(R u101 Z1892 101),Z2837,Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4128,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1072 u69 69),Z2217,(R (R Z3206 u94 94) u125 125)⟩,⟨Z440,(R (R Z1363 u28 28) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3551⟩,⟨(R u93 Z637 93),Z1712,Z2686,Z3923⟩,⟨(R u65 Z856 65),(R u37 (R u7 Z1971 7) 37),Z2892,(R Z4008 u22 22)⟩⟩,⟨⟨⟨Z186,Z4146,Z186,Z186⟩,(R u7 Z1146 7),(R Z2270 u124 124),(R Z3260 u125 125)⟩,⟨Z493,Z1393,(R u121 Z2532 121),Z3663⟩,⟨(R u7 Z713 7),Z1788,Z2767,Z3947⟩,⟨Z919,Z2033,(R u57 Z2924 57),Z4045⟩⟩,⟨⟨(R u71 Z319 71),Z1199,Z2341,Z3322⟩,⟨Z538,Z1558,Z2610,Z3756⟩,⟨Z764,Z1854,Z2797,Z3969⟩,⟨Z958,(R u121 Z2093 121),(R (R u121 Z2945 121) u125 125),(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4109,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1017,(R Z2169 u110 110),(R u121 Z3041 121)⟩,⟨(R u71 Z370 71),(R u121 (R u93 Z1274 93) 121),Z2414,Z3470⟩,⟨Z593,Z1614,Z2657,(R Z3902 u22 22)⟩,⟨Z802,(R u101 (R Z1904 u69 69) 101),Z2855,Z3992⟩⟩,⟨⟨⟨Z155,Z4132,Z155,Z155⟩,Z1112,Z2221,Z3211⟩,⟨Z453,Z1372,(R Z2483 u110 110),Z3612⟩,⟨Z652,(R Z1737 u50 50),Z2700,(R Z3928 u50 50)⟩,⟨(R u26 Z878 26),(R u101 (R u71 Z1997 71) 101),Z2902,(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z287,Z4152,Z287,Z287⟩,(R u71 Z1163 71),Z2276,Z3293⟩,⟨Z509,(R u93 Z1487 93),Z2578,Z3670⟩,⟨(R u7 Z725 7),Z1814,Z2781,(R Z3954 u50 50)⟩,⟨Z932,Z2054,(R u57 Z2928 57),(R Z4065 u96 96)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1203 u22 22),Z2345,Z3351⟩,⟨Z547,Z1563,(R Z2618 u179 179),Z3816⟩,⟨Z771,Z1868,Z2806,Z3973⟩,⟨Z969,(R u121 Z2106 121),Z2999,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1021,(R (R Z2191 u44 44) u171 171),(R u57 Z3111 57)⟩,⟨(R u1 Z401 1),(R u121 (R u93 Z1280 93) 121),Z2432,Z3491⟩,⟨Z597,(R u37 (R u1 Z1666 1) 37),(R u60 Z2667 60),(R Z3910 u96 96)⟩,⟨(R u1 Z821 1),(R u37 Z1910 37),Z2862,Z3997⟩⟩,⟨⟨⟨Z159,Z4136,Z159,Z159⟩,(R Z1124 u94 94),Z2253,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u26 Z459 26),Z1384,Z2488,Z3635⟩,⟨Z680,Z1755,(R u37 Z2714 37),Z3936⟩,⟨Z897,Z2022,Z2909,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4157 u50 50),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u71 Z1171 71),(R u101 Z2317 101),(R (R Z3313 u96 96) u124 124)⟩,⟨Z519,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2590,Z3742⟩,⟨(R u71 Z745 71),Z1822,Z2788,Z3959⟩,⟨Z943,Z2059,(R u121 Z2933 121),(R Z4069 u96 96)⟩⟩,⟨⟨(R u7 Z341 7),Z1212,Z2354,Z3382⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1577 u29 29),Z2639,Z3822⟩,⟨Z776,(R u37 Z1875 37),Z2813,Z3978⟩,⟨Z976,Z2135,(R u60 (R u57 Z3003 57) 60),(R Z4091 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4099,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z995 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3014 57)⟩,⟨(R u71 Z362 71),Z1227,Z2389,Z3390⟩,⟨Z579,(R u93 Z1594 93),Z2645,Z3866⟩,⟨Z782,(R u37 (R Z1888 u5 5) 37),Z2829,Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4121 u50 50),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u93 Z1058 93),Z2202,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z424 65),Z1353,Z2450,Z3545⟩,⟨(R u93 Z631 93),(R u101 (R u65 Z1698 65) 101),Z2680,Z3920⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),(R (R Z2884 u64 64) u184 184),(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z164,Z4142,Z164,Z164⟩,(R u7 Z1135 7),Z2262,Z3246⟩,⟨Z479,Z1390,(R u121 Z2523 121),Z3649⟩,⟨(R (R Z703 u94 94) u110 110),Z1765,(R Z2748 u125 125),Z3943⟩,⟨(R (R Z916 u66 66) u90 90),Z2029,(R u57 Z2921 57),Z4042⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4164,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1187,Z2335,Z3319⟩,⟨Z529,(R u30 (R u26 Z1519 26) 30),Z2600,Z3752⟩,⟨Z754,(R (R Z1843 u44 44) u164 164),Z2794,Z3966⟩,⟨Z950,(R u57 Z2074 57),(R u121 Z2942 121),(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4105,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1002,(R Z2166 u110 110),(R u121 Z3038 121)⟩,⟨(R u71 Z367 71),(R u57 (R u26 Z1244 26) 57),Z2408,Z3430⟩,⟨Z587,(R Z1604 u96 96),Z2653,Z3898⟩,⟨Z795,(R u101 Z1898 101),Z2841,Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4129,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1105,Z2218,(R (R (R Z3207 u94 94) u110 110) u125 125)⟩,⟨Z444,(R (R Z1364 u28 28) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3599⟩,⟨Z638,Z1723,Z2689,Z3924⟩,⟨Z859,(R u37 (R u7 Z1973 7) 37),Z2896,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z187,(R Z4147 u50 50),Z187,Z187⟩,(R u7 Z1148 7),(R Z2273 u124 124),(R Z3261 u125 125)⟩,⟨Z496,Z1428,Z2537,Z3665⟩,⟨(R u7 Z714 7),Z1791,(R (R Z2776 u22 22) u50 50),Z3949⟩,⟨Z921,Z2034,(R u57 Z2925 57),Z4046⟩⟩,⟨⟨(R u71 Z320 71),Z1200,Z2342,Z3324⟩,⟨Z540,Z1559,Z2613,Z3757⟩,⟨Z765,Z1865,Z2798,Z3970⟩,⟨Z961,(R u121 Z2096 121),(R u121 Z2977 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4110,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1018,Z2170,(R Z3050 u124 124)⟩,⟨Z386,(R u121 Z1276 121),Z2420,Z3471⟩,⟨Z594,(R u30 Z1620 30),(R u60 Z2664 60),Z3905⟩,⟨(R Z808 u96 96),(R u37 Z1906 37),Z2856,(R Z3993 u50 50)⟩⟩,⟨⟨⟨Z156,Z4133,Z156,Z156⟩,Z1115,Z2222,Z3226⟩,⟨(R u26 Z454 26),Z1373,(R Z2484 u110 110),Z3613⟩,⟨(R u30 Z664 30),Z1749,(R u37 Z2703 37),Z3930⟩,⟨(R (R Z887 u22 22) u50 50),(R u101 (R u71 Z1999 71) 101),Z2906,(R Z4013 u22 22)⟩⟩,⟨⟨⟨Z288,(R Z4153 u50 50),Z288,Z288⟩,(R u71 Z1165 71),(R u37 Z2278 37),Z3298⟩,⟨Z512,(R (R u93 Z1494 93) u94 94),Z2579,Z3689⟩,⟨(R u71 Z736 71),Z1817,Z2783,Z3955⟩,⟨Z935,Z2055,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4066 u96 96)⟩⟩,⟨⟨Z334,(R Z1205 u22 22),Z2346,Z3352⟩,⟨Z548,Z1571,(R Z2619 u179 179),Z3817⟩,⟨Z773,Z1869,Z2807,(R Z3974 u50 50)⟩,⟨Z970,(R u121 Z2109 121),(R u60 (R u57 Z3000 57) 60),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1022,(R (R Z2193 u44 44) u171 171),(R u57 Z3116 57)⟩,⟨(R u65 Z415 65),(R u30 (R u26 Z1293 26) 30),Z2433,Z3496⟩,⟨Z598,(R u37 (R u1 Z1672 1) 37),Z2674,Z3913⟩,⟨(R Z833 u145 145),(R u37 Z1911 37),Z2869,(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z160,Z4138,Z160,Z160⟩,(R Z1126 u94 94),Z2254,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u26 Z460 26),Z1385,(R u57 Z2499 57),Z3641⟩,⟨Z683,(R Z1760 u66 66),(R u37 Z2716 37),Z3938⟩,⟨Z903,Z2023,Z2910,Z4037⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4158,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1172 71),(R (R Z2325 u110 110) u125 125),(R (R Z3315 u96 96) u124 124)⟩,⟨Z520,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2591,Z3743⟩,⟨(R u71 Z746 71),Z1825,Z2790,Z3960⟩,⟨Z944,Z2060,(R u121 Z2934 121),(R Z4070 u96 96)⟩⟩,⟨⟨(R u7 Z342 7),Z1215,Z2382,Z3384⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1579 u29 29),Z2641,Z3823⟩,⟨Z777,(R u37 Z1876 37),Z2815,Z3979⟩,⟨Z982,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3010 57),(R Z4092 u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479176 ok2479176)
