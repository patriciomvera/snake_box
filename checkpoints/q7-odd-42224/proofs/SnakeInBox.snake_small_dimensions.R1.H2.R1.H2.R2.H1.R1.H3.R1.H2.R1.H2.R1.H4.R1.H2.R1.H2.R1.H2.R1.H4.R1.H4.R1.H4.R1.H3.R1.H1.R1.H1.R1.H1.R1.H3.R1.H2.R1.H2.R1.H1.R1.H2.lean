import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2226074 : Store4 := (node (node (node (node (node (lf 286725) (lf 876623) (lf 2048226) (lf 16643981356)) (node (lf 1318945) (lf 122060287959238) (lf 3178765) (lf 15436734566)) (node (lf 12953460911) (lf 7181475939) (lf 3359063) (lf 12953460911)) (node (lf 106115691372703) (lf 62129722662989) (lf 3359103) (lf 106115691372703))) (node (node (lf 253969) (lf 14027432133) (lf 8523833403) (lf 139650191573046)) (node (lf 123708011454609) (lf 1810525) (lf 3227943) (lf 131955757547606)) (node (lf 34638307581975) (lf 61029808136231) (lf 3408225) (lf 34638307581975)) (node (lf 11806208975238511067168) (lf 62129856929895) (lf 229400) (lf 11806208975238511067168))) (node (node (lf 2214731785) (lf 62127843418185) (lf 16980590812) (lf 13893107776)) (node (lf 1368201) (lf 105181121517887267174711324) (lf 3350935) (lf 138553901154406)) (node (lf 137451705688234) (lf 62129454243913) (lf 3359083) (lf 137451705688234)) (node (lf 55531042086981) (lf 9372026984762365821102) (lf 16912449560) (lf 55531042086981))) (node (node (lf 1261038683667218440) (lf 8265082710607389065360) (lf 3187075) (lf 13893173320)) (node (lf 11879702699) (lf 140202699612375) (lf 3490121) (lf 11879702699)) (node (lf 1564735) (lf 1925227) (lf 3391859) (lf 1564735)) (node (lf 44535120437257) (lf 132507192107217) (lf 16643981340) (lf 44535120437257)))) (node (node (node (lf 4630585349) (lf 1925325) (lf 25233924152) (lf 105565330604086)) (node (lf 53328528793625) (lf 123709622509769) (lf 3260687) (lf 16644694136)) (node (lf 16174817457) (lf 106993846205060452603936802) (lf 3490135) (lf 16174817457)) (node (lf 140200551866551) (lf 62129722466349) (lf 3473791) (lf 140200551866551))) (node (node (lf 647215) (lf 15906480325) (lf 16980599019) (lf 12482936890)) (node (lf 10699552943005631823907) (lf 68725718605909) (lf 3522861) (lf 15033204832)) (node (lf 11437260579666835849238) (lf 13208364209916567142438) (lf 3195235) (lf 11437260579666835849238)) (node (lf 106115624206496) (lf 69826572574767) (lf 12885426200) (lf 106115624206496))) (node (node (lf 5436088337) (lf 53331750363153) (lf 69827243663455) (lf 12885721152)) (node (lf 1908913) (lf 1826911) (lf 3473729) (lf 139654083887216)) (node (lf 4362559517) (lf 66527500738633) (lf 3309933) (lf 4362559517)) (node (lf 1630279) (lf 62129856946257) (lf 12482723868) (lf 1630279))) (node (node (lf 2214830107) (lf 12470404365078758056002) (lf 3285391) (lf 13422592072)) (node (lf 16040583343) (lf 53332690051105) (lf 3260747) (lf 16040583343)) (node (lf 69823350956063) (lf 109412288176133265261609002) (lf 3424633) (lf 69823350956063)) (node (lf 119311039013063) (lf 1085498367919587504) (lf 12482723884) (lf 119311039013063)))) (node (node (node (lf 581639) (lf 128657491869900) (lf 2040040) (lf 12214501430)) (node (lf 53328528777233) (lf 123159866687688) (lf 3375385) (lf 17047347326)) (node (lf 3691405347) (lf 1603340847951945826) (lf 3178845) (lf 3691405347)) (node (lf 140200551833759) (lf 110016824881924623630630988) (lf 360455) (lf 140200551833759))) (node (node (lf 1433759) (lf 778319) (lf 17114816731) (lf 126456320278586)) (node (lf 56628540203047) (lf 53332555767837) (lf 3359031) (lf 139653010145376)) (node (lf 12752183462) (lf 1071984270166999206) (lf 3457381) (lf 12752183462)) (node (lf 581699) (lf 110620845065368920025317422) (lf 1695768) (lf 581699))) (node (node (lf 14027071633) (lf 101553901283135817486237712) (lf 1720444884832075838) (lf 138551351017536)) (node (lf 10994520702001000833058) (lf 69825498701855) (lf 3178821) (lf 10994520702001000833058)) (node (lf 8389091357) (lf 16175145191) (lf 3309935) (lf 8389091357)) (node (lf 98531217821735768159698950) (lf 62129722695761) (lf 647196) (lf 98531217821735768159698950))) (node (node (lf 2080595991) (lf 186922681647172) (lf 3449251) (lf 139651399532616)) (node (lf 62126769446959) (lf 1585320401457250336) (lf 3211601) (lf 62126769446959)) (node (lf 69823216705567) (lf 16040943843) (lf 3539321) (lf 69823216705567)) (node (lf 7969930299079227113608) (lf 1007715) (lf 647212) (lf 7969930299079227113608)))) (node (node (node (lf 9740205138888510980100) (lf 7315529805) (lf 8523849851) (lf 126456051843126)) (node (lf 53330676293649) (lf 6376087635) (lf 3522841) (lf 16643981396)) (node (lf 31339772796951) (lf 1892455) (lf 3211615) (lf 31339772796951)) (node (lf 4362592313) (lf 139104396091597) (lf 819207) (lf 4362592313))) (node (node (lf 1187857) (lf 1827023) (lf 2072701) (lf 139650460008506)) (node (lf 15503581351) (lf 68725718556749) (lf 3522871) (lf 16912449636)) (node (lf 66524816023577) (lf 62129454243941) (lf 3424615) (lf 66524816023577)) (node (lf 55530505183301) (lf 140203907735727) (lf 819224) (lf 55530505183301))) (node (node (lf 47832447049751) (lf 132506252353737) (lf 140204511707326) (lf 15033172035)) (node (lf 4228259887) (lf 105785658223678075989245982) (lf 3342663) (lf 4228259887)) (node (lf 8388976669) (lf 136905372803273) (lf 3441009) (lf 8388976669)) (node (lf 126458200178887) (lf 13577312605488510795824) (lf 15033171996) (lf 126458200178887))) (node (node (lf 86441664369572614550798358) (lf 1540282755446358086) (lf 3178761) (lf 14362992726)) (node (lf 62126769446929) (lf 123709890961569) (lf 3391829) (lf 62126769446929)) (node (lf 106115691405487) (lf 62129722712109) (lf 3391869) (lf 106115691405487)) (node (lf 8560262142083443753096) (lf 811059) (lf 15033172012) (lf 8560262142083443753096))))) (node (node (node (node (lf 286727) (lf 12175328519692063703106) (lf 2039929) (lf 16912449580)) (node (lf 18144022470681) (lf 14899937495) (lf 3162383) (lf 16107044943)) (node (lf 16174686383) (lf 6778806307) (lf 3408215) (lf 16174686383)) (node (lf 140200686117047) (lf 62129722662957) (lf 3383707) (lf 140200686117047))) (node (node (lf 647185) (lf 14832771277) (lf 8255266875) (lf 105565599039546)) (node (lf 123156108132496) (lf 53332555817045) (lf 3309863) (lf 136353804124246)) (node (lf 11437260579666835947558) (lf 13208364209916567371846) (lf 3440993) (lf 11437260579666835947558)) (node (lf 106115624206496) (lf 69826572574827) (lf 360472) (lf 106115624206496))) (node (node (lf 3288473609) (lf 62128917192781) (lf 139105000063196) (lf 12885590080)) (node (lf 1908903) (lf 139103322218715) (lf 3375425) (lf 139653412798566)) (node (lf 16778772667) (lf 66527500755017) (lf 3441003) (lf 16778772667)) (node (lf 55531042021381) (lf 9372022478413690945710) (lf 17046683672) (lf 55531042021381))) (node (node (lf 10330428900450345598984) (lf 5839167571) (lf 3195139) (lf 13422461000)) (node (lf 12819243183) (lf 9371954918371161129118) (lf 3162443) (lf 12819243183)) (node (lf 69823350956091) (lf 7449976939) (lf 3252619) (lf 69823350956091)) (node (lf 12101532530700077023300) (lf 132507057856689) (lf 16912449564) (lf 12101532530700077023300)))) (node (node (node (lf 73735) (lf 1794255) (lf 206716307046456) (lf 109963377180726)) (node (lf 53330676293663) (lf 136904298930391) (lf 3293455) (lf 16912449615)) (node (lf 16174686353) (lf 15772475619) (lf 3539287) (lf 16174686353)) (node (lf 140200551866543) (lf 68726792429645) (lf 3506559) (lf 140200551866543))) (node (node (lf 9961593105864873607174) (lf 15906611405) (lf 16980599003) (lf 117660227125306)) (node (lf 1368103) (lf 51133398294557) (lf 3178801) (lf 131956428636256)) (node (lf 12752183462) (lf 131407143526567) (lf 3375461) (lf 12752183462)) (node (lf 106115624206496) (lf 69826438324327) (lf 548888) (lf 106115624206496))) (node (node (lf 5436219409) (lf 62127843385361) (lf 69827243663423) (lf 126456722931776)) (node (lf 127555161342088) (lf 53332690034775) (lf 3506497) (lf 138555109113976)) (node (lf 8389140539) (lf 66528037642313) (lf 3211631) (lf 8389140539)) (node (lf 56630687899719) (lf 62129856913489) (lf 12885426204) (lf 56630687899719))) (node (node (lf 6241394717) (lf 51132995625029) (lf 3326211) (lf 131954818023496)) (node (lf 1450033) (lf 1585320401457348688) (lf 3293515) (lf 1450033)) (node (lf 34638576148511) (lf 16040960235) (lf 3449251) (lf 34638576148511)) (node (lf 114912455614601) (lf 1085498367919390896) (lf 12885426220) (lf 114912455614601)))) (node (node (node (lf 1122313) (lf 1679437) (lf 2040024) (lf 117659958689846)) (node (lf 35736342700049) (lf 136354476007638) (lf 3408153) (lf 15033172052)) (node (lf 3959840803) (lf 1603338648727339076) (lf 3195229) (lf 3959840803)) (node (lf 7084410014100092207262) (lf 110016382146554406048989228) (lf 12885426183) (lf 7084410014100092207262))) (node (node (lf 1695903) (lf 909391) (lf 17114816699) (lf 131953878499386)) (node (lf 10846928735012479320070) (lf 68725987057741) (lf 3424567) (lf 15435874404)) (node (lf 35737953558553) (lf 1044962122311188646) (lf 3506533) (lf 35737953558553)) (node (lf 680003) (lf 132507192090855) (lf 688152) (lf 680003))) (node (node (lf 14027202705) (lf 123709085556937) (lf 1720444884831944766) (lf 139650862661696)) (node (lf 15704899755) (lf 69825364418591) (lf 3211591) (lf 15704899755)) (node (lf 4362444829) (lf 136904835915977) (lf 3342703) (lf 4362444829)) (node (lf 127008023060679) (lf 62129722499121) (lf 1695772) (lf 127008023060679))) (node (node (lf 6375596059) (lf 186923151433796) (lf 3482023) (lf 688207)) (node (lf 35737416605713) (lf 1585320401323032608) (lf 3342673) (lf 35737416605713)) (node (lf 69823216672815) (lf 15772442795) (lf 3187075) (lf 69823216672815)) (node (lf 8560226109437932765320) (lf 1007699) (lf 1695788) (lf 8560226109437932765320)))) (node (node (node (lf 13490069641) (lf 6241755205) (lf 8389615675) (lf 131953610063926)) (node (lf 87045020344130017658339344) (lf 104576584825608357357961242) (lf 3522847) (lf 16912449620)) (node (lf 34638441930775) (lf 57731273482311) (lf 3277151) (lf 34638441930775)) (node (lf 4362592305) (lf 131957302051020) (lf 16643981319) (lf 4362592305))) (node (node (lf 1140957193) (lf 1958095) (lf 1711436586065690716) (lf 12885450816)) (node (lf 15503646887) (lf 51132995575837) (lf 3195197) (lf 17046683748)) (node (lf 1531963) (lf 66527500755045) (lf 3457383) (lf 1531963)) (node (lf 55531042054213) (lf 140203773485287) (lf 15435874328) (lf 55531042054213))) (node (node (lf 10256777044239291965446) (lf 123709085524113) (lf 140204511576254) (lf 819267)) (node (lf 7449485359) (lf 140202833862871) (lf 3375433) (lf 7449485359)) (node (lf 1423172670513840156) (lf 16712081641) (lf 3457393) (lf 1423172670513840156)) (node (lf 1646665) (lf 13577312605488242360368) (lf 819228) (lf 1646665))) (node (node (lf 12819112095) (lf 1540282755446358038) (lf 3211529) (lf 15033172047)) (node (lf 11215908654132681342992) (lf 1013431976714698912) (lf 3424597) (lf 11215908654132681342992)) (node (lf 106115691405471) (lf 68726792478821) (lf 3416479) (lf 106115691405471)) (node (lf 647245) (lf 679987) (lf 819244) (lf 647245))))) (node (node (node (node (lf 1161964990027055108) (lf 1695949) (lf 25233924200) (lf 17046683692)) (node (lf 53328528793629) (lf 14497276102) (lf 3211535) (lf 16107823216)) (node (lf 132504104607919) (lf 7181492323) (lf 3424599) (lf 132504104607919)) (node (lf 140200686117039) (lf 68727060930637) (lf 3408255) (lf 140200686117039))) (node (node (lf 385055) (lf 15906513101) (lf 8255135803) (lf 109963645616186)) (node (lf 3422871587) (lf 68725987057755) (lf 3309867) (lf 138552827412566)) (node (lf 11437260579666835947542) (lf 13208364209916567371814) (lf 3490145) (lf 11437260579666835947542)) (node (lf 12953567408) (lf 69826572574823) (lf 12214255640) (lf 12953567408))) (node (node (lf 5435957257) (lf 53331750395921) (lf 16980476124) (lf 117660629778496)) (node (lf 11879637129) (lf 139103322218701) (lf 3408193) (lf 136355548954736)) (node (lf 16778748074) (lf 66528037642341) (lf 3178861) (lf 16778748074)) (node (lf 97926681079912863791333380) (lf 1974385) (lf 360476) (lf 97926681079912863791333380))) (node (node (lf 1261038684137005064) (lf 6107603027) (lf 3227907) (lf 117661166649416)) (node (lf 12819226795) (lf 1843297) (lf 3195211) (lf 12819226795)) (node (lf 69823350956087) (lf 7449960547) (lf 3375481) (lf 69823350956087)) (node (lf 12101424440460528091144) (lf 132507057660081) (lf 17046683676) (lf 12101424440460528091144)))) (node (node (node (lf 188423) (lf 1925327) (lf 206716307046456) (lf 12214460470)) (node (lf 35736342732825) (lf 136903762043081) (lf 3326223) (lf 16913129596)) (node (lf 132504104607889) (lf 15705358563) (lf 3359067) (lf 132504104607889)) (node (lf 140200551866527) (lf 68726792429613) (lf 196615) (lf 140200551866527))) (node (node (lf 1302673) (lf 663631) (lf 16980598971) (lf 123157785346106)) (node (lf 30239724199971) (lf 53332555767885) (lf 3309873) (lf 136354475212896)) (node (lf 1556663) (lf 131407143297191) (lf 3391845) (lf 1556663)) (node (lf 12953452704) (lf 69826438324271) (lf 13422362648) (lf 12953452704))) (node (node (lf 10805715081) (lf 62128917192721) (lf 69826438225983) (lf 131954281152576)) (node (lf 1400875) (lf 69825498701915) (lf 3522881) (lf 139654620758136)) (node (lf 3959791645) (lf 13282160193960349040712) (lf 3244399) (lf 3959791645)) (node (lf 98530627489893313900199942) (lf 62129856913457) (lf 548892) (lf 98530627489893313900199942))) (node (node (lf 4228128799) (lf 1531274456545771588) (lf 3350935) (lf 136352864600136)) (node (lf 35737416622125) (lf 12986944728738600452128) (lf 3342667) (lf 35737416622125)) (node (lf 69823216705591) (lf 15906726115) (lf 3473785) (lf 69823216705591)) (node (lf 128107668906183) (lf 1085498367650955440) (lf 548908) (lf 128107668906183)))) (node (node (node (lf 40133852274697) (lf 5436448837) (lf 16712007896) (lf 123157516910646)) (node (lf 53328528744465) (lf 136354476007624) (lf 3424537) (lf 15435874388)) (node (lf 1499191) (lf 1603340847750594628) (lf 3277149) (lf 1499191)) (node (lf 9371806279240076607646) (lf 110016824881924623630434348) (lf 688135) (lf 9371806279240076607646))) (node (node (lf 1695919) (lf 1712335) (lf 16846250171) (lf 136351925076026)) (node (lf 10847144907794593103878) (lf 53332555702301) (lf 3473719) (lf 16107044964)) (node (lf 66524816023607) (lf 1071984270166769830) (lf 3359079) (lf 66524816023607)) (node (lf 811075) (lf 140203907735783) (lf 14362001432) (lf 811075))) (node (node (lf 30238650343447) (lf 132505178579145) (lf 1720444884026638398) (lf 13422362691)) (node (lf 7315267629) (lf 105784551419033653416149022) (lf 3227975) (lf 7315267629)) (node (lf 8389140525) (lf 16712016103) (lf 3375473) (lf 8389140525)) (node (lf 117661570236615) (lf 13577312605488510992464) (lf 688156) (lf 117661570236615))) (node (node (lf 4228112407) (lf 1761367) (lf 3514795) (lf 1695828)) (node (lf 62126769446957) (lf 123710025212121) (lf 3277139) (lf 62126769446957)) (node (lf 69823216672799) (lf 1941613) (lf 3219847) (lf 69823216672799)) (node (lf 8560262138234951729288) (lf 1007667) (lf 688172) (lf 8560262138234951729288)))) (node (node (node (lf 13422952585) (lf 7315497029) (lf 8523833451) (lf 136351656640566)) (node (lf 87046201075363972919820304) (lf 14967087323) (lf 3178785) (lf 17046683732)) (node (lf 34638307680279) (lf 61029942616135) (lf 3318163) (lf 34638307680279)) (node (lf 4362477601) (lf 138554371817676) (lf 16912449543) (lf 4362477601))) (node (node (lf 2214731789) (lf 1712209) (lf 139105000063196) (lf 109964048269376)) (node (lf 126456052433063) (lf 68725718556701) (lf 3309885) (lf 131956831289446)) (node (lf 4228341811) (lf 57731273498697) (lf 3506535) (lf 4228341811)) (node (lf 46734143692805) (lf 140203773452463) (lf 16107044888) (lf 46734143692805))) (node (node (lf 31338296188937) (lf 132505178546321) (lf 140203706269886) (lf 16912449603)) (node (lf 7449468967) (lf 123710025162911) (lf 3408201) (lf 7449468967)) (node (lf 1423205656265441308) (lf 16175145161) (lf 3482023) (lf 1423205656265441308)) (node (lf 44535120453701) (lf 13577312604388730732592) (lf 15435874332) (lf 44535120453701))) (node (node (lf 14966595743) (lf 1540278906820018198) (lf 3227913) (lf 819279)) (node (lf 11216124826914795126800) (lf 1859683) (lf 3473749) (lf 11216124826914795126800)) (node (lf 140200686117051) (lf 59930565189677) (lf 3441021) (lf 140200686117051)) (node (lf 876621) (lf 1666398938913718322) (lf 15435874348) (lf 876621))))) (node (node (node (node (lf 872488965) (lf 1794253) (lf 206716307046456) (lf 102266795671606)) (node (lf 35736342749209) (lf 14899929286) (lf 3244303) (lf 16643981391)) (node (lf 12953460881) (lf 6913024035) (lf 3473751) (lf 12953460881)) (node (lf 140200686117023) (lf 68727060930605) (lf 3441023) (lf 140200686117023))) (node (node (lf 647199) (lf 14832738501) (lf 17114833147) (lf 13893058618)) (node (lf 6644129827) (lf 53332555816989) (lf 3391789) (lf 139652339056726)) (node (lf 11437233557518980268054) (lf 13208337187768711561254) (lf 3514795) (lf 11437233557518980268054)) (node (lf 12953567392) (lf 62129856897071) (lf 12482723864) (lf 12953567392))) (node (node (lf 3288604689) (lf 62128917192777) (lf 2089087) (lf 123158187999296)) (node (lf 1450121) (lf 123160135155916) (lf 3440961) (lf 138554572243056)) (node (lf 4362559533) (lf 62129454227529) (lf 3195245) (lf 4362559533)) (node (lf 1671365) (lf 62129856946281) (lf 12214255644) (lf 1671365))) (node (node (lf 50031738724379) (lf 6107619411) (lf 3252619) (lf 123158724870216)) (node (lf 12819226791) (lf 53332690051153) (lf 3244363) (lf 12819226791)) (node (lf 69823350956079) (lf 7449960491) (lf 3408249) (lf 69823350956079)) (node (lf 12101532530700077006856) (lf 1085498367919587536) (lf 12214255660) (lf 12101532530700077006856)))) (node (node (node (lf 319495) (lf 1925339) (lf 16712007896) (lf 13893025846)) (node (lf 53328528777241) (lf 136904298930377) (lf 3227927) (lf 17046683727)) (node (lf 3959873587) (lf 13134568226422340206660) (lf 3391835) (lf 3959873587)) (node (lf 140200551833775) (lf 59930162339885) (lf 229383) (lf 140200551833775))) (node (node (lf 1433745) (lf 647239) (lf 17114816747) (lf 12483067962)) (node (lf 56628540137507) (lf 68725987057749) (lf 3326257) (lf 138553498501216)) (node (lf 1499302) (lf 1071984270166999238) (lf 3424613) (lf 1499302)) (node (lf 565315) (lf 69826438291503) (lf 647192) (lf 565315))) (node (node (lf 11879587985) (lf 101553310987325458780586000) (lf 1720444884832075870) (lf 136352327729216)) (node (lf 58827831877675) (lf 69825498701911) (lf 3547567) (lf 139654889193596)) (node (lf 8389091373) (lf 132506789404873) (lf 3285391) (lf 8389091373)) (node (lf 98531217785703672605851654) (lf 62129856716849) (lf 13422362652) (lf 98531217785703672605851654))) (node (node (lf 6375612447) (lf 186923151433810) (lf 3416479) (lf 138551887888456)) (node (lf 62125695688749) (lf 1585320401457348640) (lf 3178833) (lf 62125695688749)) (node (lf 69823216705583) (lf 15906726059) (lf 3506553) (lf 69823216705583)) (node (lf 8560262142083443769540) (lf 1085497268139327664) (lf 13422362668) (lf 8560262142083443769540)))) (node (node (node (lf 9739988966106397196292) (lf 6241787981) (lf 2056315) (lf 12214632502)) (node (lf 53330676293657) (lf 6376104027) (lf 3490073) (lf 16107044948)) (node (lf 34638441930803) (lf 1603340847951945796) (lf 3162463) (lf 34638441930803)) (node (lf 1581121) (lf 139104396091627) (lf 15033171975) (lf 1581121))) (node (node (lf 113261375897744) (lf 1695943) (lf 16846119099) (lf 138550948364346)) (node (lf 12282355879) (lf 68725987057693) (lf 3506487) (lf 16643981412)) (node (lf 66524279136281) (lf 1908841) (lf 3408231) (lf 66524279136281)) (node (lf 1613893) (lf 132507192058031) (lf 15033171992) (lf 1613893))) (node (node (lf 47832447000599) (lf 114912724066449) (lf 140204511707358) (lf 14362001475)) (node (lf 11068532859376786292748) (lf 105785658228184424664121374) (lf 3293511) (lf 11068532859376786292748)) (node (lf 8389140509) (lf 15638257865) (lf 3408241) (lf 8389140509)) (node (lf 126457663258823) (lf 13577312605488510992432) (lf 14362001436) (lf 126457663258823))) (node (node (lf 6375596055) (lf 47834326425623) (lf 3547567) (lf 14362001487)) (node (lf 62125695672337) (lf 123710025212113) (lf 3375445) (lf 62125695672337)) (node (lf 106115691405495) (lf 62129722712165) (lf 3375485) (lf 106115691405495)) (node (lf 8560262142083443769480) (lf 811091) (lf 14362001452) (lf 8560262142083443769480)))) (node (node (node (lf 9887797112474236461060) (lf 7315628109) (lf 8523833435) (lf 138550679928886)) (node (lf 123708011454623) (lf 16846135515) (lf 3457315) (lf 14362116182)) (node (lf 30239992635415) (lf 61029808365639) (lf 3375457) (lf 30239992635415)) (node (lf 35737953509409) (lf 1957999) (lf 17046683655) (lf 35737953509409))) (node (node (lf 5435957261) (lf 53331750395977) (lf 16980590828) (lf 12885549120)) (node (lf 1450151) (lf 105181121531399715726917660) (lf 3326269) (lf 136354877866086)) (node (lf 12752216234) (lf 66528037642343) (lf 3228009) (lf 12752216234)) (node (lf 55530236715013) (lf 8855513644349823500462) (lf 16643981336) (lf 55530236715013))) (node (node (lf 1261038684137005078) (lf 132506252353681) (lf 1148555359906676926) (lf 13422420040)) (node (lf 7449600047) (lf 140202833862815) (lf 3457353) (lf 7449600047)) (node (lf 1423205655862673436) (lf 16712016073) (lf 3359091) (lf 1423205655862673436)) (node (lf 57729796874311) (lf 132507192107241) (lf 16107044892) (lf 57729796874311))) (node (node (lf 14966841503) (lf 1540282755446259734) (lf 3326217) (lf 1695844)) (node (lf 11216124835161333678096) (lf 6913040483) (lf 3490133) (lf 11216124835161333678096)) (node (lf 106115691372719) (lf 68727060930661) (lf 3473789) (lf 106115691372719)) (node (lf 745551) (lf 2056419) (lf 16107044908) (lf 745551))))))
set_option maxRecDepth 524288 in
private def p2226074 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1224015400588c600122bcc2af0af11d262b686ed062d013e02787488fb310642bcc5790875157e2c1855e89cb080c1d884e50aea152a3ebc5810ac90a7e14f829d08b51b7e36f843a8447088c11583ea8fab0ed41f4449d893a00aa3e9c2eb03ba09e204dc02b0136127624185730939153e017802d03290eee1dd84588913153c244478b876a1e2c28247d1853e050a3e7c34f076a0fb23e6c08103511cc6131873108111f2e131826e8f930a7414047c7867e1012387c39f0e1d05fe0c0817f006d1d1e08387468f8b063c0c880368f8714042b247c184c609f23dfc10b0f7b006c06542cb84ce0b2c13c47bb8832114a3dcc345080911f62b1847c8e631cc41364505876a0cba238c4710a091ede026801c8eaf17940a9860489db13b4101472f851e1cba24bc4970a4e15bc20445798eae15e23dac263037609c43a7830e860f0c1418386e28f670abc13747b187e609ba233c05508cd1ebe055812e8d6306ec358457f8516104a146c28d0e5d15ae02b8124893312641874531811e0bca24cc57f0a6112562b58494881f0d54207447788ee1262242c48500551e9e21382570d391b0e0e5852d85fe0c8a249c02b09de15cc24144738aca1022237c0bb0255095e21382570ca610b41e0c639028e181212bc42708e619c42e186bb0c0a095c310874d0d9a04dc1e0833706ba0d5c20586c90f5e1b0a1e0c427085a095c35d860508e619c43a686cd0b86188409b87ad0d2210a41ff846f0212040436483c1068a0e0c198840b0f4e1b0a237c427085a095c35d84730ce21d3436685c30c4204dc3d686910ee21e941ff80cb035a0694009801b010201ec0ca8065014603a424986e706620fb423783750d861af429647ad817e06b40d2807b01ce06523a6c35f0821095e21386050d7611cc33886910ee210a43a6812f025a02ec06180bf03021b0c1e1803704ae10443d686cc8f5f159c1c1846f0a5b14b437247ad86760fb436487ab87061ea620287a78dba1b923d2c225044611123cec26308161c76398826e88e7109c23986ba89f31c741794473884e11cc1a483470d9a1bbc3644473884e13e43668473082113e60dd84050ace11bc27c4473837611cc3ce44e789ce080a3cec4270d9a0cdc06184f908de170c09785670c4204dc20544f989f214b439d47398e721e5a382c70509f11ac617f830e88e70cdc0dd842708261ac422282a10f2e13f4239853106260bfc1aa86c28d6306ec1ba83170a6211cc27e82730f3a1ac415885e485d30ba402f47a383760d1c18b47a1812e017a3cfc35f0ce11cee39d83128f3b0a3c14586710d4e1e6e0dd86fc8f330ac43cbc1bb04e51e561a1840a89d304241f74469840611a4274479381560c9a3c8c40d00be15bc29384968dcf111421f84290dcd14062c185008f1f01f402780368207040c01b478d8692176a3c5c3ff08b11d8621387608f130d741f74105821a041401b44e384ba00da230c46109c6080a3c3c24d07b9010e021804103411e161b18365061d1e0e131827a8f030fd4229477f8afa13ee2b584fa8efb05b4092477b874a0f523bcc1d3050d1dde2728202831b062c0c680368eeb0b6c22d417b82f205ea3b9c2cf08a51d960a1814500f61d923b8c4290edf10ac108476d830a061c01b4555855e0bca29ac5550a691dae0bb812c8ed310b421f47678206032a3b2c0e5006d1d8e1ba82a10879089e114822708791d861da84588ebf074c142475d8ada1bb427f475b8dea0c9a3acc1530c011d5e23787558ace10222bfc55d0afd1d4e0d6807b03491d460a685a689ff0bfc19d831288eb13fc20284750add05ee0bd80368e9f14c42ae84fc8e9b02dc0bf81308e9714b4237856708091c6e38d82ec8e93038c03d80368dbb1b742964747820200da3a2c5570e8715ec29647378e6e1cca3a0c52d08de155c1ee473f82fa050a39ec159029a18da0fac1f703ea08840e3447188e2148a37ec26304e115a626384710ad21022266c34503421bf426644a78af6129a39dc3f704e11ce6179871b8e3613e239bc73108151cd62f581090bfd1c06380852c8e670ac413947318dd2159a397c35f08291cb619f84068a5f15ac297472b88e213ec139472982120fb2393c44f0e4b160428f45558b061552391c16d08a512c6258858309211c860158203090a15d4272471f884e10fa38ec4cb0a4b149c292471b8af6148238cc5810aa914e62b58538897311dc25c45818b06160238bc5390ad6161a38ac42d08011c4e2b585688e230b3c177470f8592113a259c56b09651c3605d812b06660cd418580e907811c2e2c387098ad61412383c375087d1c162bd84928abf157c1fe470380560064241857308f1123626c846d805611b4246470188de159c20346ff856e0bba37ec40b08ee15c237dc47509fd1be62bd85788def101c2b3846f0a5a0c4237ac52b0de7160c29a46f18b0612c2377c35b0821119e002802b08c615d42424465800a119c23246ed8aba14c2375c47709991ba62bd84f88dcf0b0c16282108dcb0bfc18846e3800a080c232856309cd11ae002846d08d51b86312814b0c791b7e2bc86dd8af6159a36dc02b01fa120c2b984aa8db30d4405d80ca8daf18943178629037609b236ac3f902451b4e02b827c874f02c41d383248da309ec1fd81248d7b1af4359833f0d691af61a2833b0d79) (q (ReplayFast.packedGroup 6 0x10417847018e021b92440c01b03e521fe04080648c5b18b431b878f8bd205642e44101820e0404084876d034e1e3c22d845d085e216c1df42d78a320b5a13ec3fb04f91c96229872505dd21f602b81cb0f8121ee2c28743061d137618784dd03c51f360b087cc86530e94194447188e20baa43cc4df09f921de164883c8aab02042aa487587520e8c3904835848e0d043bd472b906a079a38bc37f03761caa2aac37f048e1ac42aa85250a650ca62b98717065111c623882788a5b0ce41d2852c8fb70ce43ed46c3874a1b0a439c1cf059521c61f8886f8dbe101242fc135080d12de2b983f1064512ce1e78541083a1142240c4b7096613d42c3885e803f120c240801e8993091c17843d9834213241ec4869883a21a2436c26304f1136e0f183230de6136a401c16701e206821bbc377100521ae1d2857308aa10742ae4869883e1c82433c1b903c52196185840090c7107c2274541849a1502430c0570ad60fec13d485f84f60fcc3b9485d839209fa42dc35508212166164845690af0e0c1eb45358a6a0c8a42ac185077d1b9e1f9883a8c5b169c20886e70c5a0d6c1af862f0c66189431485c910a7091c39cc08f05621ce2427c10703592136214843e8daf1ba436b46e788221b9c1ba83370afe18ac314862f06aa18c4427884c90a30c3c3a7826c909f0bfc3da46d784c61b5a426c35f0c491b9e31386e6909710ac220449184f6124402f4849811e017a423c36b087d20f641e8456907f0b24141414b829620fa264c4eb099120de2b588370911040e085810290030cdc400835b0d8e0d7c1aa866f0d821ae424f857f0d49127e0dd82ff03961ed437e84f709fa1bcc24f83230792078a422c1cd09aa139a400c6af011e0ac41ad835f0d8e19bc40086b883f309640fc484387ea1142420c111000920fe0aa85e8907b0e7c191483b859e113a41cc30f07ee09b241bc4f5096d1c9e39382ea8e570abc395843a906b127c27e472b8e5615f2089c11306060ff20b5c10f00aa05aa419c4e706061192418c58f0b9a1c82404c50f103a2024390482f80aa017a416c16d08a10e4e1c98549840615221d6c3ad08a120ae0c1812c870b0ae41c2843a905308b411882ea904f06cc0d7826c904b08b411983d48cb717c42c885ed0e41166633e865b0b321c82411c3a1064505ae0b58124900f1fdc40383810a1d124e1eb83dd01ba124c12748218d1a084240fc7f1073219322a3c6b50cfe151a40ec17502e612123b8c5b10ee115d61ee8575049a121240dc49d04de0aae15f82aa85470a8c1774819801a002c0314817845a08cc1ed4515842e085413944c189da118423584d1022613040e24511845a08c4178421d843a09ca15fc26f043609c2155c4690a2a0afa14dc49d0906118c288851b05aa098c37e826f04360afa035c06b04dd019e13280670556127414d4815893a0b52409c1b3035e09c2408c51905a9203e043807700bd1276132829704dd027624e809c901b08cc118844e901706cc0da855e82e3108416881708aeb0f741eb82430ae905be210816f10130ea422848078fee0c5c0e0850e900b0e7c19848038702139a400c2470e711ffe0a386028ffb147c17747fb874a113a3fcc2f1079e11523fbc37706020c423fac265054609ba0b8c17108a51dbe344844508820e5c1cc876e8fe70aac13747f18c8208423f7c647051619123f6c00d001601823f5c16702d2121a3f4c25108c213ba26ec74309b91f9e1b583be8fcb025c04685d88923140424847e38e8a0f5a3f0c2b104dd1f7e21087728fbb10842b94777889e1c2c13c473f83760c4a2c1c2a3055a13b22bdc249047e15722bac3a30a1d15ce1d284508ac7121c26a81ce8ac30bfc193455d859a0b44390455b8be617fc2a3c3990421150e1c187a28a83090c390453f8a360b52246c1bd04e50746117848d03a114ee29385298b8a051c2e445278292054c2f4451d886e050a28bc4330e7d09a616682cf09da11a4134846b09830c0c2af41d9846e07620eac23703a9075e11b81d683a308bc0e841cf845e073a0e6c22f039907460d881d0839f06c40e741cd8362073225fc4c1097d12be26084ae88ff130423f42038a3a080a015c51d0055135e28e84d68a27158c29f44a18ac61282247c563091d13562b184d4861315d4184450f8aea1dda002c575000914362ba85468a1315d428944bb8aea12ea241c5730905133e2b9851680f3133c03c44a9899e12a21fec57b07f9122e2bd848a89eb149c28444e18a4e1382054c55d015113ae2ae855a89bf157429d449f8aba137a24dc58309350a6e2c1829a87fb15841fe43698a860da224dc54106d10c2629483088537143414d448b8a1e0a6a134c4f504d1080e27582028153127c0544079893601e2015c48b0055120e241802a890f121c0154467801a119a272c23309c90c1e0da83068ecb00cc3b2470380161c0a3dfc35d0f7d1b9619d86e48efb043c3be40b3801e02ca05ac00f016909a60d98268861306d41844251845a09420e2c1af03890ec611983b085b308c416c42d584620b5216bc23105ad00660058018802f002c00b41d1802207420e7c011039d073600881cc849f08b4127405b801a016a3c7c2390f1d098611a8260877f08ec1df42e384720b8a1e1c23b07851f6e1d282ff06490cbe0e9832e8913098c02b827a88c7) (ReplayFast.packedGroup 6 0x17cc1068205102e0e72380c33b0e01205e46d888e8a8f17cc1068205073a1a1446c820b041a151c46d8816911f051c31348178c4e205c0a38640902f205c3408375046a08ec3948109066e0d74447474b8e960c42447c8dd084e0694097888e91bb198417f844105420c4429986fb0f2e19d246dc42d0289236601a820d01a5205e1a888168e830d1c123874083ab0a3c14581d491af1e8c1a3852f0ab2091c1ea407580ea017a3f1c7e3113d235617a845691a7161422846d384c61b4a468c4190ee5233e21388cd887e08ac22048cb82da048a464c8490acd1f8e1d287e2916b095c22048b38d860c8a112c3ed044a0fa2454c7a7088121be157886e911706ec4434879855e09ca43ac1090351216622980df089d21560d681a7021a1db2424c6e90df2222a423c109035920c61cb843e90371aec0b286168963018c2588128900b02ac4024269901609a2259c22d0965124e00784928ecb204c3b2470f88621c3a361c1b10d85205e11b823b066909a61188268898306bc2604809901a20221e7c22d079d124e40b8492853708c414d47658462206a2bdc2310af51c3e10788548a8308cc43a4425845a1502033c42500cd1576118855c8d8708c4387449f8682127a2e8c5d1106110de19c86c281cb10dc07246b1867a1ac20e8c01103a100b601687648f1f0d3c3c748458be60842411c6270421208634482108fff10d441046358c5a18d2235c26508d6136427681cd10451cfe38287e08e370bfc13181cb03760c9c38bc87904e1147602b884887a71a4410843cf87a60f3a072c20f0a3a03940a24179828a05e406946fd82ee04aa1dfc6fd020e0efa0f6c28703da0a0a387c2cf059a211237ec0bb06ae1c3a2aac417088503be1c180ef07ad14e629c85870fb90efe0bf812c833f051c316414b8dde01743a688cb11521c5c42d85550296067c42c8247108e1ce437e419f868215fc1df86c3108e06ec0cf47178c3604cc32646fd8b8e04cc2e54561867a1582370c33d05fe1cfa30cc24905e10da617f833d037621f43da8312833f14dc37486fc82971924099861682031064227405d8dde040402e86850d8e233c02e819f0c9a04cc41e861a8203017408086ef116a1932080c05d0dde1a14080862d029e17fa02ec19f082201741b486190c9204cc30b80c3025606240a5461986d201742098411066e067c3a6861905161c6c46486e10e2e052c32347178c5a106c38b814b0c851c6e1bf88cb108e2164157871703760fc41f988508c331d340cf885b08220cdc1b4883d11960efc423849f0aab192c099861886d3155402e410182fa0402067c3a1019e0da22aac4110e36155406481a48e3717140a8862d086605f444c8101820206922aac17d029e18b202ec05d0cfe1ae4467805d033e1924099883d0c2d0176208833710b6067c3a685550ffe20f4465805d077e1c6c325849f108d1cae17282908e37216c02e83bf08220cdc0998619093e18421dfc6450266184a02ec4270826104419b83c505160efc164884710b222dc123872b00ba1c6c3cb48598c2a04cc323472b8376091c3958796908f18440998642877f109c22d845701d20efa41ec4111003030c09747ff8aaa10440cf8651119a1ffc061812a8fff06243ff862c8f6b13d42994555833e111c2aa87a70f6a10422aac4110aaa1ed634d88010bc5155644c88ce877f211c1df419f8e9a16b42dc86ef0b7a216c2dd87b50b6e104419b85b10aaa1704213843f119e0dd40cf85a88aab1d342d685b90dde16f442d85bb0f6a16dc20883370b6222cc2d481010b6615540d647b585fe104419b84130afe16cc2da87b5107a0dfc2e0419f884e067c35885b28a6b14d41ea419f848e14cc29785250ab20f741ea819f073e2164264483d8396098c0dd842705fe1ed4138837509ee10f437982f51079233e21384130dde040438f8441035a08ac17c839b0456083c16348cd8c3e04cc32848cb8c7a04cc30548c9831204b2463c0bb025d1c3e09580cb003605fa197c1d3065e1c3c140457d82ce0ebc22843c9855e0b3c20c857d0a46161c21d82eb079220ea462c8b30b811f7e0b687de9187054c2f148c182ae22fe0aa85c4917b227c35448bb885a050a45cc5a302a6168245bc2a1088122d60aa85fe916705542d148b18dd21f2a457c229038d22b632580f50bf922ae32480f50bf522a632981330c41229e1b980e581ca034a452c60502b21792451c5d502b217d2450c81d090a0b44229489f85fe0ce4188489d859e14042c0878302361dca44dc6f30fb5226611d823908ad225e1b583c289370bfc19c8324879f15041e7849a912b174c10848938d120e641cb821091230d5c0e98334904310b421b88208c7318e40a885e4911f00cc01a8194911b10c4200488b8f6210ea444c1830349221e13883f7061d20ce1fc86f68f5b091c1754761860220ca153c2a7059a0baa271c427110a1d84082818509c50ef61de818508b114161a885048f1f0ecc185832e802714ec3168635002618c419d862e8027188c3c786370f5a004a43fc10903491eb605d80b90c5a18d431380bf0c5e0d141a486330c4a1eb421384e28027188c443857108ee0cdc31686350c5e0d1431981090b4e032c0d6801310fd221e31684090c69138e3e7888509c5215614e829f10aa115a442c3b508ae01fc22c4883808a))) (q (q (ReplayFast.packedGroup 6 0x7e0af853a800f001c00f415f885a050422180cd1045016e45c804302c6058402d80fd917618d202dc097092e10242b8856f08ee1494179805b008a019202dc097081215bc29282ef059e14442b8847702d205943f5848f00b61e82045c04302c6022c15080f3888210b42f4408b9172025c24b80430c0205a40b28097081215c42b784770a4a144417782f3059e017c032805b008a1982021c0430bc2054c04540ed83c21f142cd40db88ee1ba429280650aaa09ca045c601008722e404b84390272102424b85650ae215bc2c086eb0a4a068402180db0116054c07a85de81b70a8c3d682b1055a17343fc85de8117025c09c84090ade149415185650b021eb42b386e90ae21bac41382f301fa090c3fc40439172025c09c84090ade149415185710dd606842b285810f5a159c3a18477092e010c0a980d501da03cc2e6815f0542176c1ca808b083a0c04229831105a20d2406d408b855a1574045415f878a04e420485650b0215bc29285710dd6159c41f86270bb5010e1e288b9012e04e420485710dd615942c08477092e10e402180fd812e04e4204856f0a4a0a8c2b285810f5a159c374857108ee1bac41380fd08920bcc3e187330a2a01940f0859a81fb04e4204856f0a4a025c17984490ace1ba441385710dd60a8c2b285810f5a03f441383f30d1a057a06dc31503861c0c0324043812e06843d682a1092e0f1442a845308a20b4406d86db0086019242ac417088120fe3e1809705e6112415187ad0812159c37488270a2a166a0afc421083a107c0af84bf09d9207e0a386348b37094427884ef0a1e120c20e83ac892f166c24b88188ff3068407c87f88aab002423f44f3873211121cac4090ace1d0c2b2858108721b941ca83750aaa114a23fc27305e60194022851503c2094400c847f09e51f1622887c508a5018e44180628fff0ab412182f285cf150425982e709590f661d2886b08aa0b9e07882e707b11fe640181a109660b443fc47c585a2150207ec0fd08a11d961f9841d0ec91e1620f82cd08a512de1d286f30b0212da307c3490f090b8e06e886880fb01f41714475869211d43cc458382ae054c30144e5917e178a224c2d10c1d03f60d082f301b603f2045c2ad08aa1eb42c184e5011611223e1c0990342012c17947ad846608c422a4797829218b23a0c38301ea1d042a1457d859e1eb2245c2670915152641f8452848b10941d884e50aa6091423644b38a8221a422844ad88aa114c20f854088931fe40d043eb872e156a07ec04b005612cc25680fc872b0bfc19d82cd0812159c3a185710dd615942c086f309fe06ec0e083eb08a215cc2be83ab072a026407981a087d7107422488b2872b1c0427f81c10a920e52045c08b07d51e56006800f02511dfe21684408d1b0854136420b89fa0fc41054047808e1a323b6c39f01560cd23a3c5fb037617ba3a2c3fd08960c9238bc79503761d72386c1bb09fd1a463408404877f0d0c0e582cf080a0efc2b2468d80960bc2151c2cd05451a2613181bb0e2e10da1dfc581077d1a06292856e877f1404379827907e60fdc22983bf064d19fe3c186798f8610222bec4510afa0eac2ae406b80d60bba32bc1530be906ce18283ab07fa234a0d8c1b10366195c16782788ceb0034008827e8cc3123c3f5461981221862320c2cf10d9158e11785628c4f1ba43cb460f81160bba2f9c85909ca113a2e9c42910c90eee21783ba85c310c4170845680a70f9c02983e88b6316c435a83490cd516c61a583450cd1151e29282ea8a170ed41a783e689c719341cb881e89730a7422b43bf815605840984331876a0cc2019c033077d126e0198746890300cc42a445f8066138a081c03302050846019821082ff00cc0bf404f8066013a1fcc0330f890636019818c847300cc3b64105806604120bdc03302f5085e019870c806f00cc01b420b8dda0c3a01ac2ef042e0bc2019c20b006600d446e8688846f21f428585070972137c2b583f9064508361678480840b1ac43a283d4806b08dc42d8681041619fc208835f0cc2127c33a403380661a2401a85650de6082c42d8681082219fc1af852d0cc2072c11b40358ba608e434640338066190401a8627028e17ca01ac5d3040a1ffc01a820d01a6051211dc1b703e500ce2e9868d006608e63488427113100ce01982378cf208dc11c82868067082c11d81610aca1604019860f02ee189c3ee88c70d0100ce2e980330476111c01a8115032a08143ff85670dd2174c346845f0efe110a22fc20b078a0834102839a847708ec2e9868d0a8e189a11dc45f0c1e159437882370472043c11d85b1026e15ac143867888bf082c2e9868d08be1a442378681074a1594379812b0156126c33f48dd880a0d1433f45d38ba605642f946f5886e1bd4358485f868a217a46dc1cb04f11a160bc8142847708e411d816102da1a12411c37501ad1dfe15087cb0ce9117e11c823b084e117a2a3c42d11b908d60dd837f04da1dfc21d420b846a236c34685470416083410285f3028e1da441148dd806a0834069814091b708d40aa85f28d0b117434843eb813211b211ac5470d0a08d411d864102120faa465c10f1195236613b83268f9b0b3c3b987cd05dd223e0dd87490815205e3a186b08eb70bfc0e5875b0d61151e2a38685046a08ec40b86410212030c1f6481791b2) (ReplayFast.packedGroup 6 0x23141518526847710fc4668441072e08ea1ecc0070b650eae406850f102217ca058c123024a02c4057846686df1d642f042bb885a22dc177401f80ae0b3c00f421787561142106c339042d007e106856b003e21820b4c16907b21a620b4c1690bea09f60a985d4828b0dbc0a24237860a0c8a094c0570de21404094419f832e052a0b1c58108421522094c27d0ad5031602b86f107ce1db4094400d87321dc2005c3d90016031400681630b910316293800b87b2002c211800d917204e420485670dd215c423b87ed102622e409c84090ae21bac11b85650b021eb42b386e908ee001c172800d08720312005c00b07b222e409c84090ace1ba42b884770dd615942c0808d1032204c21187ad03420aec07a88c70bcd002e00683d9117204e420485670dd215942c0800705ca067c1fa87ad0bba173400581d4833f0f6445c81390812159c3748571011a1bac3a1800d032e108c0d080f5033e22b415087b103a9108e00683f582c222ea0cfc42d0bfa067c45543e78de21604421856a87b305a42f081690eb100361e2800c80e70d142dc40718b021bc403980710f0204921c0c1c1070220e21d4c26308d50a6e061829a80b7026402d41b3883a06ca1c5c349111d033e1bc80ce85cf1eb4259400b8832002a14dc0bb05cd09161198244840b0d0410241b5836a1d820fcc33d0eb5033e21180ce802300442b141f7884e1102062c00b08a6203c0fb400d82d2230436580c5118a10242b386e90ae211dc37585650b021b1c345865d0b3a0a6c0fc861f001a0aee0628237000e0b9404683691006015c02a84630a36205422984ad05761ec2006c0c5081215c4375823708ee001c172800d010e20ba006c4090ace1ba42b285810de200340fb41f9918207e446386c083f3230436381690d960314204856d09d607e21b4c08d00bd0a6e0b486cb018a10242b684eb02c2059430f846f0d8207e61d2833f0c0607e435c4237812603e40d042178ae60bfc43d400b883a107c00541f788a2114c1d4829a80170fcc005419985720e2c21d416982d2216c35981990dde1ad20ccc3a502d2001c06284470afe1cbc34f866903960d042dc883d0c2e206c11b416982d2216c10b416987b21bbc003857f018a001c0b4819903ee1cbc305866b02ca0e9419c83e707ea15ac1b484b4881f0db418643e782ca11442c4836989d607e42f741f78e5e19920ccc16903320da4344861a82d3001c3978411066e07dc33581690bdd07de2088337033206ec17f81f70a560c4a0ccc6a1074a06621ecc3d9000d06660cc85f687b31bbc39785ad0b7a0e940cc85a283ef072c0fb40b3894202ca0ccc34103310e562ed81530bf50dce214842b11290aae2e381530bcd0a8e216843f088223341cb82c3042108ee1618894835f19dc131822f046608c43bb40ed835e06d418740c5800e031409c823b054603b415542e7816e02fc1714227844e071a171c3ed07de0e5c1e142ab8476031409c81330c3a1b1415582dd918e1afa155c1390c0203d435b838306721f8a151c23b1182010a11dc197018a20f40a540ed8ede0b14161882111262132062c0c501da169409a885b0b7d085e2ee81530bf906660fc8383102e155a076c0c50332001c2d285bb026a16fc209874d0b5a1bbc2de8341051616d40e584b70a5603b42d141f981ea215a0fbc6f30f5e15820eac5730fae1f1a0cfc44303370dd4372416784c6236a062c0c5118e16ea0afc4050ace1d0c2a140c58b72001c0af85bf033616f419d82ff03aa16b41ae8259018a0a2409780ab016e059c0fb81f9039206dc193819f0a6d0316003815f0b7e066c2de81d50b5a096419d831903b210142b285670de61d0c097835d05fe02ac192839f07ce0fb41ba80c504760c3a0eac33b03761d74202419f8e8613fa0cdc5bf0b460cfc2dc816981ea0e0c3f141678512006c01b82dd0505057e00384470dde1d342de85ad02be16ec2bf85a30b6a16e41c186f482bf0d5420781d5042d03f619e871a81db150c2dc408b8de21604465880508a1010e2e081390d95001e0cb8007007723044618602803f1c2c3c04007800e007c0a985f8803f001c2ec400d87ea0fcc3b28123057e0b8c22a400b85561ec2003c8b9000e002c0a5800d0f2e04b409780e7085a051438a837301a500362e2808b0e9a176c3a085ce8017001c45c801f001605840b188bb0c59002e0a9819f0116010c216809701ea068426284c7094e1254032803b012e131c24a805f00aa132c29287ff0546130c2c087ad001610b400682a108860dd42e682e68087010c045c6ef0bbd010e216809701ea068426284c7094e125403280430077016c01d82a108860dd406b80cd0289010e04b84c7092a132c29287ff1032130c2c087ad085a0034150844306ea17342e383d9025e02ec2ee400d8996149404b80430019007e00f800680b703e412684f90341007e00f862d02921712021c2d108921c9429086e90f61007e21688bb028a229c38a400d85e60a8c26184c5098e16043748495003d002e006800b001e12c200fc8190f5a019413987b10a2a06bc07640079172010c0b08163000e04e407e4007808622e404b84970116016c15885e1033610242b884a908ee0a840b08097000e019401d801e800f025c204856f0a4a14442b884a908ee0ab415882a102ce05a40b08065000e)) (q (ReplayFast.packedGroup 6 0x2ca148c7130f7100c601885f902b217620f6c3f10e9506361ab832e80fb02ec3df817f08dd01461c084588063014401886ad0e9a01f2064c43f119a0e6a03ec69300fa0a8401886ad0cce104419b83550d520bfc0dd827309fa1bb4189407d80621ab435781f7088210ac208841306aa0d7c0648291035a01f40f640e58702115a018c03100a3191c2db800b0d2500c635786930b6e06343558109035a0694018807b006e014435480e510560a6c09740e5806e1aac08481a50c2a04dc1d6835107de1ca41cc8491070203940ca43ad817a1c5c3df8666831b1aa40c683830bf106360c686150b6e04dc1a2840b0ace1d0c37486930bb2221c0e181c10b2e196433d87f706220fdc18187f30dc506362fc86a9070612d43dc86dd1179038e1a88109072e0eb41f4405387020d4422c845707d2014c03f818d01c60fe40c944c3866e0cec1e0445d8fae1cb21dcc1cb0f821ed4358431986ba0974440420b8772061422e40f9855e0d1c0dd837f04160fcc1fb80f8810b0c64042419d86320672070c50501c10cc619880e0896f0c643f341ed863207b2253c319094d022e04580e0818b031407042e386320b8a207c319081d12d646380e088df11bc07044b38ba603821ddc3bb01c112c628580e0806700cc07044ad8ef20382197c32f01c1126644880e0877b0ef4070449786321c3a249c78b01c111ae3c780e088bf216c07043e7910a03821e1c45f01c10f063ea80e0876f1f3c07043b58ebe038205cc0b901c10cb619680e083a7074c07043b3876e03821d6c3b301c102ee05d80e086a30d44070435586aa03821abc35701c10d4e1a980e0869f0d3c07040bd863202f219ac33501c10cce19980e087430c6435e4381876a0382195c32b01c10c3618c830c86170c2c07041d9863207621b7c3190785075e18c81d686d31b64070420b83760abc11a820b04d90ba60be843308b10a9e154846280c70254031424f8912015c1744237826e01540448790810b03a41e1405d848e0a9c2be82cf056a0bc430c80850a8201741ed41e1856208da086c1a7035a04340bd419d84ba00bc1ae83ed112e1292070c0e1033901be2108722806300bc01880a280db01542b884770aca1404378805f00da01bc368408380aa020c02f408d811a150a070c5fd01c21b04127842d03c10b1e10782ab85ca0b1a127c0e10d8210fc0f08145828a1a120f0c5dd029a18c20e2c2b1026e10242b285710ace15bc2c084770dd21494032805f0e661fd43d882ef040e07840228055001208540e284d1099e120c23082d902e60eb211bc08505dd081e1588530834304dc20440e18bba05642fe40d381c2034a0cfc1ad034e060424d414389f6050a0cec6950c96002c2dd418990e20c420b1c1390c9d055e0b681628293108441641478e7e14720a1c5230e2104e6377864c81f3126421d40f584ba0fb2078c43508010366167827e81ab051c2d34097874208da049c207041e0e6a046c74f0f35021e13d827900b2004202ec44f08aa0364434405b8482092c1734043884e125a01dc03b0016195a01dc5d50017002c00387568017001c0058139026600ec0a481570c6a010c2358496807712b40c4819e801714ec003803b04ae002c0c481428017001c01d825706de0f0402d808d010e024c04b819d0fca171c2ed858f0b9a002c21f85df06ea0172068c8330249016e09d836f01f203541e080f5000e16442fc85c50be2179c15885690812016c0d085650ae2159c2b780f108ee1ba429283690a3a015406840f581ea093a06ac0f900760dbc1e082ab01aa093a155c5f90b8a036e15884090ae2159c06d856e81ab03ac0a980d50812177c2ec85670ade07dc3a185250542176c17986e50c4e08f42ee87cf0b9d03e601d800704ae0dbc1e08395088210fc46682ab05420b0c1f38345099a217c07a80f101f215c42b384770dd21d0c2e2884506d20d841c0826f00aa099432d43e78962054c1f3405d868a0172127c56903410176204856d09d60f742b387430dd21594378805d110e145424981c3049e048c42084f08963156c1cb85fe86df00ec1b784b10e9a001c12b843f0882233c377841307360a441b588d48963001c12b843f0882233c42d857f081e223416344ad903e1712183c3490816159c3748743060d108e211851c894f1c54207843e894b09743c4404f809e013406541ed850e07b40eb449783120a7a248c211072e1aaa192c383113d0c1e1a481bb11161d8c13940a9860e0c941b380a88783124400388c10d9e058445d83c080bb0d2420586dd1115010e02e8042892b0ac43ce4491800e058401d8257053d0f3e1e78440853f1164220829f091f233421f836b042111f602b867e88c7099413743cf8eea233414f82c681a300ac25284630a36121c23e80650fea0f3c16c80d10992000400c43cf88c6146c3fa806510260b6417884c90e06002413883f307ee0f3a235c427086618da03ac23107e901b603680748893015c24844238e0a1f2a1fac22f10da19da1f5c67910d9067e1f58142826704e4099819f0c390fae21985e48477203420c868a801710b411d4007800e002c1fa81530846149c21685ff088210fc16183ea8847160c1fac53b000e002c27283e7885a08ec2ef43d9872e22520a2c43502890a8e2d982a30b410036220800d08890a8e1ec800b0b7a) (ReplayFast.packedGroup 6 0x1d5414684930d9d0a3624881bb0b86002c3298257051a159c1e986cd05ef1e7c208428d84ae1104150843f06ea12440e181c10b3e1ba43a18463036a0a3419b8310851b095c24881bb0ce2110415086e90f961a9c14686cd0e8610fc1ba88cd036e1b940e984c10512131417b828089830aac14e82868927179415e8849071a1812248c5c30016194c45286cf04ae124427e86ed0926159c21f837507a61b34208845f0d621e7a1e9c8cd088210fc31085c3026e102c1a2833b0d92038c08483d3035a0694161807b028a12c62a780a289271ba4248c5e504e60a8415e88b50d9d121e05c8766890b1ba43a18838874308541d0448380f6028a0cec10b033911b616182950f91119e09b85b2886b190c4518467086a18a2235c77b0e321f7220ac35f051e105213ec5f508ce18a4235827d0c8511ae2fa85d502b210d634d81a7885a034e0a28768805b06940d3849b005a10d4069813e88d3061c11c849b014206b2233c5f5029a17520cfc17f0142067a230c1a5034e027c24d445d858e0e6a227c09f014200da013c02708190fe629182ea86ab0d741aa43f585b6116a1f3c0a102f50ede20c83ad88ba15ca1d4c2c3058a0842082c0a1013e041204bc4d70aa1008e011809680bb008c02e41c5804607121bbc02306ed0e8601187e88153008c054439380461b8a058c02301610d4e0118868836b008c0da409b8046026a19ec02307510cc601188a085cb008c4354291804615d204ec0230139096e011881c8477008c390423380461302118c023072508be01188068407008c101422d80461182114c02308d10886011850e8403008c27641ff804611b20fdc023090900ae011802a83e3008c24141af8046139a0a8c023090d03860118466818f008c38140b3826e1e7203ac25b03e1014e2d1800b0bd500a6029887f0052014e0c1817d0b8e054430340298052098c1d08405065e159a014c82b0c2600a430f8427079d00a62e381590bcd009e34082ee8047008c013802903f607fc10082e50d0e014c03a83f9099901d6172868700a608bc118867300ea19dc4368201004600a40fd81ff004e031c2834075845201d416d868f0476162426f80530402008c01481fb03fe009c17280b30d0d01d60298201004600a40fd81ff004e19cc03a833d0cbd031e26f80b38166166203ac2890505014e33e867304521a2c118823306a6197c03a868300a60d3c0e388af044212c41f7868f0832113c2c58525035e0eb40e98289018e07d203ac2e50d0e0a4411640538cfa0d4c32f867304521a2c1a7833104aa096412e83ad0a3e14042c080750476074c235868f01c2124c1ce83ff0472014a198c67d06a6197c1a78673045208c424883f50e12161c11d868f076e02fc081833107fe0f9a248c2e50d0e19f41a9865f069e13142d78491026e12d430644cd85ca1a1c114868b0ce61a441d644c583a60a240f7435385ca1a1c1a9867289230b94343867304521a2c1578490865f1ba43d942e584521a2c172841081670cec059422d84521a2c119822d06fe0d141ea40b385fe02ca189c429106108a611484c50d060cbc265868706261332265c28b0825131611484c50852132a263c2c5088913161148831098d08a62d78229065e08cc11684c50d0e1bbc14686830cbe19f433982050e720e0c2e244c58b5e08040ff81fb0052009c011822d0ce61744103868109990cbe33b8229065e19f417f80b30a7a13d43398231045e21b2197c32f0d0e13143778682898b08a410081ff03f600a4013802306721662197c677045213141978565099b1014262c229040207fc0fd8029004e008c1fcc33b0b310cf619e8598865f08c4117832e86ab09641f7422988be1a1c1008023005207ec0ff80270452197c339859906a708bc11683f8862715941aa858106ea131421f422984520c4c31f422984521a1c1a98410899710ac1a0c211058a13ca114c20103fe07ec0148027004608a42658598845308a41a08441046208b4150869105d5132e1188229045a0d0422082a105d6147c2c083450d060f0c084868f034a05843d64341846208cc1168417085210ac3d38211098a1c9c33e858705421c4c222840507320d143414229846608b43398341098e105c21587a7035e08440e9828904a60b1426284450b120dd4114839909d607bc341833707a9131e22088cd058608421a0c429087e0dd41cb86830cfa0d044128291852215621a0c20103fe07ec014802700460d021aac20103fe07ec0148027004615b4275882506830d142cc4105806e04141d983ec838b023c0e242fb894e117a172c34106a90a56172829485270b9414940a385ca028a130c2e504c100c617d803081430284018409f813e00c2161c2c300610be617c803085130a24018425f84be00c212dc25b0061096612c803085ef0bdc01842df85be00c216dc2db00610b16162803084a7094c01842f585ea00c2145c28b006113161188233082e109c227868e8923102434088288667074c1994313862616ba1fcc3490376078c270856f08090eb61578828851f0a3c0184341846608bc116833706b61a0c33e837f05fe14d219ec233045e08b417f833d0376136a197c5010de609e41fb80b28627002c339429b8536061c0d3429b893606b2059c22f04660c8a045c16d0115025e17f8341012e158419184e701ba)))) (q (q (ReplayFast.packedGroup 6 0x1a41b1823f091608ea009c2cf000205840b2816d0056004c202856f0a4a005c01a403f821a098c13687d3010d00d62d485a70b7a04240d480810575005e00984050ada13ac2b78525005600fc000817302ea0594167805d008e043412682a107ba0dd42224013805600040b68161059e004c08d803509ee147c00b82630b420ac40354035859e14043c18016802700ac01f800102e605d40b6816502c20b3c13a84090aca15c42b3856f0a02160425487430a4a06c433a801310760fc41f9841f083a09e401a8047007a043402481cf09a6088410d821f062a018c2d34049821a00f421c83490696169c031822d0a8a0e440244063843e01262fd80d7019a04fa01ac01106a6077c01a4013859e000420485650a02046433a8275036215bc29286f1066e00ac01f817302ea05941cf844b0136049c02480630696004c00882cb0121004e000816d002610242b78525059e00040b2817502e600fc2b285010232112c3788337073e026c093804900c60f2c01e82eb05420f1c1e68161085a029c0668140814f00042b884a902da035c0794063859e1594280867504ea06c42b785250ae212a421c80ff076215342a5855309aa144c286850903fe00f4086811d024a0d2403182770abe0c2405385fb01ae087c1c840638ade1494086888309c21594280886d0596079410d8062824b15bc292810d0ace1d0c2b28501069a073c43682790596018c1fb821f04360c5208ec55303fe153426a8245049221ca086c10d05dd012600082cf0812159428086750ade1494015817302ea07f41d1811d05de0bac02481f109de09441a485b8823b000420482cf0aca140422581190ace0d941fe826302da0a8408e40ff808e07c425580fe823b1dfc314409b8156048442e833480bb0b3c2b285010cea09d40d8856f0a4a160402e8011010e0b2c3738091874615042128035806a0bac15a809a80bb0b3c2b285010cea09d40d8856d09d615bc292858100ba026c264406385d60bc404882c080570b3c02b81a10aca140413f81c90de204dc0008119024e02ac01f858104f60fcc41d839f066a0cdc0b981750cea15bc292857108ee018c015855104b612ec00883f704ea06c42b684eb0ace1d0c21c816d02ca047402e815c823b0cdc1d8836306220d4435a411987f6047413d40998132049a088c5810a020b3c1fb805904f1026646c8744807f00040b68161007e159404c8404807f00fc131800102da058416785010de616043c186410236047409084090ace01643a28099867622ec317405987e20c7c41d403f800205b40b08017917618a2000c001002d008619d85b88003000409b826300420b3c13a803f09ee147c2b284050f8e0d0c19d80590b0a162c27a81b10f06190408c831b03660ff420f85a1056209b417582ef00920e8202cc263059e1dcc22a85a1083e10741d7831d05620784238826d05de012410a8598807f000409b826300420b3c13a85010b0222740d886750f06190422a80590b420ebc18e82b1080a159c2b786e90a4a09b417582ef009208541a94021800204dc04c803f0132108420b8021002e098c0008135026e0b3c2d485a1056204442d8871d0809044608481ad087e020417781450dae148204cc021002e000409a8137059e1dcc44e858b0a3e159427a84050c8216a42d88109035a020417881df0b5900860008137002e076c167827506ae00842808581113a06c43208455083e10740e481cf073e134c19a85a104420ac410980c10f96071c0f984fb047a0fe201fc4190b81008627b8001026e005c13187e10b41007e1a586910af9005e233800188e6007c16782750de214042c0879503621b443b984550f0201641f9841f083a0e7c091840904f202ac06e856f03920c842708525066a091419b82eb004207c4015808706a611e4251821b03ce005c00080b480430b3c2c08773081215bc292841f0de21e5413a85010362115420e86d100b21e0409180dd07e609e4190824505d60bc4055839f03920cd419b84e111a21f7c0108883012202640f3821b040212fc0ae403d807a00fc178410d80920baa010c021059e09d420685650ade15b428085810a4a13ac0d8877308aa011c1f9841f083a09e412281cf05d6134c26a82210a9a087c1ee83b0808f0b3c0234107884210142b285810ee6175c22982cd08a20e7c0b8856f09c2163c2e681d5017605bc1d182e703a2091424c88670b9d01de41585e5080a15b427581a501d6042408385df02fe17141c183d7074a11ba036c4050ade14942b285810e2610640cb886f055e0f241c687350f99010600585cb00ee179402085df00da172404ec10d07ce00b203bc5170b9201b60a785c4808304dc20485670dd20a9c37c85650b021bc400585cb0b9a10641c2828d008217242eb802d02c201dc1fd811104e210242b386f908320e142b285810b1e17341db87bb08a20b241d184ad072606f42e740418ae211dc2b285810b1e173402b806d00be0184020809d0a8205cc228407788321eec2288125074601dc114853e851b043c0b5816d00de05242b582d5074608a428d425781761bf2104c5c30412002c34e42098ca60a3410486cf0ed618e2104c653051a1a7412b84b5033e1004207830d08860824163419f833e1182146c69d051a1aea17bc56703410a362e18621092206ec17b86cd026e) (q (ReplayFast.packedGroup 6 0x17d414481db0bda1714158808f00a618140d085650ae2159c2b786f100aa11dc374852500ca1f8439982ef05e600241fd82c9008a12b406381730161014e04885f50b4617140348603007e179c01e81370512014c2f585ed084e1c7c0fb83cf0bf623340b0823902fa01c415580390bd2102c39b8093021e15940e183c30de202c2048c5f50112168c01e803f0bce04dc2fa85c50bf60ed419d840b0ade14942b386e90ae211dc0568445054209cc0e1843f007a111415087b1007e179c09b87a7013602441d6808f08fd02b61ba803d0b4617ec1da82ff067600fc2f381370ded029e1ff830b0191026e01f85e7085a1e9c0b685e8813304dc2d1407180a617ac038803c811301a43014055811205d402a4097807a17bc3a383490e6d025601e85f5007e179c09b85fb01220dd404a838b0bdd025602985eb0bf602441ba8095007e179c01e835708c2058404b8099068a17fc39a8259020a06b204cc1370816159437880d0812f00fc2f380570bee0a241da4095807e179c01e81370e0102462638445087e0b0c214884480f301bc14b828c80e30cec1a283c30bfd014e2fa819700a5015602a807105a201e2043c4a102a1005606e83490c1e15ec0f381e3002a0c840e8406d86921014313856680d300f401f85e700d201b415788490ace06842d1406d80d200f403685ff0b8a0af44248567080a0d142fd406d80da1814034803f0bce00f42d185c5026e0af43ec406d807a00fc2f3806d0bee098c02980870102113c10585a3059204dc2244087908e014a036c05305b6082c227848080d3168c01e803f0bce01b40348087054d01a601f85e7007a04dc00583750812159c37480970bfe1cd403483550e8e09cc15e85c480d301a42f68097046200f401f85e7026e0244204856f0a4a159c374857108ee15942c086f10832080c25e82210016164443c82af038611fc1c9808f012a056c19880ad1195024630280910bfe025e1bf85fa812301a42f681af00a60dd41e28109046202441a883c0812300f401f85e7026e014c08484c30816159c3a1809106ba1c342f7409185fe00f401f85e7026e102c2b387430ae211dc2b286f30a02014c08484d507d20fbc1cf83230e1a00fc2f3803d026e17bc0e68259049e1e72034c03f0bce00f403480878dd20bda036c37b0bf501a615c821c807f00fc0cf8068807f01a401f882b0c0900fe01f803d080604bc03685f701760a540eb828480db00f401f85ef077e02ea01fc12d00d200fc03481830c0a05dc2f4842102fe058401e81d5033a17fa035c35107d900fe05d8357007d01a602985f480c70c2c078403d8c0200f42fd85c508be17d402c874d0bdd01663cc84fd0dda1b82024c54f090500f63008413007a17ec300828b0bee17d414785ef093e117a01ec5ff0c020d6c01e404783ee233c22e871e808308ac22e403d8822180201ac601008e00f405b8049089e010401a8058809300f416e804903b21a8c05586b70182030c34c829303ea03f4336404980c61b3401e80b70156010416e85bf00d218d421080490d96178404786b7018604b434c816105621b3439282c905060a1c14a81e903920b8c36283390651012603480490c6901a63b5804680c7011c020888880bb113c0d54059834605dc31a403d808e180437e803c8093053c30040418b7e010424d8181017e04c2023c5bf0083193c0058698807f06040bf849b0f7900f631a8035829a1782015c2bf093a088416b401f829a18d200bc0170bc600042d080410ba9005e2d08057026e10242b286f10efa17242b386e9085a110415087cb0ba900060098001059e007c01a8263002e046c3c18503065e178a00bc2cf006a007c00983eb002e178a010c13708f9005e16784090aca160408080010a02046413a81b10ade14942b3857109521bc420c801f002e05b40b2803f021a00f402382b3054a008413b83fd00b20d940e784d5035d00860938321039e134c25d822106ce0d8c06b815a803f004c00f802b00420adc34d4021803e10242b785250aca160400982cf05de023c01081010b8100860008175059e007c20485650a0219d40b9856f0a4a04340f884ef05de023c175827503621bcc2b3801702ca00fc06c8279059604841fb809104a207f41228021064d00fe167850102321bcc378817302ea0044088831d06420262015c2cf000210242b28501023219d413a81b10ade14942b386e90b0205cc0ba826305620fac01f826d021a0bac02c821506a60ff200fc013000205b40b28161003e0124328802d0c6d007e09b80010236045c00b801302e605d40b2869b059e106415b801f0a3e148429185010b021be4389827f020210ec2028363078e0c740e780970761007e15b8419059e0434175801f0a021604405867504f609fc08081f104ce00442778091063a094420282190dbd007e20c85650aee101421d83d102b2086412884ef0b2207c200bc00102e605d4015801f002e00d4024c2b708320b3c131889d09ee147c035401f8056004c000816502c20b3c32880350562007c363804902361e0c43a850101021ff2024c40907d61cc42b781dd0a8d005e16784090aca140433a82750362005a01ac00102ca10d200bc5670ade16042928017020100ae009802b0bc6176c1a4806d0ba900ae00081650b95005e20c82cf056e1bfc30c87d905d6) (ReplayFast.packedGroup 6 0x4f410b40538bb601042f18043871a0022014c5a1007617842f280a50082178c014803b0bc2179405280410bc60abc0d085670012014c2ed833b0085014e1c685da8083069c02085df0212016c029871f088a0694214807106e5016e02085df07320dcc029c0530082177c08485db00761784220882b034a0a840bf806d013e173a029c0410bbe014c220844507320dca029c03b0bc2171c02d84090ace1d0c2ed819b0e3e01042ef8109087206b40d2843f0a9e01ec215842901460252020c5db0076178400a85c900a610b42d085c7026e10242b387430076178438386e4807701042e5803b0b41010622f85db00ee002402084150b9e1bbc2ef83830baa1ac429586f3086e132c2eb40418bb61bbc2ef8077082a173c1a380150b921794219817d00820fd42eb85d500120e0c03c40778dde177c00a85c90e9a01dc2f1842d08be1c1c04285170bc9021637785df0b9e091c2ed83a5040a175203bc6ef00ee177a038c0850445013e25288af0631012e0a187ca8093070c038404783861cea021c743031101061de804e807b16f402086c7007a177a020c041085a010c069864c8087002c34b40418c66177c0a68008807b056400440398a721f6a009c4050ace1ba43fa400180260244220803d0b4e0a74048843f007216fc2dc80010112170c0728092807b083c04881790fa1004e009809101a5004e00980390b7d004e2dc85a701222334108843f06da022404b85c2800316e4048843f08820a7401c80010b7a129c2d380490b86115c1ef8040800316fc02185a5001a0f1424b85c30002004c0eb846c8073010c2098411007216f401e85b88073024421f800d07c60d641ef8039034a06b4395807b028a0b84258403d80861694048843f06ea00341e2804705f6170c2d3816d011900e622088cd0555004e0ed82a30b5200f401c8012807b0a8c2d480910112169c38a830b0d09004e1a2800d0b4a004c0cb858d0b561f1c17f83a50aca15b4379858109d614b41d3804b039a00f426c84d5095e0ddc1ea83d7049a03ea044c00900861694006858d0b5616cc04480490b7902260b68383068a022420281c10e91012609d84470086003408481ad00920692048c009085a026c2d3408d88be104419c846b06be091c2d6408987060d1420285650ada1604275816f02e21e1417380f7052101ce15185a8808701cc2e180430b8620ac29d85a880e700e42df86ef0b7a0034208845f06be16e41d285ad048e16cc1028383001100e6006858d0b5602342d485b3015a16f402985a7011201cc20285650ace16043a180910b8605bc0b885b908de05840bf8785007208bc0fd4091811a20ac2d44089811a16a403480ad0b7a00343e3856d09d615942c08713067e02342d480530b4e16342d5842102de05c41d287fb0096168c044842501220f6c1c480f70ab902b62dc808d0b5216cc00681090b420ac441581a502fe027c03685ac813f067403e408d8546170c004804301a9003604f87a70b86023400685bd087e11042dc82a1075216cc1b585bf08ae0b6c2da87b91162159a052c46908c1027e15185a9013e0b143b885a1087e00240a28750813f1dfc2d38009013705342d0407985fe01e2046c5b90012104c2d9828b0b6a0a3c2d6800d011a16f204cc259069e0412006c00d07520e5c1628771087d01e635880790a55025e2138400812b225416285e2812310941ea4089860a033a027c05d009e116a03cc1cb0a021bcc43b8166809f0b7c24d4041853607dc213882b0e3e08ac14f8239030a028402780bd08020aac19584b88047171c02d85e0802b17342ed80150bc201042f1837f083601e420a84cb08be173c2eb82ff0672072c2ea81f903761ac4131852b09ba0ee411a855f0de60904154811f014a008a03cc0150082178c2f080778bb6175407c874d0b9d01062f085db08be09f4020871f088a10fc2f2841106e60e941af82c50012173c1c188d68083168422f85db06ea010420a84cb033e173c2eb85c700ae0ee2020c37508be176c1e2804103ee179420883a506be235c2e7407185fe06ec0e0833c802b0054037c5e3029e002200ac5db00e2171c02d84090aca16041e280150bca109c0fb871f119a0a6c03781a504721174050406f8936024c155809e80b704dc2d04015802a01c42e380170bae05b408785cd0b1e1f740a4839f0b4204dc20485650ace15b437884eb024602ac24c85cf0baa01dc1ba844500de016a03bc4090ace1d0c3d1406f85f2055a02dc13702d61ba4037816f02da10841a281ad01d600241c183dd0482092c02d807902a20a642ea848d0226119200ac0710b8e168400b85d702da108408785cd0b1e04dc0d083ad0aca15c42b3856f0de2160402a874309c2048c037814901560e7c1d184990b9e00540dd81bf037209a2038c3451056067c2f28077068a05840bf8039020d01a6415820880a705dc45d404b859a218a01fc0f70f0d00062e180010b6900f61d281cd09b2135401e877b07ae012c12181ff02ea0b9201ec37907121b0c43181ae8013002401f85e7013200f2004c5c5001200fc2f3803d0bda16442fa80690c06168c0298095012e0712004c5f500120222029c03f0bce17d404a8263028e1712004c0090bee00fc2f3803d0b4617d404a8137000218140fb82a108461712004c03f0bce00f404885a3026e))) (q (q (ReplayFast.packedGroup 6 0xc00c8027829a005200cc635002f021c01640058006030c0058017000a017401e4005802a00043d3843f00d20dd408481a50126023405e87bf0e0204dc002860a802f1e9c00580bb00060054034800b01861bbc084827d034a024c04680bd0f7e016433640038016030c00a8043000618f400b85a910a609f200bc00b0086000c00a8009002e01dc01e807906a21e9c04c809f00fe040c01583e9044a0984271802f096a0a743bf8192802f010c0618015000618f4005800580b209f2001c043002a002400580c3000609f406385a9000a0d14056805f0562031c24a80270c8a0b24256400580ba031a001c043015a005400485a90006017c03b803d00f21e9c04c8017013e058403f82c9006e022c04a80e70c12188c24c810f0c8a20dc13e400380860054004807704fa00f402180c3002a076c0058003016e1e9c0188037018a01ba001c5a90562031c19d808f015a18ec2c9860900da02cc20587370aca15c42b3856f0ada07040e186f308ee1ba42928065010609bc3fa83fb0032001411080af0005006623d851900320b6402282ec80bf12d4036405d868a1eaa00ec237003901060e08484803702e4061400b8016118400580a10125002e00d827d0012002c0aa800c805701e4035401b802a00ac2f581590ca21e9c028801b00ba02d404d80e9008210f425b84b4808317ac00a81590ca21e9c00d80b50586123a00dc0c30bd600ac00a827d02b219443d3801b087a031425a401b8c8a014401e87a7054201043e584f70a02006c04f83710801006e15080b704c6031c1a283830592025c17a886d006e072425a82ff093e214431e81b7003500c6044812c805709f40188051007a00ac00a4031818617ac056806d018e09f4328838d002a0af4058402b818616a40638345015a01b4304840b0ace1ba42f5857108ee020c2b2850100a21e9c065863d019a191402b826309121e7402f82c900560a840408361087a032401840cd8512017414140cb818e032c32887a7060d032e1c6838a81730d1401e40b7816e02e2064c2530735003600685c0818f02b432740c38012176c1ca864901861ae40d3814d0c5d03162078400810b021423740c3817e0022050c0a1109d02fe0ac80148177110421f88cd08b902e6045812a804f023c013409980f2026205ac05d013d02c646484088127024c046803680db01b42d485a5026a16fa03bc1590ca101d619d87a880e301dc03a8210809f00ec03c87a7013e02d414e8440807702c4215843f007602ec08481ad034a01ec1a780b907da07ac038804e81730ecc19687bf006d013e12e83e50ea600da01dc03b017602e405f804f006d02fe084887f00f606b201dc0b10856110414e843f01760d3c02886ef066a0f8401d84ad052502c605d8313042209541cc80b0817702d42158109087e06b40d287b700f605141b48071015102d6071821107321e94058c35109d102b613e845f0e9a02b431e8009027219241c181bb0d62127c29986450df6132c13980f9054222a432840ad8c7a0024209864902720e0c358852b0a5e1bcc2ac8437106a1fba055c1c903a61b4c32240a9888e0652052c44706dd027e22b82088137116c104409988b2082204bc2df041102560c582088127061c104408d830a0822045c18f041102260c88208810f05f410440858306082203cc381041101de218820880eb10bc1044003800602a2015c8130055013e085804e802f042c00b407186a2121a037c10b094901b6099806c800f001c13e406380c61942036c609029604dc327406380a200f2030c0870169006e00d807480bb0b6c104405b826e0684062856480a30144029c2c3109501461898340809b0c041be8310808700240a9801480830b0c16287f08077089c0f74029838206d2011c3a5040900760638060802b00542ea401786ba03d200ac5a10046172400a8029007617840058137003a172a00ac009002a178c00b85e502aa172c00a85e3029e145c2e44017802a178c01d85e1002e10242b386f9070e1d0c2c78419070a10ec15485db068a0c5c18881c30369007612b85c6802f014c01485df06a200542f1803b0bc2042400b85e507020f04174822507da0dd42e4801d083608e412f825d10de1e342e74017802e1682011c01500dd005e03685c70076178400a85e3083204dc00b8579002a178c02185da802f177c03685c70076178400a85e3034215942c0810900520d4402083ed004609642e480170b9d010620c839f076611440b0805c80470fb412f817b10fd005e01d85e1002a178c0d085670df21d0c2b285810de204dc00b80290832177c1a885cd0116043c0a4816b05fa157c2ed82650376066430783aa803b01441dd84311129005602080150052172c21680630d09005601d806d004600a429485cb002a177c2e4805b0bca01b42e3803b0bc210242b286f1119602ac1a88109019606b40d2804d003a01ec051809880db00a425a40158b9214a400a85ca80b700a4213805b002a177a02dc0e503ee10fc466829d07b100a601480538b96010600585a0805300ec2f080530b4200a42e381370e02176a014c0410b9205dc01d85e100521bf42ed80ab0676101443f85651136177a020c03b0bc2014c02085e3005210642c785db06760bfc20285650ace16043a186f90d620c3c21d8199038609ac154855f0466) (ReplayFast.packedGroup 5 0x2ac00b86450042015c02d801185a611343e0817307ae03dc0084017801e00141e2801b080e002e2b387430aca16040028003001e0f1400d80c307060c440f682fd002d00060008005001e030c1c1800b0c2201d425a400b802a003c00283c50036030c1c184050ace1d0c37487e107ee0c42000c005001e0f1400d80c3004e007c0058595000a003c061838300ea0014001800f078a006c06183830002068409b85650ae2159c2b686f10b0201543a184eb062200fc17e83030e2a18a4465816f00c1002e0078005078a006c202857108ee002c2c681370fd9007e00180070b26002c13e401d800a0f14007801b02be030a00bc2890319004e007800500ba030a005c00f018600141c183c50036000c20285670e8603b4009856d09d600fc00585650b0207b43fb822f10120094198400f817e030c002801d000605a4063800f08be132c13e8017093e007c3524017800605a406380170cde007e00f8014801f007400b827d0046003c20888010c15008e002801d048e117c06180050706008c001400f803a000c0b480c7002e19bc32a866308be003c0d38634803b00740ac85e0803b1b2c0018169018e007c2f040178e9a005a007c0c3000a000c0b68039001e007200bc01702b2000c365801702d2031c00fc1a7003d0076061800506720bfc087800308420e0c3ee8039041a16142c480af07fa137c024401986ae0a240e98333018207d200bc74d0bc1001605f803d000a000c0038063013a014439e8014800b00f413e801502b2030c00280150006006423a8017003a04dc015803b0cde01f430f402b800a006400180c3002a023c158804b08ea005c201833b080a15bc292820705de0b24015829503ae0a04332402b847a000c1ae81090e520fbc0d2836b01d2029200cc01502b2005c00280c30b820244027843f06ea01d200bc01500320014201801700be007604780da802f000c04780050562030c23a840305fe0cec20285650ae2159c2b786f308ee1ba43a1800b0a4a1ccc17781c3002e01b402686c30f2604ba00cc0730005001601e800502b21bbc2f04005800600140b481630dde00d408481ad034a069c03d80a9005e028a00bc08f056211fa005c2ad071e0102001c0030011001636586ef0d8d000e061801d005600f400c801b002a000c002800b02b202142e080170c3d00ae001800500f20d4408483e9044a0e74038830b0801009e2e080178d36197409b81a10aca15c42b3856d0de211dc374874309d6005a00ec00500061e9c02780a70801005e1c1803f07160c440238303002e03bc06e80df0da9005e070801c800b000c002801502b2009c00b86368033)) (q (ReplayFast.packedGroup 3 0xf1400d80c3070600343dc80130aca15b41ab850109d6002c35280570042004400f401584fa001c0008053000a003c1e2801b01860e0c050846102f6058400681370f7215942b386f10dd21d0c3ca8013002e189425980150422019c1888047042606d200bc005078a029c2308161001e04dc00180c30f72159437887950ace1d0c37480a102f6006c1c183570032005c00fc1370252072402d40178c56005444380670622011c01440078006001c00b8609001e001406187b90ace1d0c25a8005064a030a00bc27d0186003c0028003078a006c201811500da101c2b684eb0aca1404000800d000e18f41c1801306ae) (ReplayFast.packedGroup 1 0x480bf0002007413e40018006001c000866f0c3e004c0194001800e000c000819f0b8e069c0a686068007005434d80150cde00040018005001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226074 : (runProg 6 (evenMask 217) (s2226074,get4 s2226074 0) p2226074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h73 h82 h84 h90 h92 h122 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u18 := (R u82 Z864 82)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u75 := (R u74 (R u73 (R u65 Z415 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z418 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z422 65) 73) 74)
  have u10 := (R u74 Z440 74)
  have u76 := (R u90 (R u74 (R u73 Z469 73) 74) 90)
  have u78 := (R u90 (R u74 (R u73 Z472 73) 74) 90)
  have u106 := (R u90 (R u74 (R u73 Z476 73) 74) 90)
  have good : Claims4 f s2226074 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u37 Z1880 37),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123),(R Z4014 u86 86)⟩,⟨Z758,(R (R Z2217 u105 105) u123 123),Z3372,Z4123⟩,⟨(R u84 Z1213 84),(R u57 Z2493 57),Z3716,(R u84 Z1213 84)⟩,⟨Z1585,Z2765,Z3880,Z1585⟩⟩,⟨⟨(R u7 Z304 7),(R u101 Z1932 101),(R u57 Z3118 57),Z4049⟩,⟨Z804,Z2329,Z3501,Z4143⟩,⟨Z1358,Z2613,Z3759,Z1358⟩,⟨(R Z1631 u64 64),Z2807,(R (R Z3939 u76 76) u78 78),(R Z1631 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z2023,(R (R (R Z3207 u94 94) u122 122) u128 128),Z4069⟩,⟨(R u84 (R u82 Z999 82) 84),Z2354,Z3613,Z4160⟩,⟨(R (R Z1495 u89 89) u94 94),Z2653,Z3801,(R (R Z1495 u89 89) u94 94)⟩,⟨Z1729,Z2856,(R Z3958 u76 76),Z1729⟩⟩,⟨⟨(R (R Z570 u10 10) u44 44),Z2059,Z3318,Z4104⟩,⟨(R u71 Z1158 71),Z2420,Z3658,(R u71 Z1158 71)⟩,⟨Z1553,Z2700,Z3835,Z1553⟩,⟨Z1831,Z2888,(R Z3977 u78 78),Z1831⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1892 101),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4035⟩,⟨Z765,Z2254,Z3386,Z4127⟩,⟨(R u84 Z1226 84),Z2511,Z3722,(R u84 Z1226 84)⟩,⟨Z1592,Z2769,Z3884,Z1592⟩⟩,⟨⟨(R u7 Z316 7),(R u101 Z1937 101),(R u121 Z3136 121),(R Z4056 u106 106)⟩,⟨(R Z833 u18 18),Z2335,Z3534,(R Z4147 u114 114)⟩,⟨(R Z1366 u59 59),(R Z2619 u59 59),Z3767,(R Z1366 u59 59)⟩,⟨(R (R Z1656 u94 94) u128 128),Z2815,(R Z3945 u76 76),(R (R Z1656 u94 94) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z2029,Z3225,(R Z4073 u114 114)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2382,Z3617,Z4164⟩,⟨(R u30 Z1503 30),Z2661,Z3816,(R u30 Z1503 30)⟩,⟨Z1765,Z2862,(R Z3964 u78 78),Z1765⟩⟩,⟨⟨(R u30 Z655 30),(R Z2086 u9 9),Z3324,(R Z4108 u114 114)⟩,⟨(R u71 Z1175 71),Z2439,Z3666,(R u71 Z1175 71)⟩,⟨Z1563,Z2722,Z3860,Z1563⟩,⟨Z1849,(R Z2907 u128 128),(R Z4001 u86 86),Z1849⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z4041 u106 106)⟩,⟨Z773,(R (R Z2271 u76 76) u106 106),Z3432,Z4131⟩,⟨(R u57 Z1250 57),(R (R Z2563 u18 18) u58 58),Z3742,(R u57 Z1250 57)⟩,⟨Z1598,Z2774,(R Z3901 u86 86),Z1598⟩⟩,⟨⟨(R u71 Z330 71),(R u37 (R u7 Z1973 7) 37),(R u121 Z3143 121),Z4060⟩,⟨Z935,Z2342,Z3572,Z4152⟩,⟨(R (R (R Z1392 u75 75) u92 92) u123 123),(R Z2642 u123 123),Z3780,(R (R (R Z1392 u75 75) u92 92) u123 123)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2829,(R Z3950 u76 76),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 Z369 71),Z2034,(R (R Z3233 u59 59) u64 64),Z4077⟩,⟨(R Z1044 u5 5),Z2392,Z3632,(R Z1044 u5 5)⟩,⟨(R u30 Z1510 30),(R u84 Z2680 84),Z3824,(R u30 Z1510 30)⟩,⟨Z1791,Z2871,(R Z3969 u78 78),Z1791⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3333,Z4113⟩,⟨Z1191,(R (R Z2460 u44 44) u64 64),Z3690,Z1191⟩,⟨Z1569,(R u101 Z2738 101),Z3864,Z1569⟩,⟨Z1866,(R u57 Z2923 57),(R Z4006 u86 86),Z1866⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u37 Z1908 37),(R u57 Z3106 57),Z4045⟩,⟨Z778,(R u37 Z2287 37),Z3439,(R Z4137 u106 106)⟩,⟨Z1344,Z2594,Z3752,Z1344⟩,⟨(R u30 Z1607 30),Z2793,(R Z3927 u114 114),(R u30 Z1607 30)⟩⟩,⟨⟨Z334,(R u101 (R u71 Z1999 71) 101),Z3158,Z4064⟩,⟨(R u84 Z950 84),Z2346,Z3579,(R Z4156 u114 114)⟩,⟨Z1413,Z2648,Z3787,Z1413⟩,⟨Z1724,Z2841,(R (R Z3954 u76 76) u114 114),Z1724⟩⟩,⟨⟨Z512,Z2054,(R (R Z3259 u123 123) u128 128),Z4089⟩,⟨(R u7 Z1137 7),Z2408,Z3651,(R u7 Z1137 7)⟩,⟨(R u30 Z1520 30),Z2690,Z3828,(R u30 Z1520 30)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z2883 u64 64),(R Z3973 u78 78),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨Z728,(R (R Z2191 u44 44) u59 59),Z3351,Z4117⟩,⟨Z1202,Z2474,Z3708,Z1202⟩,⟨Z1581,Z2757,Z3874,Z1581⟩,⟨Z1870,(R u57 Z2927 57),(R Z4010 u86 86),Z1870⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u37 (R Z1888 u5 5) 37),Z3052,(R Z4015 u86 86)⟩,⟨Z759,(R (R (R Z2219 u75 75) u105 105) u123 123),Z3382,Z4124⟩,⟨(R u84 Z1215 84),(R u57 Z2497 57),Z3718,(R u84 Z1215 84)⟩,⟨Z1586,Z2766,Z3881,Z1586⟩⟩,⟨⟨(R u7 Z306 7),(R u101 Z1933 101),(R u57 Z3123 57),Z4050⟩,⟨(R (R Z806 u76 76) u78 78),Z2330,Z3505,Z4144⟩,⟨(R Z1363 u59 59),(R Z2615 u59 59),Z3760,(R Z1363 u59 59)⟩,⟨(R (R Z1653 u92 92) u94 94),Z2808,(R (R Z3941 u76 76) u86 86),(R (R Z1653 u92 92) u94 94)⟩⟩,⟨⟨(R u7 Z340 7),Z2025,(R (R Z3209 u94 94) u122 122),(R Z4070 u106 106)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2358,Z3614,Z4161⟩,⟨(R (R (R Z1496 u77 77) u89 89) u94 94),Z2655,Z3805,(R (R (R Z1496 u77 77) u89 89) u94 94)⟩,⟨Z1732,Z2858,(R Z3959 u76 76),Z1732⟩⟩,⟨⟨(R Z571 u44 44),(R u57 Z2067 57),Z3319,(R Z4105 u106 106)⟩,⟨(R u71 Z1163 71),Z2432,Z3661,(R u71 Z1163 71)⟩,⟨Z1557,(R u37 Z2703 37),Z3854,Z1557⟩,⟨(R Z1839 u44 44),Z2898,(R Z3978 u78 78),(R Z1839 u44 44)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u101 Z1895 101),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4038⟩,⟨Z768,Z2255,Z3388,Z4128⟩,⟨(R u84 Z1227 84),(R u121 Z2525 121),Z3724,(R u84 Z1227 84)⟩,⟨Z1594,Z2770,Z3885,Z1594⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1939 101),(R u121 Z3137 121),Z4057⟩,⟨Z917,Z2336,Z3545,Z4149⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z2633,Z3775,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨(R (R Z1657 u92 92) u128 128),Z2817,(R Z3946 u76 76),(R (R Z1657 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z2030,Z3226,Z4074⟩,⟨(R (R u84 Z1021 84) u92 92),Z2383,Z3618,Z4165⟩,⟨(R u30 Z1504 30),Z2664,Z3820,(R u30 Z1504 30)⟩,⟨Z1773,Z2865,(R Z3965 u78 78),Z1773⟩⟩,⟨⟨(R u30 Z668 30),Z2122,Z3327,Z4110⟩,⟨Z1182,(R (R Z2456 u44 44) u64 64),Z3668,Z1182⟩,⟨Z1565,(R u101 Z2729 101),Z3861,Z1565⟩,⟨Z1851,(R Z2909 u128 128),(R Z4002 u86 86),Z1851⟩⟩⟩,⟨⟨⟨Z141,Z1905,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4042⟩,⟨Z775,(R (R Z2272 u76 76) u106 106),Z3433,(R Z4133 u106 106)⟩,⟨(R u57 Z1253 57),(R (R Z2565 u18 18) u58 58),Z3743,(R u57 Z1253 57)⟩,⟨Z1600,Z2776,Z3909,Z1600⟩⟩,⟨⟨(R u71 Z331 71),(R u37 (R u7 Z1974 7) 37),(R u121 Z3144 121),Z4061⟩,⟨(R Z938 u20 20),Z2343,Z3575,(R Z4153 u114 114)⟩,⟨Z1400,(R Z2644 u123 123),Z3782,Z1400⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2833,(R (R Z3951 u76 76) u106 106),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u71 Z370 71),Z2048,(R (R Z3234 u59 59) u64 64),Z4078⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2401,Z3644,(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R u30 Z1514 30),Z2681,Z3825,(R u30 Z1514 30)⟩,⟨Z1799,Z2875,(R Z3970 u78 78),Z1799⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3335,(R Z4114 u106 106)⟩,⟨Z1196,(R (R Z2461 u44 44) u64 64),Z3696,Z1196⟩,⟨Z1571,(R u101 Z2745 101),Z3866,Z1571⟩,⟨Z1867,(R u57 Z2924 57),(R Z4007 u86 86),Z1867⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R u37 Z1910 37),(R u57 Z3112 57),Z4046⟩,⟨Z779,Z2299,Z3467,(R Z4138 u106 106)⟩,⟨Z1347,Z2597,Z3754,Z1347⟩,⟨(R u30 Z1608 30),(R (R Z2802 u86 86) u114 114),Z3933,(R u30 Z1608 30)⟩⟩,⟨⟨(R u7 Z335 7),(R u101 (R u71 Z2000 71) 101),(R (R Z3179 u58 58) u64 64),Z4065⟩,⟨(R u84 Z952 84),Z2347,Z3599,(R Z4157 u114 114)⟩,⟨Z1447,Z2649,Z3789,Z1447⟩,⟨Z1726,Z2843,(R Z3955 u76 76),Z1726⟩⟩,⟨⟨(R Z519 u9 9),Z2055,(R (R Z3260 u123 123) u128 128),(R Z4091 u114 114)⟩,⟨(R u7 Z1139 7),Z2414,Z3652,(R u7 Z1139 7)⟩,⟨(R u30 (R Z1521 u26 26) 30),(R u84 Z2691 84),Z3829,(R u30 (R Z1521 u26 26) 30)⟩,⟨Z1818,(R Z2884 u64 64),(R (R Z3974 u78 78) u114 114),Z1818⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z2193 u44 44) u59 59),Z3352,Z4118⟩,⟨(R Z1203 u20 20),(R Z2485 u128 128),Z3710,(R Z1203 u20 20)⟩,⟨Z1582,Z2758,Z3875,Z1582⟩,⟨(R u37 Z1873 37),(R u57 Z2928 57),(R (R Z4011 u86 86) u114 114),(R u37 Z1873 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R u101 Z1889 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z4016 u86 86)⟩,⟨Z762,(R (R (R Z2220 u75 75) u105 105) u123 123),Z3384,Z4125⟩,⟨Z1217,(R u57 Z2499 57),Z3719,Z1217⟩,⟨Z1588,Z2767,Z3882,Z1588⟩⟩,⟨⟨(R u7 Z314 7),(R u101 Z1934 101),(R u57 Z3124 57),Z4053⟩,⟨(R u1 Z825 1),Z2332,Z3524,Z4145⟩,⟨(R Z1364 u59 59),(R Z2616 u59 59),Z3762,(R Z1364 u59 59)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z2811,(R Z3943 u76 76),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z2026,(R (R (R Z3210 u94 94) u122 122) u128 128),Z4071⟩,⟨(R u84 Z1002 84),Z2369,Z3615,Z4162⟩,⟨(R (R (R Z1498 u77 77) u89 89) u94 94),Z2658,Z3810,(R (R (R Z1498 u77 77) u89 89) u94 94)⟩,⟨Z1735,Z2859,(R (R Z3961 u78 78) u86 86),Z1735⟩⟩,⟨⟨(R (R Z572 u10 10) u44 44),(R u57 Z2070 57),Z3321,Z4106⟩,⟨(R u71 Z1169 71),Z2435,Z3663,(R u71 Z1169 71)⟩,⟨Z1560,(R u37 Z2712 37),Z3858,Z1560⟩,⟨(R Z1840 u44 44),Z2901,(R Z3979 u78 78),(R Z1840 u44 44)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 Z1896 101),(R (R (R Z3078 u44 44) u58 58) u64 64),Z4039⟩,⟨Z770,Z2257,Z3390,Z4129⟩,⟨Z1228,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3733,Z1228⟩,⟨Z1595,Z2771,(R Z3895 u76 76),Z1595⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u7 Z1962 7) 37),(R u121 Z3138 121),Z4058⟩,⟨Z928,Z2340,Z3550,Z4150⟩,⟨(R (R (R (R Z1390 u75 75) u89 89) u92 92) u123 123),Z2639,Z3776,(R (R (R (R Z1390 u75 75) u89 89) u92 92) u123 123)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z2821,(R Z3948 u76 76),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z2031,Z3231,Z4075⟩,⟨Z1023,Z2385,Z3619,Z4166⟩,⟨(R u30 Z1508 30),(R Z2670 u20 20),Z3821,(R u30 Z1508 30)⟩,⟨Z1787,Z2866,(R Z3966 u78 78),Z1787⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z2138 u44 44) u58 58),Z3328,Z4111⟩,⟨Z1184,(R Z2457 u44 44),Z3670,Z1184⟩,⟨Z1566,(R u101 Z2732 101),Z3862,Z1566⟩,⟨Z1852,(R Z2910 u128 128),(R Z4003 u86 86),Z1852⟩⟩⟩,⟨⟨⟨Z159,(R u37 Z1906 37),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4043⟩,⟨Z776,(R (R Z2275 u76 76) u106 106),Z3434,(R Z4135 u106 106)⟩,⟨Z1341,(R (R Z2566 u18 18) u58 58),Z3746,Z1341⟩,⟨Z1605,Z2777,(R Z3921 u106 106),Z1605⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u71 Z1988 71) 101),(R u121 Z3149 121),Z4062⟩,⟨(R Z940 u20 20),Z2344,Z3577,(R Z4154 u114 114)⟩,⟨Z1401,(R Z2645 u123 123),Z3784,Z1401⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2837,(R Z3952 u76 76),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z499,Z2049,(R (R Z3236 u59 59) u64 64),Z4079⟩,⟨(R u30 Z1091 30),Z2404,Z3645,(R u30 Z1091 30)⟩,⟨(R u30 Z1515 30),(R u84 Z2682 84),Z3826,(R u30 Z1515 30)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z2880 u64 64),(R (R Z3971 u78 78) u106 106),(R (R Z1813 u67 67) u97 97)⟩⟩,⟨⟨(R u7 Z722 7),Z2170,Z3337,(R Z4115 u106 106)⟩,⟨Z1197,Z2462,Z3703,Z1197⟩,⟨Z1572,Z2753,Z3868,Z1572⟩,⟨Z1868,(R u57 Z2925 57),(R (R Z4008 u86 86) u106 106),Z1868⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R u37 Z1911 37),(R u57 Z3116 57),Z4047⟩,⟨Z782,(R u101 Z2304 101),Z3469,(R Z4139 u106 106)⟩,⟨Z1353,Z2600,Z3756,Z1353⟩,⟨(R u30 Z1620 30),(R (R Z2804 u86 86) u114 114),Z3935,(R u30 Z1620 30)⟩⟩,⟨⟨(R u7 Z336 7),Z2011,(R (R Z3205 u122 122) u128 128),Z4067⟩,⟨(R (R Z969 u67 67) u81 81),Z2348,Z3603,Z4158⟩,⟨(R u30 Z1448 30),Z2650,Z3791,(R u30 Z1448 30)⟩,⟨Z1727,Z2850,(R Z3956 u76 76),Z1727⟩⟩,⟨⟨Z563,Z2056,(R (R Z3262 u123 123) u128 128),Z4099⟩,⟨(R u7 Z1148 7),Z2415,Z3653,(R u7 Z1148 7)⟩,⟨(R u30 (R Z1523 u26 26) 30),(R u84 Z2692 84),Z3830,(R u30 (R Z1523 u26 26) 30)⟩,⟨Z1819,(R Z2885 u64 64),(R Z3975 u78 78),Z1819⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z2194 u44 44) u59 59),Z3353,(R Z4120 u114 114)⟩,⟨(R Z1205 u20 20),Z2488,Z3712,(R Z1205 u20 20)⟩,⟨Z1583,Z2760,Z3876,Z1583⟩,⟨(R u37 Z1876 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4012 u86 86),(R u37 Z1876 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u101 Z1891 101),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4034⟩,⟨Z764,(R (R (R Z2222 u75 75) u105 105) u123 123),Z3385,Z4126⟩,⟨(R u84 Z1225 84),(R u57 Z2503 57),Z3721,(R u84 Z1225 84)⟩,⟨Z1589,Z2768,Z3883,Z1589⟩⟩,⟨⟨(R u7 Z315 7),(R u101 Z1936 101),(R u121 Z3132 121),Z4055⟩,⟨(R u1 Z830 1),Z2333,Z3528,Z4146⟩,⟨(R Z1365 u59 59),(R Z2618 u59 59),Z3763,(R Z1365 u59 59)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z2813,(R Z3944 u76 76),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z2028,Z3211,Z4072⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2377 u78 78) u106 106),Z3616,Z4163⟩,⟨(R u30 Z1502 30),Z2659,Z3811,(R u30 Z1502 30)⟩,⟨(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),Z2860,(R Z3963 u78 78),(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114)⟩⟩,⟨⟨Z609,(R u57 Z2076 57),Z3322,Z4107⟩,⟨(R u71 Z1172 71),Z2437,Z3665,(R u71 Z1172 71)⟩,⟨Z1562,(R u37 Z2716 37),Z3859,Z1562⟩,⟨(R Z1844 u44 44),(R Z2906 u128 128),(R Z4000 u86 86),(R Z1844 u44 44)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 Z1901 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4040⟩,⟨Z771,Z2266,Z3425,Z4130⟩,⟨(R u57 Z1248 57),(R Z2562 u58 58),Z3735,(R u57 Z1248 57)⟩,⟨Z1597,Z2772,(R Z3897 u78 78),Z1597⟩⟩,⟨⟨(R u71 Z321 71),(R u37 (R u7 Z1971 7) 37),(R u121 Z3142 121),(R Z4059 u114 114)⟩,⟨Z932,Z2341,Z3551,Z4151⟩,⟨(R (R (R (R Z1391 u75 75) u89 89) u92 92) u123 123),(R Z2641 u123 123),Z3778,(R (R (R (R Z1391 u75 75) u89 89) u92 92) u123 123)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2824,(R Z3949 u76 76),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u71 Z368 71),Z2033,(R (R Z3232 u59 59) u64 64),Z4076⟩,⟨Z1032,Z2388,Z3620,Z4167⟩,⟨(R u30 Z1509 30),Z2679,Z3823,(R u30 Z1509 30)⟩,⟨Z1788,Z2869,(R Z3968 u78 78),Z1788⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3331,Z4112⟩,⟨Z1186,(R (R Z2458 u44 44) u64 64),Z3689,Z1186⟩,⟨Z1568,(R u101 Z2736 101),Z3863,Z1568⟩,⟨Z1865,(R Z2911 u128 128),(R Z4005 u86 86),Z1865⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u37 Z1907 37),Z3105,(R Z4044 u114 114)⟩,⟨Z777,(R u37 Z2278 37),Z3437,(R Z4136 u106 106)⟩,⟨Z1342,(R (R Z2567 u18 18) u58 58),Z3750,Z1342⟩,⟨Z1606,Z2781,Z3925,Z1606⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u101 (R u71 Z1997 71) 101),(R u121 Z3150 121),Z4063⟩,⟨(R u84 Z948 84),Z2345,Z3578,(R Z4155 u114 114)⟩,⟨Z1404,Z2647,Z3786,Z1404⟩,⟨Z1712,Z2839,(R Z3953 u76 76),Z1712⟩⟩,⟨⟨Z503,Z2050,(R (R Z3258 u123 123) u128 128),Z4087⟩,⟨(R Z1099 u18 18),Z2406,Z3649,(R Z1099 u18 18)⟩,⟨(R u30 Z1516 30),(R u84 Z2683 84),Z3827,(R u30 Z1516 30)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z2881 u64 64),(R Z3972 u78 78),(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨(R u7 Z723 7),Z2185,Z3339,Z4116⟩,⟨Z1198,Z2463,Z3707,Z1198⟩,⟨Z1580,Z2754,Z3873,Z1580⟩,⟨Z1869,(R u57 Z2926 57),(R Z4009 u86 86),Z1869⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R u37 Z1913 37),(R u57 Z3117 57),Z4048⟩,⟨Z794,(R u101 Z2310 101),Z3483,(R Z4141 u114 114)⟩,⟨Z1355,Z2606,Z3758,Z1355⟩,⟨Z1623,Z2806,Z3937,Z1623⟩⟩,⟨⟨(R u7 Z338 7),Z2022,(R (R (R Z3206 u94 94) u122 122) u128 128),Z4068⟩,⟨(R u84 (R u82 Z997 82) 84),Z2353,Z3604,Z4159⟩,⟨(R (R (R Z1494 u77 77) u89 89) u94 94),Z2652,Z3795,(R (R (R Z1494 u77 77) u89 89) u94 94)⟩,⟨Z1728,Z2855,(R Z3957 u76 76),Z1728⟩⟩,⟨⟨(R (R Z569 u10 10) u44 44),Z2057,(R Z3263 u123 123),Z4103⟩,⟨(R u7 Z1149 7),Z2418,Z3656,(R u7 Z1149 7)⟩,⟨(R u30 (R Z1525 u26 26) 30),(R u84 Z2693 84),Z3833,(R u30 (R Z1525 u26 26) 30)⟩,⟨Z1824,Z2886,(R Z3976 u78 78),Z1824⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z2195 u44 44) u59 59),Z3359,(R Z4121 u114 114)⟩,⟨(R Z1207 u20 20),(R u57 Z2490 57),Z3713,(R Z1207 u20 20)⟩,⟨Z1584,Z2764,Z3877,Z1584⟩,⟨(R u37 Z1879 37),(R u121 Z2939 121),(R Z4013 u86 86),(R u37 Z1879 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226074 ok2226074)
