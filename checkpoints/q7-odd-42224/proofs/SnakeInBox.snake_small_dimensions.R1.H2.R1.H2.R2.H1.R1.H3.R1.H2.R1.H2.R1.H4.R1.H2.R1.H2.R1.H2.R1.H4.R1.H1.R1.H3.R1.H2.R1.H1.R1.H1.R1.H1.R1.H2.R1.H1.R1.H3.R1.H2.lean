import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123158187999296) (lf 155653) (lf 155653)) (lf 59926672416811) (lf 123709622493337) (lf 3195179)) (node (lf 3288473609) (lf 169328347742228) (lf 1585320401457250336) (lf 3342687)) (node (lf 10404368998033204142098) (lf 9371810785588751483038) (lf 69826438324327) (lf 14228185172)) (node (lf 2617548835) (lf 7315496973) (lf 1144052860462039232) (lf 139649252048936))) (node (node (node (lf 188423) (lf 117661166649416) (lf 188423) (lf 188423)) (lf 3288719399) (lf 1810525) (lf 3359035)) (node (lf 15944596496403) (lf 12148088985) (lf 65428391780423) (lf 3424615)) (node (lf 6936696433977169445004) (lf 5704851525) (lf 1007735) (lf 102264782405656)) (node (lf 29139809902597) (lf 62128917192781) (lf 3449251) (lf 12215287860))) (node (node (node (lf 110511187435657) (lf 2064591) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622125) (lf 123709890928797) (lf 3162439)) (node (lf 117110136348821) (lf 104466222637210) (lf 1925227) (lf 3539313)) (node (lf 10805829783) (lf 1646665) (lf 8255266875) (lf 98966515908636)) (node (lf 127005875314855) (lf 51132995510293) (lf 3326223) (lf 12886392896))) (node (node (node (lf 385055) (lf 126458870415456) (lf 385055) (lf 385055)) (lf 97318390276241) (lf 69825364451415) (lf 3375445)) (node (lf 18143619768329) (lf 139100905906333) (lf 7315497005) (lf 10201653272)) (node (lf 53328528777241) (lf 12175328519692063703106) (lf 17114833137) (lf 94569274638376)) (node (lf 32438613270563) (lf 12618104422856248573974) (lf 3326235) (lf 12482895930)))) (node (node (node (node (lf 1335431) (lf 16913006656) (lf 1335431) (lf 1335431)) (lf 11068532859376786292772) (lf 136903761928345) (lf 3440941)) (node (lf 9731940489) (lf 104465886920854) (lf 1925351) (lf 3473761)) (node (lf 120409073885339) (lf 1441187619047604256) (lf 8855513644349823500462) (lf 16107233392)) (node (lf 11476983971) (lf 13758931085) (lf 3162371) (lf 11543273516))) (node (node (node (lf 1237127) (lf 16644636744) (lf 1237127) (lf 1237127)) (lf 4228243499) (lf 53332555767885) (lf 3277119)) (node (lf 46732801122323) (lf 16711688345) (lf 13208400242012120989734) (lf 3359083)) (node (lf 8117414155484147122316) (lf 97926090784102505085681668) (lf 1007667) (lf 10201194520)) (node (lf 3557138469) (lf 62128917192721) (lf 3383707) (lf 109963242962996))) (node (node (node (lf 24740152582149) (lf 123159530176596) (lf 24740152582149) (lf 24740152582149)) (lf 35737416605737) (lf 139103053717709) (lf 3424585)) (node (lf 17044108140563) (lf 103916399665309) (lf 13355992209000642732074) (lf 3252619)) (node (lf 12819095707) (lf 1477220814650114056) (lf 139104060407996) (lf 10469531676)) (node (lf 8486285992611741450374) (lf 12544200348022960848916) (lf 3277079) (lf 1695926))) (node (node (node (lf 1433745) (lf 139653010145376) (lf 1433745) (lf 1433745)) (lf 8855301943827497287824) (lf 105785658223678075989245982) (lf 3490133)) (node (lf 1261021641035644936) (lf 69823350956091) (lf 139104127639725) (lf 11543085063)) (node (lf 35736342700049) (lf 1925327) (lf 17114800353) (lf 105564391079976)) (node (lf 10994736874783114616866) (lf 118761685827734) (lf 3490077) (lf 123157785346106)))) (node (node (node (node (lf 2483101701) (lf 14362001475) (lf 2483101701) (lf 2483101701)) (lf 130304812884109) (lf 6376104027) (lf 3178801)) (node (lf 14026940553) (lf 16711606453) (lf 7315431461) (lf 3375461)) (node (lf 10477894764999764770828) (lf 1441187619047604256) (lf 62129856716849) (lf 2064519)) (node (lf 24741763391523) (lf 778319) (lf 3252619) (lf 116559775957036))) (node (node (node (lf 13745036271621) (lf 14228774996) (lf 13745036271621) (lf 13745036271621)) (lf 7449600047) (lf 12839366271999406604316) (lf 3408193)) (node (lf 29138736029701) (lf 1116998272785121432) (lf 1071984270166769830) (lf 3211631)) (node (lf 4228128799) (lf 1630279) (lf 8523800663) (lf 123155503644696)) (node (lf 99517413499043) (lf 8855446076609906966672) (lf 3178765) (lf 117659824472116))) (node (node (node (lf 9887797112474236461060) (lf 16913170516) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62126769446957) (lf 8265136760400524181660) (lf 3162443)) (node (lf 84023517438318590189256710) (lf 139100906021021) (lf 1925291) (lf 3416479)) (node (lf 1318945) (lf 114912455614601) (lf 69826438225983) (lf 116558702215196)) (node (lf 1333088032240467976) (lf 120960776315028) (lf 3408153) (lf 15436529766))) (node (node (node (lf 1433759) (lf 16644964464) (lf 1433759) (lf 1433759)) (lf 3557187603) (lf 9371954918371161129118) (lf 3424599)) (node (lf 10805780631) (lf 69823216705567) (lf 139104127393965) (lf 1491079)) (node (lf 87046200935750735069642768) (lf 5436448837) (lf 16980582593) (lf 13892911144)) (node (lf 102815948431523) (lf 136903762043093) (lf 3227943) (lf 16912957498)))) (node (node (node (node (lf 4630618117) (lf 17046683715) (lf 4630618117) (lf 4630618117)) (lf 8707709974640019669132) (lf 14967087323) (lf 3424565)) (node (lf 3422724115) (lf 12282306713) (lf 23891312676) (lf 3506533)) (node (lf 10478164982626875768844) (lf 680003) (lf 13577312605488510795824) (lf 92369177608216)) (node (lf 3557072931) (lf 1827023) (lf 3318163) (lf 131952938975276))) (node (node (node (lf 40133852274697) (lf 16107823216) (lf 40133852274697) (lf 40133852274697)) (lf 12819226795) (lf 139103053766869) (lf 3522881)) (node (lf 46732801187861) (lf 11585104751532957843482) (lf 136904835670185) (lf 3441009)) (node (lf 6375596059) (lf 127008023060679) (lf 2040025) (lf 16912678936)) (node (lf 56628003282983) (lf 6107619411) (lf 3211535) (lf 16644472884))) (node (node (node (lf 112711552966797) (lf 131955757547606) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446929) (lf 53332690034719) (lf 3342667)) (node (lf 819742003801809030) (lf 139101174472861) (lf 7315742765) (lf 3441023)) (node (lf 53328528793625) (lf 8560226109437932765320) (lf 14093884496544365527102) (lf 131951865233436)) (node (lf 11879653543) (lf 52232641372183) (lf 3522841) (lf 17047142526))) (node (node (node (lf 1187857) (lf 17047683198) (lf 1187857) (lf 1187857)) (lf 1387137825643986964) (lf 53332689952801) (lf 3359067)) (node (lf 1269787) (lf 105015911309471) (lf 69826572574827) (lf 12886007872)) (node (lf 8265006124671624773784) (lf 6241755205) (lf 16712081633) (lf 126455112319016)) (node (lf 129205167055019) (lf 119311441666201) (lf 3457321) (lf 12885549120))))) (node (node (node (node (node (lf 286739) (lf 126456722931776) (lf 286739) (lf 286739)) (lf 26941055082509) (lf 136903762026697) (lf 3244331)) (node (lf 5435957257) (lf 12685058197) (lf 1585320401323032608) (lf 3375457)) (node (lf 10404369013426501148690) (lf 9371810785588483047582) (lf 69826438324271) (lf 14362001415)) (node (lf 2885984291) (lf 14027432133) (lf 1144052859925168320) (lf 98967589650476))) (node (node (node (lf 319495) (lf 123158724870216) (lf 319495) (lf 319495)) (lf 4228259887) (lf 53332555817045) (lf 3391803)) (node (lf 29138736029715) (lf 16711590057) (lf 1612353545167495238) (lf 3457383)) (node (lf 8117288054694580748428) (lf 4899512325) (lf 974931) (lf 105563317338136)) (node (lf 3557105701) (lf 62128917192777) (lf 3482023) (lf 102266661453876))) (node (node (node (lf 110512261243017) (lf 17046683727) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622121) (lf 139103322218701) (lf 3227975)) (node (lf 98966516727957) (lf 103366643761306) (lf 7449976939) (lf 3359091)) (node (lf 12819112095) (lf 44535120453701) (lf 8255135803) (lf 12215091228)) (node (lf 100617059360931) (lf 1531274456545771588) (lf 3490067) (lf 1491011))) (node (node (node (lf 9961593105864873607174) (lf 131956428636256) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833321) (lf 52232909938719) (lf 3391829)) (node (lf 10330320810210796666888) (lf 1564735) (lf 13429734148749316948012) (lf 10469212167)) (node (lf 35736342732817) (lf 1695949) (lf 17114833121) (lf 98967321215016)) (node (lf 58827831877675) (lf 122060287959238) (lf 3375389) (lf 13893058618)))) (node (node (node (node (lf 1327238) (lf 139650862661696) (lf 1327238) (lf 1327238)) (lf 11068532859376786292748) (lf 9150593986187843240136) (lf 3457325)) (node (lf 10805715085) (lf 12953510069) (lf 1892515) (lf 3490145)) (node (lf 102265185861787) (lf 175926223028272) (lf 1974385) (lf 2031623)) (node (lf 1368227) (lf 15906480269) (lf 3187075) (lf 109962706092076))) (node (node (node (lf 1368199) (lf 16913072200) (lf 1368199) (lf 1368199)) (lf 7449468971) (lf 53332555767837) (lf 3309887)) (node (lf 15944596496389) (lf 16711491737) (lf 131407277777063) (lf 3391851)) (node (lf 8117414157133615890572) (lf 117111747322053) (lf 679987) (lf 13892780056)) (node (lf 3557072901) (lf 101553310987325458780586000) (lf 3178761) (lf 12080242740))) (node (node (node (lf 24740957921293) (lf 126458065109076) (lf 24740957921293) (lf 24740957921293)) (lf 26941055115281) (lf 121510330736797) (lf 3457353)) (node (lf 47830433718291) (lf 139100906021045) (lf 1941739) (lf 3449251)) (node (lf 14966579355) (lf 1477224663142154248) (lf 2089087) (lf 109961632350236)) (node (lf 1384489) (lf 1531274456545656852) (lf 3293463) (lf 14228570196))) (node (node (node (lf 1695889) (lf 16644882534) (lf 1695889) (lf 1695889)) (lf 8855301943827363070096) (lf 140202699612375) (lf 3539285)) (node (lf 1261025489527685128) (lf 69823350956079) (lf 139104396091597) (lf 12080021511)) (node (lf 53328528744465) (lf 1925339) (lf 17114800321) (lf 11274838056)) (node (lf 10994736881380318601250) (lf 122060220711062) (lf 3522845) (lf 126456320278586)))) (node (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (lf 6936768500368374268044) (lf 6241869907) (lf 3244337)) (node (lf 11879587985) (lf 12953510057) (lf 23891640388) (lf 3391845)) (node (lf 85837127537679366701088780) (lf 175926222913568) (lf 62129722499121) (lf 17046683655)) (node (lf 29139809902627) (lf 909391) (lf 3260675) (lf 117659287601196))) (node (node (node (lf 22541666164741) (lf 14362992726) (lf 22541666164741) (lf 22541666164741)) (lf 91277957943850287122169894) (lf 12839352759550854397980) (lf 3440961)) (node (lf 46730922074117) (lf 1531963) (lf 136904835915977) (lf 3285391)) (node (lf 6375612447) (lf 56630687899719) (lf 7986798679) (lf 126454038577176)) (node (lf 98967322140834) (lf 5839167571) (lf 3195149) (lf 123157382692916))) (node (node (node (lf 9887797121270329483268) (lf 139652204838996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416572945) (lf 1826911) (lf 3195211)) (node (lf 10256777031044682629126) (lf 139101174472885) (lf 1941613) (lf 3359103)) (node (lf 18144022470681) (lf 119310502125705) (lf 14093884496544902529118) (lf 117658213859356)) (node (lf 1333091880732508168) (lf 118761551593620) (lf 3424537) (lf 16107618416))) (node (node (node (lf 1695903) (lf 16913399920) (lf 1695903) (lf 1695903)) (lf 3959840803) (lf 9371954918370892693662) (lf 3473751)) (node (lf 14563877015) (lf 11732696719070832476190) (lf 1080994218401956012) (lf 12482723847)) (node (lf 88521357631641) (lf 6241787981) (lf 16980517089) (lf 116559507521576)) (node (lf 129204227498147) (lf 119311441764505) (lf 3375401) (lf 139650460008506)))) (node (node (node (node (lf 4630683653) (lf 13422420040) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 14832853147) (lf 3473717)) (node (lf 1812127763) (lf 16711606441) (lf 195720318058532) (lf 3539301)) (node (lf 121506840682651) (lf 1613893) (lf 1657386792661942320) (lf 94568200896536)) (node (lf 29140078370853) (lf 1958095) (lf 3326211) (lf 16644407340))) (node (node (node (lf 40134926016521) (lf 2031695) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 121510733455517) (lf 3547567)) (node (lf 46732801122309) (lf 11585104749883086422042) (lf 1117024664621465768) (lf 3457393)) (node (lf 4228112407) (lf 963883583378350214) (lf 8523833451) (lf 139648178307096)) (node (lf 10847144907794593103878) (lf 5839151123) (lf 3244303) (lf 16912908340))) (node (node (node (lf 112160656195725) (lf 16644751446) (lf 112160656195725) (lf 112160656195725)) (lf 91882494582086001678942224) (lf 69825498701911) (lf 3178833)) (node (lf 963857191877664902) (lf 103915996946589) (lf 7584194637) (lf 3506559)) (node (lf 53330676293663) (lf 8560262138234951729288) (lf 14093884494345342271550) (lf 16644276252)) (node (lf 8560081976655523119240) (lf 12618104422856248672326) (lf 3195163) (lf 105565599039546))) (node (node (node (lf 1140957193) (lf 17047715966) (lf 1140957193) (lf 1140957193)) (lf 169328347856932) (lf 1585320401457348688) (lf 3391835)) (node (lf 32437673631771) (lf 140200551866551) (lf 69826572574823) (lf 13422362631)) (node (lf 8265006124671624741008) (lf 7315497029) (lf 16712081601) (lf 131952670539816)) (node (lf 129205167022243) (lf 136903762043033) (lf 3506473) (lf 13893107776))))) (node (node (node (node (node (lf 548883) (lf 131954281152576) (lf 548883) (lf 548883)) (lf 59926672416781) (lf 119311307448473) (lf 3309867)) (node (lf 3288604689) (lf 103366241058964) (lf 15101321437) (lf 3408225)) (node (lf 102815008792731) (lf 1581121) (lf 69826438291503) (lf 15033171975)) (node (lf 2886000675) (lf 15906513101) (lf 1144050660901912768) (lf 12215222316))) (node (node (node (lf 581639) (lf 126457259802696) (lf 581639) (lf 581639)) (lf 7449485359) (lf 53332555816989) (lf 3522875)) (node (lf 46730922074131) (lf 16711590041) (lf 1612353545167495206) (lf 3506535)) (node (lf 8117414157133615939732) (lf 5704884293) (lf 974899) (lf 10201096216)) (node (lf 2751766533) (lf 53331750363153) (lf 3514795) (lf 105565196386356))) (node (node (node (lf 756688309946753158) (lf 17047347326) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695688745) (lf 123709890863261) (lf 3342663)) (node (lf 116560313385109) (lf 106115557187741) (lf 7315742763) (lf 3391859)) (node (lf 14966595743) (lf 44535120437257) (lf 16980484285) (lf 102265050841116)) (node (lf 127005875298467) (lf 1531274456545771540) (lf 3211543) (lf 13423263816))) (node (node (node (lf 1187975) (lf 16644833376) (lf 1187975) (lf 1187975)) (lf 132503030833297) (lf 69825364418591) (lf 3424597)) (node (lf 10330320810210796666888) (lf 35738356244527) (lf 139104396091627) (lf 11274616839)) (node (lf 53328528777233) (lf 1794253) (lf 17114833089) (lf 12215189544)) (node (lf 32438747488291) (lf 999917878962077846) (lf 3391773) (lf 116560715481146)))) (node (node (node (node (lf 872488965) (lf 13422362691) (lf 872488965) (lf 872488965)) (lf 11068532859376786243596) (lf 9150593986187708924056) (lf 3522861)) (node (lf 10805715081) (lf 12282405033) (lf 1925283) (lf 3514795)) (node (lf 119857371906203) (lf 175926223028256) (lf 62129856946257) (lf 2031751)) (node (lf 1400995) (lf 663631) (lf 3195139) (lf 11543371820))) (node (node (node (lf 1630343) (lf 139651399532616) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 53332555702301) (lf 3350935)) (node (lf 29139004497941) (lf 864791196094234776) (lf 15503777959) (lf 3539307)) (node (lf 2214846491) (lf 13691846853) (lf 1666398940255895602) (lf 116558433779736)) (node (lf 95119098552483) (lf 101553901283135817486237712) (lf 3227913) (lf 13893009460))) (node (node (node (lf 24740957888517) (lf 131955623329876) (lf 24740957888517) (lf 24740957888517)) (lf 62125695672361) (lf 139103053717661) (lf 3490121)) (node (lf 47830836387863) (lf 103916399599773) (lf 15906726059) (lf 3187075)) (node (lf 14966579351) (lf 1477224663142137864) (lf 69826975227967) (lf 10469629980)) (node (lf 22542605918217) (lf 120960776315076) (lf 3326231) (lf 14362787926))) (node (node (node (lf 1302663) (lf 16913317990) (lf 1302663) (lf 1302663)) (lf 3959857203) (lf 140202699612319) (lf 3359063)) (node (lf 1261025489527668744) (lf 69823350956063) (lf 139104396091565) (lf 12080701492)) (node (lf 53330676293657) (lf 128657491869900) (lf 16980582641) (lf 109962437656616)) (node (lf 96218878664867) (lf 123709622509781) (lf 3178785) (lf 131953878499386)))) (node (node (node (node (lf 1409392645) (lf 2031683) (lf 1409392645) (lf 1409392645)) (lf 8707709976289488486564) (lf 6376087579) (lf 3375413)) (node (lf 7674638256168252833928) (lf 12953510041) (lf 23891640356) (lf 3424613)) (node (lf 10478164982626875818004) (lf 565315) (lf 1657386792662171728) (lf 17046757502)) (node (lf 2751766563) (lf 1712335) (lf 3285391) (lf 123156845821996))) (node (node (node (lf 40133852209157) (lf 15033172047) (lf 40133852209157) (lf 40133852209157)) (lf 12819243183) (lf 139103322218715) (lf 3473729)) (node (lf 46732801155093) (lf 11585104751532957909034) (lf 136904835915945) (lf 3375473)) (node (lf 2080595991) (lf 98530627489893313900199942) (lf 16712016089) (lf 131951596797976)) (node (lf 1368103) (lf 6107603027) (lf 3244301) (lf 126455917625396))) (node (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446953) (lf 53332690034775) (lf 3244363)) (node (lf 118209782161559) (lf 106115557073053) (lf 7584194667) (lf 3383707)) (node (lf 35736342749213) (lf 128106595147913) (lf 14093884496544902529086) (lf 123155772080156)) (node (lf 1333091880732491784) (lf 120960574849172) (lf 3473689) (lf 2031798))) (node (node (node (lf 1695919) (lf 139654083887216) (lf 1695919) (lf 1695919)) (lf 3959840787) (lf 1843297) (lf 3490135)) (node (lf 10805780617) (lf 106115691405495) (lf 1957999) (lf 12483354682)) (node (lf 88521223381137) (lf 7315529805) (lf 16980517057) (lf 117659019165736)) (node (lf 129205167038635) (lf 136904298930391) (lf 3408169) (lf 12885450816)))) (node (node (node (node (lf 4630814725) (lf 13893173320) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 14967070875) (lf 3506485)) (node (lf 82814444134824463330082835) (lf 16711606425) (lf 195720318058532) (lf 3359079)) (node (lf 86322065875085) (lf 46734412161093) (lf 1657386792527724592) (lf 98966247473176)) (node (lf 24741763391493) (lf 1712209) (lf 3350935) (lf 16912842796))) (node (node (node (lf 40134926082057) (lf 2031823) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 139103053766813) (lf 3178821)) (node (lf 117108525703317) (lf 105015911211163) (lf 1117020816129196200) (lf 3482023)) (node (lf 6375596055) (lf 1035941177416278150) (lf 8523833435) (lf 92369446043676)) (node (lf 100616656707747) (lf 1744981) (lf 3260687) (lf 139650057355316))) (node (node (node (lf 112161729937549) (lf 16913186902) (lf 112161729937549) (lf 112161729937549)) (lf 97318524526761) (lf 53332690001951) (lf 3211601)) (node (lf 1253401) (lf 139100905971885) (lf 7584194605) (lf 3539327)) (node (lf 18143888220177) (lf 8560262142083443769480) (lf 140203706269886) (lf 16912711708)) (node (lf 1400875) (lf 12618104422856248672278) (lf 3244315) (lf 12482797626))) (node (node (lf 5435957261) (lf 169328347856916) (lf 1585320401457348640) (lf 3277149)) (node (lf 32437539397651) (lf 140200551833775) (lf 62129856897071) (lf 1695879)) (node (lf 8265006124671490523280) (lf 5167947789) (lf 16711950529) (lf 16644374568)) (node (lf 1053937981860438178) (lf 123709622493385) (lf 3522857) (lf 116561118134336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644571200) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11068262641749675245580) (lf 136903762026649) (lf 3391789)) (node (lf 5436219409) (lf 12819292311) (lf 15101321433) (lf 3440993)) (node (lf 120407194837147) (lf 35738356162593) (lf 110620845065368920025317422) (lf 15033491552)) (node (lf 1351843) (lf 15906480325) (lf 1135043461647171776) (lf 105564659515436))) (node (node (node (lf 1122439) (lf 131954818023496) (lf 1122439) (lf 1122439)) (lf 3154468903) (lf 51133398294557) (lf 3244351)) (node (lf 29139004465171) (lf 16711688361) (lf 1612353544697462822) (lf 3539303)) (node (lf 8117414157133615939724) (lf 5704818693) (lf 1007699) (lf 109961363914776)) (node (lf 29140078338053) (lf 62127843385361) (lf 3547567) (lf 12080144436))) (node (node (node (lf 1155085) (lf 117661971955796) (lf 1155085) (lf 1155085)) (lf 62126769446959) (lf 139103322218653) (lf 3408201)) (node (lf 1237015) (lf 103916399665325) (lf 7449960491) (lf 3539315)) (node (lf 10671579287) (lf 1477224663142154308) (lf 16980353213) (lf 105563585773596)) (node (lf 127005875364007) (lf 1531270608053633044) (lf 3227927) (lf 1491023))) (node (node (node (lf 1302673) (lf 16913268832) (lf 1302673) (lf 1302673)) (lf 8855301943827497320616) (lf 105784551419033653416149022) (lf 3473749)) (node (lf 1261025489527685140) (lf 35738356244511) (lf 132507057873069) (lf 11275395112)) (node (lf 53330676293661) (lf 1794255) (lf 17114800369) (lf 102265856147496)) (node (lf 58827831894059) (lf 122060287959190) (lf 3440925) (lf 117660227125306)))) (node (node (node (node (lf 1409359877) (lf 14227767363) (lf 1409359877) (lf 1409359877)) (lf 130303739125925) (lf 1794139) (lf 3457327)) (node (lf 11879456905) (lf 12282405017) (lf 15705358498) (lf 3539297)) (node (lf 1286173) (lf 1441187619047604256) (lf 62129856946225) (lf 2064391)) (node (lf 1351717) (lf 647239) (lf 3227907) (lf 13892943916))) (node (node (node (lf 1122313) (lf 14227767375) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 51132995575837) (lf 3375425)) (node (lf 46731190542357) (lf 1116998272919339160) (lf 131407143297191) (lf 3195245)) (node (lf 2214846487) (lf 14228750533) (lf 8523800679) (lf 117657945423896)) (node (lf 99517145063587) (lf 132505178546321) (lf 3326217) (lf 116560312827956))) (node (node (node (lf 42334217805837) (lf 16644735060) (lf 42334217805837) (lf 42334217805837)) (lf 35737416605713) (lf 139103053652125) (lf 3539273)) (node (lf 10256524826167014998022) (lf 139100906021037) (lf 16040943787) (lf 3219847)) (node (lf 14966841503) (lf 110514274869385) (lf 69826975096895) (lf 13892812828)) (node (lf 1333091880732508196) (lf 990910679573102740) (lf 3375385) (lf 15033876576))) (node (node (node (lf 1433735) (lf 139653412798566) (lf 1433735) (lf 1433735)) (lf 3557187619) (lf 8265145767599913156766) (lf 3408215)) (node (lf 10268893333) (lf 69823216705583) (lf 132507057627309) (lf 1490951)) (node (lf 53330676293649) (lf 1679437) (lf 16980582625) (lf 11274936360)) (node (lf 102816082665643) (lf 119311441764553) (lf 3211559) (lf 16644522042)))) (node (node (node (node (lf 2483134469) (lf 2064451) (lf 2483134469) (lf 2483134469)) (lf 8707709976289488486540) (lf 104576584825608357357961242) (lf 3391797)) (node (lf 1812111379) (lf 16711688375) (lf 195720318058532) (lf 3457381)) (node (lf 10478164982626875817996) (lf 581699) (lf 1657386792662171696) (lf 85772107743256)) (node (lf 29140078338083) (lf 1695943) (lf 3293443) (lf 126455380754476))) (node (node (node (lf 22541666230281) (lf 15034081376) (lf 22541666230281) (lf 22541666230281)) (lf 11745452199) (lf 123709890977949) (lf 3506497)) (node (lf 29139004465157) (lf 11585104751532957909018) (lf 136905372803273) (lf 3408241)) (node (lf 4228112411) (lf 98531217785703672605851654) (lf 2040041) (lf 16644243480)) (node (lf 56627600613411) (lf 5704933395) (lf 3162383) (lf 131953475846196))) (node (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 62125695639569) (lf 69825498701915) (lf 3260747)) (node (lf 118209782210711) (lf 139101174472877) (lf 62129722712109) (lf 3408255)) (node (lf 35736342749209) (lf 8560262142083443769540) (lf 14093884496544902398014) (lf 126454307012636)) (node (lf 11342766245) (lf 1761367) (lf 3490073) (lf 2064566))) (node (node (node (lf 927837191354318982) (lf 2064632) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 53332690051153) (lf 3539287)) (node (lf 7969714099905612644488) (lf 105015911309487) (lf 62129856929895) (lf 12885426183)) (node (lf 106113677893785) (lf 5436448781) (lf 16980385985) (lf 123156577386536)) (node (lf 102816082649251) (lf 136903762043081) (lf 3424553) (lf 109964048269376)))) (node (node (node (node (lf 73735) (lf 116561655005256) (lf 73735) (lf 73735)) (lf 3288719403) (lf 122060556427418) (lf 3522869)) (node (lf 1220629) (lf 16711688373) (lf 1892455) (lf 3408231)) (node (lf 121506572181645) (lf 5167980613) (lf 8892402629997261095088) (lf 12215058456)) (node (lf 3020234789) (lf 53331750395977) (lf 3416479) (lf 139649520484396))) (node (node (node (lf 79791760605864921497911300) (lf 2064463) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 139103322218709) (lf 3227973)) (node (lf 117110136316053) (lf 104466222637226) (lf 1117024664621220008) (lf 3506545)) (node (lf 6375858207) (lf 1035945575865442438) (lf 8523833403) (lf 94568469331996)) (node (lf 100617059377319) (lf 51132995624981) (lf 3293455) (lf 12483739706))) (node (node (node (lf 253969) (lf 139652339056726) (lf 253969) (lf 253969)) (lf 132503030849709) (lf 69825498701855) (lf 3342673)) (node (lf 18143619768341) (lf 139100905971869) (lf 62129722466349) (lf 10200743943)) (node (lf 35736342732825) (lf 8560262142083443753096) (lf 17114833145) (lf 139648446742556)) (node (lf 32438747504683) (lf 12618104419007622332438) (lf 3277083) (lf 109963645616186))) (node (node (lf 2214731785) (lf 1387137825643986964) (lf 12986944728738600452128) (lf 3318163)) (node (lf 50031738724379) (lf 140200551833759) (lf 69826572574767) (lf 14227767303)) (node (lf 1335331) (lf 7315628109) (lf 1144052860462170336) (lf 16912810024)) (node (lf 1417261) (lf 136904298930389) (lf 3162411) (lf 117660629778496))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x234601488d08b7b16f403145c5800e25442e2491184e209bc0d08590917302d445546c385c622e22c6c58d000d188e31186d10dad1ac60d187668c4b18ec31246218daa1882049c093122112be25782888ca70314095425f84ca097c03b46018daa1b0a2c7c0a911410ebe02083ae8a0f0404003858f0bb90d861b085070ca61b3c35845db88a60f8a001c6cf0bb61804080800303d1266e4cd827c937f00a401582888d3b1b5434e84a287cb03541f247e38fc626fa4f0c1a30e31250e166894293bf0bec45c446588ca118447549dd86620fa22f6c0630b6e1b342f648858a4e22124edc4fb0949162e2c5863c8b7b1acc2de49d9836a13d425848b38fd21fcc22d87e6875f0ebc45949d7859a27560fa82be93a7226c13f49d184fe17e40e749cf87660f124e6c3311391272e20c83e293930c6c1ab42ff85fa0bfc03b49c783521252162c2c5058127161d983de938700a400549c1874614724dfc6f500ed26f606389bb88a60f9a4dcc1ad03e2084a1dcc3b908aa0f6a4dbc05502ea04aa2c4c6cd0b12001a31fc6c90c7d16b636485ac8087102425c804306bd26d61fa83e6936709f445f83c4936311341ea46598cb20d824d7c0b50bad26b60da8288935703ac4b083128bef18cc36585f71353068c0ea45d78bae03b24d3c29b0fb1268e4d180ad0baf175c34689a58c3a09f21f5c439083d0d4e1f3835307d5268e05680ec932f0d74258802f132d268629383c4933f0c84249499d84fe266e29583c49333031c487c45307d517e648785f8932f06d40e945d982c2120a2e9c6cb0ba5169e2d385d88b7316e4031427984da068c13c88c1918203b24cac3330945264e0b688688d2713742cfc59f0c61168e2d185f88b3f167c349451382c210ac24185130929264645181d4931f1b2c2fb498d815e25aa4c5c8e1090526260ea89878622228e45185f6930b0e8c0b6834d0622260e451864893030e8c24146558caa0d824bfc15f061925f620683e88cc7198c4b6497b82da095401e81d512f303b42fc86bd0ba925de06a83e892eb0c8424e497382da039a4b8c4dd092925be12a831292db0c841e5496b82c225a601e80ec92cf02d41e34657833a07522cac3610b2a195a4b2c68d0bad258e07383098612258645185d292bf0e8c1a546938d26125246cc5290a4a23624aec0b5050119b636a866c92b7106c086495980c60bcc2de86b30c511b4e36986d50c29255e245800a89cb1394275836c8ca30ce41f1458b8b1619441b0495581aa24724a9c4fb08b615624a8c6cf0b19107612c83a90a3905f6160841d0ab905e60bc806702f9253e040807f0621156e0a5841d08e115662ad85210ab1253629f82b49297149429485569293126444c827a928f068c3dc46658d9619924a2c1f1057d250e0f780770bd3041417c82c083df07bc2f4494189f6145249fc4d30a9124f619c83ea9277194c1b049398182249a2f4c2f7057d16962d285e8926f041416145a98b52188415b493583e20b0a2cec5cd06c2167432c493389f6146a497c92f022124c622d8556917322e415f425d84ba01da497c8890bcd24b6171830e8d6b1ad434e492b917e0f1a494c2d10581249e22683d0924b12341b6469789321a5c2d1861b0501248e16e892183620a122f2c6d10bc9247e47f828091bb0a0430bc8dd0c2d247619c83e8923718cc18948dd8b3e237248cc8a9093912be257855c922f187c13f49158d2e1af433349138056002a488c235028601da487c5a30c3524361ca839706b917ae2d385ea8c171af4305490b8d6e242636886928b971a4c2cf86b70a3916662cc85ca87070d741ad8383065d241e1d983c6920b1b3c2ed48df8c62181e36886068c33237c30c47098e12002a481c70d0015237e36586088cc7120c46f8662915322a43494901920209fa376c6ed0015240630d85a30d2e126247fc8870c6123f621583ca91f722a42f242a185560a843dc48f98812101442748f78e0220c403b46f98df2002a34ac6cb0d2916862d08695093523d63d287bb0ae21ee2479c40907f2216a46cc8d9061523c646a86828d6b1b5435a48ef89fa23b627b88eb80c60d842dc86cf0ca523a6449831291cf0c6c1e948e588820f42471c43f07a1238631b868b8d1a1a2a46fc6d10d092376318831291b7235435a48d991861552463c3111187230c36946398c72231c2ab46a18d961a8246bc42b02ce11f246ac6d50da5234e35086cb0db123460a380d8919f042420f48cd89f6145a465c45b08f923260af8312918f169c36e48c58db219c6365867091871b54317461f8b4e187a460c6170da2174245fc6690c391b0e361852c917b018c01f85b70d9a16aa45dc0c1050922e60f8800a8437015410d48b78c8a1706031859d0b8122d60cd827a9167015404a48b184da22be0d1827a915b05b418646698b4a19a2455c26d04f922a63688630914f1b5434e48a5830e123a451c6cb0c65228600380630b1a1b3c2dc489f8232045402980fd0b6a1646003858f8b22163a44ec27b1137125444cc61b112f1af434b489584da09ea449c5a70c712246318888f8da2198a446c09f0509222e00383610b1e1b2432a48898b4218622cdc0070b3a166a443c6d10c2d1846031825b0b6e1b34308488586420f0a441c43d089e0db2440c3a1085a120a43fc42508aa11f243ec2510615) (ReplayFast.packedGroup 6 0x280429f87f90fea1bdc2b6856f07ae0fdc4f6880314362744178859693db0ce41ad83570122152427883b093a313ec2978a4e926709b4500853f127615c43fc87f50dee02d449981a304fe274430a861d0c3623544b285a3112e28344d48499007a0c943fb84b3100613ec29781b9132712542a984d5141d24ce1368a010a7e15c405a81a304fe185430d85a3112e19ec4d48499005e00f418d87f7126625ee3ff83b30a621802499c3f706b60d7c19c839d1266200a4b8c97101cd25e62af856f016a09544c986f30fba1f843f487f3149222cc3f3853113da0ecc06580cd0a6205b412a81a312f225ec019803714a2292c2cb831109fe294e31788d50ab1294632186c90b2209fc4e88615036e19b419b83da949305b43f087dd0de6095405a83d71492068c4bc897b006600dc3ef84b30fd613ec2978a4f14960c44317863111aa221c50d852904fd293e32186c9066a09fc25186790c3529360cd88dc94930f5c0b687e10fba1bcc12a80b512f200cc01b8a490a4a14a413782710d92164c2e48a4b062218bc31988d50ba6155c4b9845f01a5292e17582ed0b2d292605a825502da25e401781a312f61f7c1fb827f0c3a186c4b288970cf625cc24c80c7063606ec1af87eb073a24ca4bcc9791351264e45588870c620c2c18982e91325193632685f4948f2424323496d931a02bc21585d1111e25b2522c53f05d224c2521c4d30e0d29060b6815f0ea928fe3e4836c947b09540b68997062118e62b686390fa60a443db46398c721efc14887a293db0ecc4b983dd11eb19b42e746bf8746146c36086b90d7e169c4f646398ae218e43e0829111e928ee4858516946f24fc24a49e981ae11c41f148fd815e10ac1e2464d9212126231cca2904aa27a432682910abe15bc3d987bd0f6214fc174853108b618e451f464d8c9a0a4447e49eb8a7e286a47ec2550abe1ef43da852f09f614fc1748555118628fa326c2550ade193451e816d0626265c51b84b311f9265e31b868b0c6619242e989ea91fb09542af856f07ee0ce414887b30f7a05b4174819f06221e0c31886330c6a223c4c7867b132e134c248854905c21d0405788fc8c9b157c2b7864d0a6e28ec51b464d84aa157c2b7803d03aa17ec2d189650c9a1a2c31a8a3f05d227ac4344a3f8ade0c440b68a3d85221eca51dc25507ee0ce414887b30f7a05b417483110c6218cc484898f146928de14887a893d309542af856f0f421f3c3ec816d0a7e0ba4188862f0c6218cc31a863711aa24242e9898f0c9219ec3458a1b13d21f443e28a37147324c43e64a3789660fdc19c8a35033e1e1416e893f132f145c28e84f5073a265a51ac1d5146700bc518c35b145f0c6c24c4a298e4228a451348c58aa623141ed4a2d884610a432c4a2b8a7e0ba418588c31435163e0b781930342163a514c5710abe15b4391873b0e6a0ba412a830b0c62221c4f08894944f288c38e4a25874a0e7c5074a2385221c7a510c4ff0b2d262e4c5830e943f13e43464a1d86360cc41a349318a6224c250dc52f09f6155250cc5970c860cda50bc1a3142b0c8424c4a138c3e068c13f4a118baa19ec28e4a0f88ae117c4754a0d806e05ac0764a0b807a0752504c48b10d5281e49189028497092c025820c940b15b44314a03876e0f12500c5710abe202a4ffc429090527f64f189fb8c62221c45a49f9816a09f24c2c03d04aa26124fbc9bb0aad27d632585d493e70fdc32849f189161ab24f7c3a111d5001e003860503d127b6324868b13d127ae0b689e9807a0e8c4b4834d0782120a4f3c33d13cb122c316488d831e22324f1c249061525c64de847c92bf00f44af4951882a141a49dc571117b15bc4004707833e1252380c24d0a391bf628e898f0d711b860cf89708dab094428e46d192c203b2367c19f03a91b3640988350e0a228210dc2cd04351b2e2e08680858b042416246c984de09c42c846c785f60afa362c1f10d511af610b84e706d91aee0f886f88d27067c34946b38e0e002a357c71100151ab6370800a8d571bc400546a98e02002a351c715001519fe37e836c8c5b00b4005433f872e0cfa19dc39706750cf61cb833c866f0e3c19b4335871e0cd219bc317066d0cd618b83348bc318b42f045cd8c5a17322d7c62d0b5d018e33f8062800f19fc00345938d66164a2f8c6c90be1171e36485c68c871b24321468d8d9e24ea2c6c6cf0b19190636786ae8b671b3c2d945b78d9a16da2ffc6cd0bfd18ee36686408bfb18ec2fe460d8c761832324c6cb0c91183e368860e8b7f1b442df45bb8da216ea04ec68d013919d634686748c9b1a3432642338d7a08ca33dc6bd0d7519e635e86a28c971af432544c98daa132220bc6d5082d14b6363852c8c1f1b1429644c98d5213222e1c6ad099116fe35584c8882f19e420b45bb8cf6105a119c60f046502762e1809c80c716fc03145b78b6e018a2cbc5bb00c5001e2cb80068b27164c003436187260d82284c01f11790b1617a82c483770fdc48e4023804606ea067c021019d0eb61c683ac88d30e4423444678722119a194c315065100fe00f803e866f009419b4335804a0cd21d5c38d0755034e01080d281a300840684045804e01121d8c3950761036e01480da81b300a406c41c9805607221cdc39b0a1111c61cc847088df0e642374473873211ca2adc3990ab5)) (q (ReplayFast.packedGroup 6 0x2bbe4a286ae95db06240fe4aeb862219e431a4ae99552124a495c92b04fd2b9e08a8119026e014c2d985b895cb190c32a4a29832a2aa245bc1a3145106e625284a3037222da571c27f0c3a25c64b2868b12e122de45b833495c308ec1cd4adf817a0f42231c32d079902ae01980ab01d90f7e1ef83e10776164432a84630b2d2b7606680cb11412b6e335861f13f1236e2a988db0a291786298845b0aa513161e58a5d063a23aa080c2b5056e131408085e10cb12b66057815f12d12b5e46d851a91930954464415381f6054c08a48ef8a3a145c1d483a111dd2b563d484b30f692b4e04f83c695a3208c19c8854959f0edc1e3412f825e04f423e412d85ce04b41864acd8756146a096c12d056d0d86112836095971b8c3a488ea9593068c1404ac784860bac1854ac581a603aa561c5030aa92b06389881911d52afe129816906252af618c831507852aee0748a7711d51e263c686e90f1223aa55cc18d0425195e0198656956f05a42cb4ab583be03aa559c033034a0752558c5270a82150c53f8658830307540c081d2955f05b41894aad8046074a0efc1df03a52aae052888a9553136c26a84910cb2166c1db80a5078d2a9e420836c954b0ba4551c25506152a86418836c953f068c4ae415d806e05740764a9d89da13c441c836c953700dc0ea4a998d92195254bc19509292a5613782711527068454849ad85c626b2548c591149529ce01b816901d905960b28482943f147450f83a90b71183e0b3830c84eb09d41db860e886329cc1e28a7f08612a3e17489e283a300f40e84a8d884611f2545c021003e03aa544c38d0726146a543c37306e20f2a116c245045a08c40e784910a2d2a16122851b0a3a08bc24881ce95070e341c8848095030e84214847a94ff0f141bc83c68863165433e843094fb16342f74a7b8bde008a53cca7308cd29de18c8315078d29d60ab82e7061929c612182e50615263629f8a71131a039a539c3b508220f1220bc3b50846115c20b45c58b8a034a4c6c53f027a2632538c1310266155a537c53f08be263250fc51d0a2e0e8450f4a6d8a7e0bbc27f85548a27298c289849894d70edc3004513864a1a32027c04f0efe1df4289876494d31dc41b64a67816a24ca4c9c56d0ef5144e3b3851305221d8a289c7730e3202d42b885130ed123b617489ea8a2715bc2af877713261e02027c04f0fae214439c87f110ee144c47682910f75293e17489d3948a265e461830c91db21cc2bd880910e602d42b3857910f6264c43345138fae0a44289459d84aa05b44cb83128a271ce442887bb016a1fc4289887b0ad615a4404886704aa05b44f445138e7221443dd80b50fe20274404825511560ba4527409d852e1f5a027c5130fde013c04e42d989f614bc2a9409d8e6e213c3dc80b5013a21c42ba85730ac2201c432899310f102763dc826d0e6e213c05a883b0e16205447688070aee21944e982d705b209f43cd875b0c3a09340b0842b12ca1694334868b1102039c08a83c514ba03ec07e83b3013a034c26b859c94cb1204288855894c7135424a4a5d876a108c1e24a4389f2135428b49d3909e1cdc3dc826d016a1524269894713a52636178855691db095445589e9110e05b431888650616158c1748878809f1f54027828b100d17ee34585fa809f1fbc39b884f11da21c42b9856110ca21e4531879b0492297431786310c6618dc46a85e51212174c3458a45009e1d6c16f8a430a91013e0b680af085626344b98a0d022a046424180fb01fa013c1d680d30b9a197a531c2dd14bf13b42a448ed8e6e1f543f7825511da1e6c3498a5c925b14c442d48ed8a16298425d87ef14c223b2134c07100ce09a2476c86b05ba213c12a8737107a20ec38588150a92134c27484f1140e0db404f8903081e05fc197892d034a298c43c856310ca05b40c588ed062218c431986351212174c33d849312e6283428b832509fa13dc52f48ed85c60b9c1728289018e25cc2e885d5121219ec2498517083a0c944764a6385d213ec4f588db0a2d24b643582550e1a125434d8909112617f435b8a0b03aa147428b8829005e0e7427a84fb06b221e419f856308d621942ae816d12592986245890294bf19642e080c90b35082e0ee820a94bb278c18982e902da21e452bc56310c9144e28987e50e5a1f2c1488a570f5d22760cd84dd1139296e47f827a94b30ba44bf4a578ae215bc2b687fd1092213452ac25502da0c4c31cc631110e22c22c5c58b0651144e28986389453126434d86990c3e19a413f852b12cd02760cd895d0c36182c30e824b041a0824027804d0139144e2898a288a5b150c1da852c83bf06d40638288813b02d413681e103be078c32a86590b2217041db80fd019202722dac63f0b6929463fd836c926722ac1748932949f23fc18540e98042007c0744a49834612524f6c5f903a927a630b88aa8a2702d42b8856f0abe15b428988750fda2014431899385d225e6455816d126723fc18645138ae202d44bc893b14021bdc3fa87f90fb614fc1368933048a095c28981a304fe185430d88d5112e126419083250fee12cc40184fb0a5e264a4e8c2e10a9125ee4f483e88a2715c4499824d0f0e095c122826d140214fc49d80b5034609fc30a861d0c361a2c44b851309321d1c18d832706420b844bd85710fee09b413f861511aa) (q (ReplayFast.packedGroup 6 0x283e1c88a0e96fb14cc34e4b3f862a2cfa577c2cd15dd2b064218ac095971d345654b7b8396013a20bc53d082d2a762748a9c8f1f1e3c1b64b79907a0db219ec02d06792dde12a81ce91cf027c473495b92b615225baca6110d52dce15f81f112052bfe4ea848e94d31dfc21c8449091229a250ec34107e22bfc50e83cc95ff0fc44bd8aff07992dc6014802d07d10cee016833a96df0b442a44b6d88b619123a2caf30e8a25ea5b5c4fb0ce92da61d2816f09052d9e18f832311152d9622d89310a4e0f6a33cc6790a291ad635a851696c714bc17585050aa91466269851887630e141d847e182ce10ac3f04b6182ce1c5a5afc2cb05812d76502886696b721cc2af887496b30e1c1974b5790a215b44264b558f3a157c3cf4b538ffa09443c84805900609443cb457b900a15ec2b88872900b20142b6880896a30ce41ad493b8ffa15c442848a19276219a3f7c2510e691f863f0847c8a2314bc4ed439586c60e541cb832f06ad132618c831507910c1e28884c8843f05bc18382b50306087c45042d385960b4c3f782e9100d2d3e0b68968969b051c06d4035816200d407641e78caa079c2cb48e387da238a5a5c69509292d26568873110922c5c3bb4b47817202b439648bb8052255a3a7c74f06d919d6199853108b619d2231c3ed087e118a272c83d09c919fe33f800a85b70b6c45d4b45834609c4051827e9687109422b847c96830e8c23d49c789ba271a517ca2f07992cfe2c4863d06512cf621f869787a20f3404f831b0d2d2cee111848308fa021c09f8596967306640d586c90b1a2cde053827c84b7068c0d4825a966b068c24e44eb889e13ac2a4463b8c76196a594c14d0fdd2c8e041807f0901041e083841e96130e8c2844b0787e20f42574c8c3115928460b58257142203aa56fc55711e211f2540c3f101b1291e05280b30b19239606088e4946b124c5238346922b24544cf499588ba1154475496f815a057c460c8c105012506140827b01621b2248dc1a3132124462dc85970b1a1b24051827c91d31b2430048b38346073a44dc4ff09f223aa3f6c281122209f23f5c30d12c203aa3f3c3a312811f8644d868486bb14bc1ae47df8a621f7627d8994829b05343f8474586ca106423146f5862614740b483aa8de705b44b746b1813e0f420e2c1c505111a861da8ae88c8b0e8c240414d829a1efa06cc3e901b20f8a23cc4f10a910cfe58d88ac829b15bc2b887db0abe15b43f6814d0a721fcc3f4829b05220a743b387a30e42175404f80b5015a1f944938744829b15b43f685710fb615bc3f48b0704aa1efc14e872102da246c2b887db0ade1fa42af87f308f21efc14e872102da0bb42b687ed0fbe0cfc583825507ae1bcc3f0898f0d2a1a840a687eb09f60c4c31a867b0a3614bc27d83a9037111e62b887db0ada1fb43ef833f160e09541eb855f0fe615bc3f486f30fc21efc14e87210d4a18bc31886330c6a2354484898f0cf605343f584fb0a5e156428d845f08f105362b887db0ada1fb412a85390a6e0ce43588a3481b3053406c435d89f6128a19fc56d0fda15c43ed8b350dea1f7c1ae833f093e0cc42af87f30fce14c42b788b30ada1fb42b887db0fd21bcc3ee87e111d21f941d983db0cee19bc33686710bfa223c34186d9166e2a0417682eb0f7e0a6c148829d0d621d9c3d1872103aa02d401b8a5d0c8923a63f3856f0abe22cc1ae83310fe615b43f685710fb61fa437987dd0fc22b7c17682eb0f7e0a74390816d11d2246a358c2910f460a6c35848e982da14c433883db0772149c474855309f227bc59448e991d21b7256fc55f0fe614c42b687ed0ae21f6c2b787e90de61f743f08b370ce20f6c29385570dba224c188816716462b7a1aec55f0ade22cc29c85370ada15c43ed8b0906b92cde31986870d721b6418885591262056c0b784ff09f214f44758a1f13de0dfc23d435d8fda0d7459ac255160d0d763f4872102da0c4c3198637131e1a2c240839d06ba00bc3df829b05221d9c4d487a2966723842404b318b6e16c40284b2f84b20c4a56bc31115ee1462462c2eb09fe091c56b85588c8b14c432288eb066e14ec27c88c495d714ec57546458c8a190c2e08a4b09fe1562596c3b307b52cae175824706212ca62408b2791d21a3a575c53d11d5245e327809f122d11e612a83a908f22bac0dc4b2588720f424f7c3a913dd2c8e2268744964323841884b1f8746146a58ec16701720c4c58dc8ff04f92c6626e851695bf05b40b387210e8a101c56f489b911e0f12352c16d062119e635a84a28ce706a426e889a8c9719bc33989090c9619e424c8349039a129a33ac4a30d4a1a8433a86d907b6149c2f04663874602bc0b0842b0cc52c5e19088b6962b221c4fc489b91360a02589c0b5162306a41404b0f893a2c3618d83cc961713a41b648b7816a22da584c29d0f7d2c1e3b3829b0f7d17560b68255007a0e8c07685d50ba619ec31986870a360c442a88480960b0f7447a80e69607058407346898c961a22580c25514152bfe1b2832c9147228c0e9499193220c4a57ec89311592bee0ad830c95f322fc13e49af82da26ba187c30f0a3a2bde33d863495eb0c3447f88b895e70fc41f146d18162237418980110da12bb611b8aec925702c449580ed0ba2221c447827f003a259a578c1ab04fd24ae00880131255) (ReplayFast.packedGroup 6 0x1eb4162843512750b1648587ad0a620b1445d8571086e217245dc90b0f5a2c5c2be8822858b02d4292827d08ea242c3d685310a96148c30e866911fa2e2421088bb0ae20b1442e48bb8ae222ea162c57107ee1f5c162875c92171eb421a85310a5e200c3ff87fd162e10dc3fb48bb962e20aa41ec83d104d1eb621a8525100e213c05a88770f5a1e6c0cd827f0c36225c37088418aea21c23d6c277128e10d4403887705ae213c2918525016a09fc30e86691712108430d8897146e21da162c33901ba25ec1628b7a8ee3011402c89028bf3068c34b4437917606ea21ac7ad0a6214bc2928435108221dc433885d10da10dc2bc887304aa068c3b8827f0bf2186c41585a3112e0ce42598a3313511dc604f80b50ee12106222852f10821eb42b788608bf3149413f85f91601228e2b7885490831eb42b7883789161aca222c52f16e9110e4d68aa2886b1eb429885230a4a108421a8437088a219421f8443109d11163d68531088a21541f883f710922c5c41144458842148c29283ff07ea211c221c0b5136510de43b886707ea217221ac52f106e10d443b886d0af221cc420875d088a10dc2448aa6886b110c21a852f0ade21ac422c48916f120f658b884c906f1eb40e585310a5e152c06e886110aa219443387cf0ada28145cd8837007a20f44208755089a21545a4897a908314940568b1b119120f620c843d07ce290406389aa906f1eb43e7853110aa14bc430854b15a2272c4bd483386d610e421d47ad83461eb240ec16d0a462e24335866511261a1c40e47ad82da1eb440248318ada1d62412c7d70f9611343a1481d88fa153c18848058a4a296c18947c990d6216c427872b10511eb63e487ac8ff7213c3ad844d10ed1f260b6852504f61874444868b0c6622b42a7837388fa0dcc24047ad84a60954121816d0a62149413d861d11122594345863315162a0c45682ed0a9e292c2db84810b8e196c1d68969007a028c56247978b8e034a225c45708be283c565870f089a1bfa21dc8510eba112c21d8aa68e9f113421c84490e9d1e2e43b879b14be21c23b8c85d160e2142395c48b07de270c48e45cb8642259a022c83d0f920a6c022451582da265c4a943e5921614521ccc5cb06210e5e48489c6872b0b3c2a4438582de2cba0b2c3a902c90116022877086cf2e2c1404045907a1f2441b8797008a0f94395839707322bcc41884750f161eb44028845016a0e141b385d5103a0fdc4bd4045904a20cc14e81cb0a721fec40e8537008a0e523fdc83708b60a74395838510721e5e3cb87fa907305b412a8b270c8920de41b856f1081209642288058abe21021f2c39707320fec1f247e78766116c3f047978ae221023c5c2910f911a561d18b270905186646c89fb0615137e26f80908b972bdc28d44b98b1a13fc53d43b182c2268a1c2c83d107215b44204383836a228a1b4c1b511650d8e0cf81ce80d7062c0e4404580d6100c022890c830f0ba4186408d811a1252049c61904110246124819b0411023644c889480872e64021829b0ae21f02021cb990916010c5d44075887a233a039cb5906ae0e0c04883b080870b440218549089e10f40468369053628fa021c04305a201d4039836906c6152c182850b05360c0c4a284f28087010c046c48d1755010e02c82d10546113c2b7854909a60e2c1c383850316061c0c682bf0586041402185390799010e18285cb001212e402180c5025605ec049808c8b970c142e584fb0f2e09445a9878b133e1a5435c87e70f291e5e28b86b712121e5c51d8791133e1e2a3cbc7af133e1ea22e5c7970f6a20144258861104a06a44ba83a30b952eb61288a3a97570b441b68109031a0b0a5d4cb990536157c3ec4b9985361f5a51dc4dd1476271a5c2c13b01cd2c2e43584fb10f124de5c28494926b068c3da44e791261a9212ec5310f61016602c81f1126a0b3412e84e71731097616681f100b2097458548cd970a292212ec2cd126a07c402c8937124a21dc269825d047e21cc16688cd174f1eec5d1c2910fad23360f881a3092a1a5435c848b10da2e8c466887a974b229c46a835d05b20cc42ed4ba38d8e1f5a4dcc0b50e6d139e49284e6926f07c402c82cd173109763bf8937001226e4130825c97431dec0d187b6973f09544394b9d8f6e09543b14b9b8eee09544314b99830e08625cbc71d0f52282c3b14b0b830e084a02cc93500b124962788b0a80b3016449246bd842e13bc35e42db83620b6a5c7c7770eda1dd45c78778972b1edc50d87b4947328e43e74b938656112c1e64b91815a057c46e4b8f8ef62dac3c04b8d8872112451f4b8b816e1b2249ac2cd021224d25c4c0b50789280e0528a02970f14f422b85530a1a11ea5c2c4fb14752e0e0d386c8970304240934b7f82d600dc07545a981f216a25b3c88f13392a260c686aa94ef15d43eb4a11891a1aaa362c1090581133626682be8b9316f42e480d28bdb1b1415f42678342064c2c841718bda05c20edc4f904cd023604681da911b19ac34d83c7111a1262273c4ef09ce2a9a264c29b0efd10c60d4879e84d700dc508426794ee10c2034c26700d209aa262c4c9098928461d48a1091df2a244774431872210c259dca8316752d9618a8b66944b0e4451249ef8a622d9244dc39311350e361c689ee932b0e444ca4add80422b72232c39108c9)))) (q (q (ReplayFast.packedGroup 6 0x95458f4727853a1c9a21ac4350ece20163ec852f0fa114de3ec85310f9910d6039843505360a6439b4435886a14dc43b472f82ce24ca29bc43510f214c442d852f10d61df4039873704ee14944a3827b0c36225c29b88f307e620a450a884e8a6f216c4aa882909320c6c190884f079a10e42248844890b0b441708b29151e1e6a21ac53708ea2434402852f086a21b221bc33d12ed10d629b88050e4e14c442e843701aa1dfc39781a3086a12144da48058ade14da397c52510a220ac0d1832112911c9e03987388a6f01cc14e873900e60a7439d85310e5e14bc39987230e621b7c39287290e3214dc29c856d0e6a0954402872d133e168c44b89e113521264017831b06422d44393499f8a4a18d430d8aa3070a09f413d8a4b0152099a402c073053a1c642b6873504aa1cec298872f0e62278421a8805089a2d82412c0590d5916d6278844f0a9104de2da832880e7209443b8825026e01cc2b1887892fb13a45bc496b887a113c51f4137933e209409b89ad100d04de4128865026e213c292899f139627e430e89650c8e031c29980dd12d60cf44be496b904a269443b883b03960d044b589a2933310f42278b78826f209409b89a505261f52299c85b0a6621aa48ac5610fad1286084836c858b233c54e414185f60a2209bc825100e267c43b89cb134620941de887710d614cc42d886502da04dc414833d07460b1404f80ad0eb61fec4d8831b122a1e6c0a082e10942152426983e509250b16292827d0c3a259434580e71332191209bc8250a66216c43b816d00e6037413b852507de0b1448a827d0f36187430d88890b4a1a2c44b863306260e141868247026e0f341e8831b0926134c2a482e1018504de43b870b102a20ec1de84210ff6112421c811516f204dc26089590b8203fc34089f588d20e3423f49cb904a29820a0c825105221dc1de809f015a1d6c3fd82e11362152418d84d3146904a63fd83d0811704940948141011605ea4dec3ef172526b62b28876934b26b4039882510f215944128877134a158c4cf49a5934a26b64128876934b20943be899f104a09dc4038865128e268c0b682551009268e2b08870933f20940398878921b24344cbc55f0ad2219a4bdc8530abe21424bac251155d25ae29289f9111218cc30e8965016a148c0b689af12e624ac1868385062604ec1118508928705b4599830c924b06a40d187608bb70ce42ed483380b21aaa412c825053620cc48bc55f0fad2096419856b0abe2024419855f0efe20cc2b4855f10ce20cc2b3855f02da2094439491584a206a4402490d90d215bc43d483380e6269c419490b85c211342a48883879a13c4196483380e620cc2b8887a906701cc419887a808b01144414901808a249235ec0450d790166022805886db01141b642ff808a0bfa12fc04504bd22fe022894280ef011403b48bb808a0164005483380e6202c3c080730ade15b4434887502da209612a81a31009207602280590df11abe02280590d5d1eb6437848b0d45191e05a89728b9722fc2e544b5859e1e6a039c073088911ee07389bd0c890b1604f80ad124e1d6a097c43908922de2039c12f00e614c43e683f10f960fdc41287c4825f0a6c03982c50a62148c292877507e20fdc40e877280e711ec45e847b0fae191c23d87cb0f9e14bc3e882c50eca12d429887cd0f8e148c2b685710fa61f040b6812f14ce10842158b290e860b442a484d300e620cc3e2461784a2185c4fc4073867201ca23dc52f08f60b143d6481d903a1db2419c9150b9511ee29882c508f610dc323829b0ee61db4412c5230a4a207656d85ca825f148c5c486650d0e19ac2d38893016a0b14292816d165625cc40e892b01da120c09782591611191e29786470fa21d9e24586aa8c8f0b14323829b0ef615b43bf46478ece191c412843f0fad209632382c50eca14c423d82a70f821d9c21083bd0a4a1f3c0b68825015a25c44d246478ece14bc29882c508f6152c323834110660cf45798419090a25ea419c29b0ece0b1453447678a5e14c4162847b01ba0f344198767117622f62b787d691770b143b282a70f820d04583809f0a16152c3e7858302da24cc594832d070e10d42a481a9059e1e123b3c767058a0a6c2b7877e8ecf14bc29882c508f60f3406e88330682142c1968387086a06a429882c508f62c1c04f854b05360a5c2c187690eee1d840b68933072a1d9a419c6470fa21f1419c80d88c8f191c3d6c29b0ef1191e14d872b0ed911ee3ba844b85361f32162c2c5088910d61f88525160e0f3404f831b12010b1621a857b086a0b141d8c3b10afa22821d8c8bd10110b1606e8531086a0b1429788bb0f5a00f41de83a31216243448b83b11502209419880ad12d627d44af43b1858a14c421a852f11761eb401e890b0746243448b83f10a4a15c40d183b1102e10841d18475077a152c419843b12f61304198895f0c9e191c32485fd12121a1c505849908f6095c122831f0895245e16285310a4a217422683b10ea52436292890d07e22c1c1e6809f06360d34509864e921b14c42b8885c9217152c2988435058a14bc45d87ad074611d429287c10ffe20241f881a3121610842268747015a0584571490b8a4a287448b8b06917722ec40147ad8f5a02762b8809c8f5b1ffc39587f6858b14bc3d6890b058a22ee2b8886c858b) (ReplayFast.packedGroup 6 0x21c450c84eb0cde19c45bc86d913ae00543cd4089948a1b74449861f030e2b1c57d858f112901063dc877d14261c34385881510760be417b807700f205d407b80410112023c414812116d60ccc08482bd10e2286435e866d143a1e6a013c85b051e009c3dc407188ae2a32013c0d5093e009c3be875b02ce02e4215893301e621dc594863116a20c343cd82e300d70b3c1f0402d81e618c2013c09706aa101c04b802701aa053c24f80d500e201ac1444027812e127c21b802d01ea035414783e9004e10241a8862d03860a241718235047a0d4c49284530ab611c420c8123024a084428f8ba109f6128c4698558805b025c24f843701aa0ef407b815102e605d41f4802d00ee002c0e1828905ee0f9c229847106ca0cbc1af839d09021a3c44981871651053e0a783e68813035404b83e9004e0d4431681c3051208d411e82f70efa2ca44e58ac50f3621c428f84ed0b01101e198897686ab025c24f8437080e0d544bb4407812e035414780f702a205cc0ba83e9005a01dc31681c305120bdc3be8b29128e0fee47f818687e713ec34e43db88561d7a110c2210951025e14c8096874b07dc481421f8aaa2d8c2808a0e8403080424a4097851e2b2c04b87a5100e202c3b4880110060fec20484070ffe1fdc5d487fc812f025c14e8864812f2b2c04b87b90f7a1ed43b183fb0812101c3d887a90f5e116c1d9833307b61ebc190864a812f025c08dc29d10ed025e04b829d10f1025e56580970efa0fec204856d171d025e5658097043e23e420583a507f6101c08d884b103e2dac5ab43a582ce23e441d88150e16213c41483f310b6116c1d285051187293c59445bb9186061a282c79b059e29a2205c75b080e1d4210fc29d043d0fe64998b28843f1d6c0b3842b017224cc59480f30c621a14189830d08fa0924171879b043e116c479421f877a102c06a8a1716c103ce443888f1335025e1fc80f30236087c594853f05d209b452286dd1126187c3128187056e054407c8505080e025a282c8f9021e102c3fd8485017a049210fc8f9053a0b44519840a8237216c203884681e70fe4282840911e620ec40a870b142603cc594853f05d209b410f40f391e6116c5658409075e1e6c48782e301e5005607c819b0492181c443820701220a0400a84d3013e0e0408d85488703066c124845b0c0e221c1038091116a011c1c0852904de09c409585e10b36108428085bb0cb103ce0798236921f092454743af8e1a22fc1d785848a0b0ef414e840a87f32b2c1fd83f3109e285c2828b2905d214fc1fd83f910520fcc427833d01aa26b44878556935b26b436b450587f60fcc427886b0e1a1c2c40a883b01aa17a45d5879b0492066c11b82e305ee278c30c80770c5e18c4282807911aa221c45a828104de09c44a580bb0b1a117c2dc4bab87f61dc25d4c333143226b43374b93862e0c64408845b07b501fe03f8170971714fc136818714e204b40b882e9010a0c2a11bc949046d0f860c48236804b008401283e096c3251411b4b5985c22b8a4a4c2d10311009e013894883130a240c482be846f0a2415f823703912d461248312969310ac05c89ce9667094c5254b2f82aa058c2cb426784ce0d9a596c253007700ec4d44b2781722b2258fc79500b21aca58dc47d06e6108c3464b098cbe0eb257dc2ed15f5286622d8b2c871f0e3c50c491791aa19b418b89ef10211c0e0108025138a1c0a1b3c36704f51f9621c8916812f025c3b946a980b21aa204bc82f101e1bfc3f2826d0a7e0ba40c3889511560adc18581a1012d2b8e2a484ed0b0927ee44a88ab061606844fd4adb81760a022c7c58f11552b460ad847c918f0b4c16e82cb0f362ca412488c714892b2e14e8a60874b116c1d24a3f88b628fa562caa511ff23fc44a4a9d89f228b2548c8590c722a9210fca450dba224c30f8625030e0c2c4558895015202ec10f4a8f861618bc31888d5110e252c45a4a1394261ee253dc2e90c1e230c5224a6994be18dc345847d0c8a10843c54a5f8f3621dc186831305c6095452dc9d5025e1e2a1d2c1670492066c18988dd0c5e18c431b80b711aa221c34588b50902252c36483a5149529363dc884f147f0ecc4d84a33889a16142f4854908e6233c2724a1d8336092430a862f116a0a041858099813209bc05d8a90942f284c3ad8167017224cc5948877059e1e6c50ac2491499284e43b82e105a21e6c59489cb8336272a4fdc0a9043d272e44a88ff151d071e0e382f705111afe2728548835f06bc481454d82da01cc3b187b7173a28f42a686be936b214c2988846905b20b42988820925b24b443c425d80e609743de49b181721f8204bc097043d015e02b812a935b242450b49a589e20db24b5c96b0a91245e224848906d9110e1e8842108f910d6244896a80e701cc2218737086a0a543ea45338a661e6a393c46b0ab914ce3b8875a8a4b21d42988858888710d403984428a4321a4298885488870aa414b871e886b10d422187d4886b110c48b8434888701cc39387370532110a07dc5210a4a0adc15a80fd01fe03ec2c881e688871c9c40384350a66110c43b43af84ca05d41d7499f891a2de2221c0730e6e03543be82770ac221c44a3852504f6186c44485a30c66110c5bb45338e4e298429949558982265210fc15b043d252602080768e4f10d42af8726908b)) (q (ReplayFast.packedGroup 6 0x1c844e58718939b0a6c38f49ad968e051438cc71f0c070a6c38c402d802a22a43018717168e10ac016860e8c071c6c2b6873510fa18c444382510dbe1c94394860301e609f4140826f04e223640d3859b1539180e38d81a901761b7c39287290c06056c0b789ad137715b439a49ad84a221f4318888704f61b2451088d88c070acc36f8725061a05d431786310c6e115c46a8607110e223c345827b0a5214ac13786c90aaa180c4d685490ada134c39a825109f213fc0f58208935b1c943948421089e10f424183c306da0dc4260865493372bac475889b0b7d25de34784829293221c5b348a990ee005439b8865109e05b45338b2911521084215875b129206a4479879a92d718bc46a894a929321940b68a6716521d6c05a82810c3a22244b2863312e622b406382e30faa2524481447f8b9e174c46a86330d0e11fa479c2d115c522a600a873710ca213c05a816d0e1603cc31885d10d0a2bec4568313109725cc23e8b3b08b6171c3dfc0d308e309c423845038f7e10cc33e85950a76155c2aa845f0a0616f23dfc53d08ae155a18cc319062a203c4b3872486cb0de41b2402780421bfc32386de802b005401387d8872702a457c839282ab0554101474f963e1d52384c7d10fa61f345b587c488131fec20442038b72165c59c8366810f120c59d808706ce16f42db85df0b62040c08a8117016e0ddc10180528dab13741d186d48db324fc24d46d388be2b42238c0a908e11af60b78311010e120a1c9c0a9159d0e4644a86d314890d3e1c983910ab1009e01382ab069d1a7627d8a3a804f005401387ce8c5b116c5a040278c5a00540138764821b0afc08682c28ce3095424e464b870e13ca013c34f054a005401387a086bf183c3a04027802a0d7c01381a30d2e28445c642db85b6240a316c0150fad0e06244886a804f0e0400a80270ec9189644d8aeb0aa914162ac85570a7a226a23fca65062103461d983b701a10ebe4c087a8804f009c1a780150f9611fc22b845f0fae14141d7410d829204322c7c4fb04aa116c22f8311073218bc1d183a9114e06e2282c42b0f861bbc0b380b9126615b43e98255163a2374189826f04e2068431885930bca177c081811488ff00543eb847f075d12d612a84fb14a60c4223fc42b0f8e1f0c37781670172053c34786dd08fe15b43e9825507522c7446e826f04e22a4c4a544a9873a2732251c79900b21c221aac56d0f6d026616f82e10f05009e1a780150f961d0c01380150fae0a943d0845701320d540a681a3158a12762b687d286ab1f1c3e186ef056615b43e9835504aa278c0a289fd0c3218c405d826f0d9213fc27c8607090b180c32a81eb09bd009e00a80270fae02641d7420f85a207d4107896a8133068c15e856d0fa61f1c3e186ef10661e1404c869b138d009e1d787c70f861bbc48780270f0a20cc0a64471876e26ca013c53f0aae009c36e407d890601f408944378ca2200a20cc45b11ad102e272858488132b8c3cd44078106120a1f4c785128a1aaa1e7c255164219121d7c2a50f410266449861f16a209ec140816f01310e0600a87c08287050c181436586fe12721afc539069d0d56419878486a70a141a8c1b112050d3e00a87d4865f067c3cd42bd85d21efa133c4950a1e128a07bc8750ada21ea00dc28104f6126424a826f04e2006c07b4015853a005211ec8a9138d005643c8299002908de3228828846b13ec5d64211912a185444486210c662e2a00ac29d0029070e167878282eb0c34317863111aa221c4a5827a82e7071437c414f9126187c0904015802a2dd20a2c19b123e278a094c7a3148a1ec2013c2e9004d01061de848900820f42091c55b07cd005600a8864824303c41338271166d03c65638b2f061a2ccc18940ef86e621fc475409791761e72044c7710f35005600a880680d711344e84015802a025c4278089165214fc174806b01de02f43ad860f0c5e235452285571376216a035c49f012e2ca4174884f01e2183c31788d5148a01ac42d40f18252213a044c015109e0a3c3be8089017a1d6c0b388770f72027c07880f58c62221c047c9470501022604480d5011d022600a884f012e0224047c877002a213c147877d012e023c3ad816701e218c431b89090d16216c07a884e81ef0dec59f40f582ce116c23e8421079e0c6c4a3849881e32d4425a8a5e811f0b44519406b81aa01aa044c49f00d70fa419e83e707a20f4c20c834f08e2051407b40418e9e1d4200ac807002a03bc147809710762054385877d0f720104594853f05d20224013885b0dba27da020c28f0f721c343be870b102a20ec00a80ef013e127c035875b02ce0102035c09f120601643cd819b0502222431989e305c6252443b4015802a201a020c42b008228543cd806b10ed01060b382e305f20bdc18680770c5e18c403c88d50bca221c08c827d0502005c294894b0d922d8c22f8596804f09b4449861f0c4a27ec1864015851e009c22d83b30082031c078828707ba19dc337866d0ce2224c30f86830db2235c522887710762054385877d0f721d6c5948485057e0b040ee80f9002a20a41d7879b03362b6c1c04041804e116c14783bd008229343ad4041804e0a3c24f809710762054385877d14261ee40448b29008208dc43b4015907620543858089165221dc15f81dd125204241d98b6b0666) (q (ReplayFast.packedGroup 6 0x131202bc55500ae155a18cc3c5139e149c3ff855714360fdc2298436800b001418c8850882f09c43004319800a0c644334265917e099410d43199152001418c8015082e1f5c26482ed107e1c3c05a84df0eba10ac07986310ba203c4301864689bf02d40b68a150f3a0b8c0b68a6715de05321c5c03301d90c6600a87388123142c2c14005915200145ab80051092005439688a901220c640a6838b0e5e1d421c5c2e107161e4218cc2cf05a21e445a9875117221f2c0cd8318812300144248015115202443a884df0e5e053226fc75110921cb426f82e30bda1e445a9836c89bf1d44056860f0c62221c14081a309bd12862c784b48123001400a872d115202440a684a109bf1dcc14d87ca8943295442440918122001435444858c6e1a2c31788d506e6140c23e41978a7a126424a84db0b15024600280150e5a22a43c88b53032e0b8c17482ed05d61f2c0a685e905820afc084831903ba21244ba86310c0e043c0b6882f0dfe066c50a809109be081c05884d31662152403c844f11ee07e45504197800a1e444548197029a0e2e3e5829b13961dca0cbc0050f960acc00a80050e5a22a40cb831985361dca0cbc791109225d431888870c0e2d4c417880f0dfe066c30c84f909fe27f4487894104de115c2424005915200540028731032e2d741c582cf05c21fa4174831887171e5412881db029a0b443aa836d83522e420edc8b905d22224319887c832f00144548a05002a001439888a903b60b8c17487cf029a0b0415f80f903ba065c33f87551482142c3828813106a069c318831305362e6a0d3c0b50bca221c079811113f225742108427085e005c294826f04e215242c884d30715065e17182e9029a0b0407c82eb05da02d43ca825106da1d545208b910c2e0c4c0cb81a704e218c436685e5009604421b6c79504a20ba40a682e30f9e0b040848795057e07743828813106a16fc318831302d2292c233861b0c1612841b6844f053615243bb84d30121128626882be88cf27e45c1895c83b700540028731016a1c14409883511520c640ed87e911722bd429f826d0c2a18740b481570c42235433482b714da155c20a85c10c4a1a042338325120d0c66520830d0f9e18c4443895d0536068c3bb41db821e1d3c05a825110fa18bc31888d5110e223c4fc852b1296076c46c402d89d207d410a4027887a2e02002c8a9002a00b405a816d14ce053425082ed000a0b3c16883190ca618c42e886850626009c4b980ed1506020452585c70cde20c2329c0b5110e03cc4ae842b03521cfa18cc2eb05da05b405a83190c621744342838512ea009c4b98a8314961cfc301c5c70cdd0c6605a8887111e03cc4fc895d063210ac13786e30e9a1d0c39f8975034e18cc48885d30ca5001625082ed05c622a4016816d14ce053405a8015000a180c35680f30c6217443428313004e212a356c42b1061180e0b680b5062e285424e829b132516fe4438b12800b128417682e3115200b40b68a67029a02d400a80050b7e18c42e88685155e0e1401389731506095452585c70cde180c3a1466f947e10ac3df45bf816a221c44780f313f2257418c8a5d084210ac21485290a561524371874d057e259c26981dd003a1b241c5c5bf0ca9001625082eb05da0b8c454802d02da299c0a680b5002a0e2c318866f0ba21a141c28975004e25cc07680711506292c06385c7000a1ab21c5c02d110e2c4c1c543178cfe15b43cc4005862e001450c80d28d5b19fc356451987522c8c28c84828d5b1e1414482bf05362bb43b084c1006e1e241c689fe8a3310842a885190a91194e506860385361cf21c5c4a105c622a4016816d14ce05341c5867f0dd10e2e454802d02da299c0a684a105c6005444783190c0601e433f838a8b7f13e42df438b8f0a17a40bd838b053624921c5c929021202d413b894908421524266878f0716194a301c16d14ce053417182eb05da180c33fc5b500b2275c49481090cfd180e0b68a67029a02d43c687850b820afc0ee860303460a6c3b04603911e2974443894904fe10842148a2d0a52152444d84d30b7d12860168015082f05b405a830d067e18bc31886330a5214ac137827111aa221c44785d31262155c4b3895d0632009c4b9845f003a17120fbc4290742120a062c89b0c4a1414123847715ad015e22f889a805b22a400a802d0e3e0ba40a68057059e0b4438d8717168e059c50a860280af1c7c174814d05c61b7c3928729058203e402b89d5018a1c5c5a38167085604542f385e5111218c40908602818b16d4250405785d2053417182c101f21c6c02b8717168e059c21581150bca18c4189856d0fdd015e38d871f05d205342b687350c061c7c17182c1021217a408780f9057e077436f87250e5209dc20b80bb018a1ab450a800903f607dc0a8804506da015c03b4417833609441e483850c5e18c420b8607110e082426f827b09ae2a621e4c19b04a20bac1768a4b0d9222d430d860b040e137c598402d915200540168721079226ea397cb470e5d0f261e489cd13c10f265628718805b005436f87250e5222a42b68735005a1c5c5a381670856183c317863111aa1794443888f02320a0413e80170a5214ac1378271129615541e4859b08ae13e41be8658805b005441288a9002a1c6c4d68717005a0b444e8402d802a22a438d802d13a3) (ReplayFast.packedGroup 6 0x3e40b6808301d61d6c084858509d62de40fd890281d70c4c47d8114810720ec2dc8815148e05fc481407d804e0ba403e842108562ca43cd88f30eb501f6116816d0e16009c17582ed05d20b8c094883b0faa2ca43cd89d516be2b8c07c841b133211443ad836f015e1614285828d0efa03ac041815d0ba2174c2f2868700f9020e2e085b70cbe16c41d6808312ed03ae057883b02da071c5a740838b4e17ac0558053022501261a28057077d009e2c280270eb610ac11680af0e1620ec0b6850b00921b7436b86db1126169c447868b062203b41e586d309061af40098a87068a0eb42d7865b048616da024c50b004e1d6c215822d015e1c2c40a883b02da03ac31886330c6e223c2e9868b079603b403886d30906020c543804881d7009c3ad842b045a02bc0b68129062203ac34786850b4e223c48480ed0796253c4d08adf064a115c2aa850b0e16205410f836109861252075c75b14b205b4188842b015e1c2c41d807111ae106436984830d7a114c42d80eb073e0ddc54388290cc219ac45385a70bd6039c08980c70136040c49e85dd0bbe21ac32185bd066a089411040eb82da10ac24186bd0da601c4285870b102a20ec1df896d01171df402ec28d0fa901261a283be804f16141168ae9025203ac135842115c6009c3cd88151076108c214822d02da1c2c08780150116155c498855508a6117c456862f0c6218cc31b86210c0e174c34582b9049e01d45948049098628b432a85cd04ea040413980d30b2202cc4b94049841a0824024807b03c6078455580ec804f14fc2758549165213940848b5f05860a3411c83030286019c02e8026811710840b68341064210340d785571262114c42d83e7011618cc456407580ea1afa045c0c70842174c073809f01160a3446841af8a4e1524269849b0d3206bc3348ad305090e0618a849a84d708b4574822d01d604a41c0826b02da142c03886d3090622b43188633111e174c1e183c1150d0f0e40a834f02da1c2c1df808301da0f0604f81af05090e06116826b069e08b40b6870b021e01c4369847d09062da41cf8815115a18bc31886330c42223c1c08b290a7e280c19083c30b4214ac0804381902a114c03a84eb16f2221410f838081d71df4116826b045a05b4385812908ee18bc31886331126188446a89090ba603ac262842108520ae450683c10db10ae640a850b09be114c2a48ae309ca1e6c03a841f165203e429f82b90aaa078c1158a0e89bf2a0c2408557075a14ec58d865c898b08b40948477112618bc46a86330ba603ac40a816d00e22a0c385850b0da6120c26f8253098a0efa26fc22d08ee18cc0b684830da604a4449862f11aa174c4c780eb102a01c4541870b0a16131454d83be898b0dc41ba85a0877f0eb432e865b0d1a16dc29d8ac281d705b400a8341007a2d3c20680eb018e131423e83bf07822232262c45308b60f9c42d4477915a08b221bc1470ec504a600281290ec6051c21b426b95fa1a3a0a3c29b0f4104a611680050f6605b43d586eb039610dc0a3856d173a1edc189859d0c5e18c4319863711aa17942e9868b02520b443a080af0856057420c897303fa04543698a4b01361e5a094c7a9029a04a429f82e907ee2e542ed8556838f02bc2e885d30bca223c319811907960c4c1868ac7157e00641be824915cd051e21b822d039600143d9816d002a071c3a080af085615b45ce87b709be07f417182e90f420534160855b0fce1ec41fb865105821ed41f08937028e134c4ad41fd800a13143d941c7886e08b40e580050f661eac3d386eb0ada2e743db81c7084210a421181fd05c60ba417682eb0f42053433f854909a6133415f81dd15da0a24063826b143e266c35b41fd8f6e072c5ce816d0f561bac3528a3d0c5e18cc3d4866d11aa263c25087b515aa07f40e781b5096213d41cc84770ab107f6198833914321ec20e3c015000a1ecc116816d039610dc2b684df0f6e2e7426282e305d21e840a689290cfe0afc2ad878309ba24dc3da89f3169a12240e281c703f9137e3db8b9d0f522e5c2fd8980898b1edc0e58b9d02da1eac3d386eb0d4a28f431786310c6e1ea446a888f0d1601c4241847d073a0e841d4845b0b1e015c3d887b515aa149c1fb833913920f0a21bc0050f7108b600a822d0e6a15b418cc0150e6d08b60028319002a289a002c0051012001426f822d000a140c18cc50b0b090bc62788a50845b08b400284de845b001440384c5002a001439187fd1002257430d88970c3a2594116842b0e8e108c2108319016a1bdc3fa87f9141a10dc3ed82ef05e2144c2dc432789f21952116c00506321ff440384c5002a1c8c40080b51292174450686d70d6e1a142fa86f70fea1fe458b88b70fee0c9c192822d0b7e19ac333861f112e09fc53186c9092a2e1c32a45bf900e02d437b87f50ff229744ce89cf0c3a186c3ff889707ee144c4b881590b71137e2bd84de8b5f0f2c24180ed01062a1c1a283ad007e16bc32f4319800a0c6426f850383461316262876889bf00144034319800a1ff4403857b06321da440384c585361f0218cc801002a1c8c05a880712ba1874345861511aa19a418c842b0e8e10a42108a5d0c36225c4b286f70fea283402b853f0fb610de1688a368633297437b87f50ff20f1429385570aaa117c27f84f906320e343fb848302d6))))) (q (q (q (ReplayFast.packedGroup 6 0x9541858631110e0a3c3dc80b9011d0866071873683fb07d408640a981520486138827c81eb145c28d83750755006600c8052819307e407187370faa032406ac2990ef903461b3814304f9033e30f85eb06ce09f408880170d910326071873705d22ca43ea828f0f7220ec38588150e1a0b8c0248475019e1d6c223892905a2041415f81dd074a01dc03c8a4b019218c444387ed013e02ec4db83c90f35033e07187370faa0a3c3dc80b901ea038c385883b0e6e1f5414787b9102a053c33580b904aa0bb4175812101e20c4c30a85c702c607cc06a80cf01a2105a0f9c52703e50356071870b107609543ea828f0f720c4c0b188150242186c2d1814f01720b8c0fe885b01aa0da414441fd81c620ec38582ed05d616dc32d86c10cee19ac12a83b3138a0f7453f83c70aa207f41c783430a3507f636086a704aa012423a87dd159907e6071887683e729fc57541e382be02bc07341df82d20964188407f803e01fa071c0490ade038a0e6c4cb091d015e0ab805682ab224c30f830b061a0964123815481c72e6407141c78e7a1d8449282511721064650d88d30fbd038e024856f01c500ee12a88930bfa053c01d80c8829b18bc31888a71212129c0e6849881c7038c2bc8048826704cc0b840e38efe21cc0c88ba701c605320c0c157156d038e5d381910efe038c439411383022ab2071c7d7107e205c38781a305da0bac17180b504aa257408980e30c2a186c34d8a4b0b72168c2898ab30a7a0ed4474419d8642193458041918e720a743eb41139126044a0a6caa30c62221c54f41498d8a2a9a071c169157e00dc31985d3131e077c0714143803a1b22089c61f157e27e454a895c81d722ec3ae40c984aa2b1c551831305da05c2062c251163102660cf84dd126d015e0b485b88093009c43283050a96009c1de8005043e1eca013c54b060a0ef400280570f72152c18283bd000a015c21b83050a9600541de8005004e015c3dd80eb0e3a01243a080c5033e0262062c0570a960c141de80050f76005438e802701d6072c0b687ab0f4e1bac2b687b7173a1a9431786330c6a07f446a85d30cf6108421184290166152426981951486107451680c50b36029406489628093043c057842b06be07e402440eb8e3a10dc17487a305da0bac0b687ab0f4e1bac08982d1059e1d043c180af0856071c0ce8249032203ac50680e701362b740104113833e044a08fc16d015e10ac075411385c60ba43d18783128a1bb202bc0570116047c02b811310ee050c16f81490eb5050e013811300ae047c182854b031e21dc142809f028610a4215842103f205b43858585115a18bc31986370c4223542e9868b12d20ae43ad414383f20124456411f80ae152c182831880af0a441518765023e0a4408983050a9600541de814303c6053402b821c83c70b2c0f14143823e044c013818f050a027c0fc8ba3052222b40a1849c823f0c142a580151445011608f843d008a24040f98218844323c4322421d843a1f5a0f1c2c902921d72089c2e91652009c089808b004e0b8c0898877065e0b2c5b9411385d2053415182910fae1d9416582e3033e044a013c54b060a0ef4013402180421722094c2e911762ca2013c129000a009c5d340b381660e2a094c581004f009c09481e3043f0a443e741e390ca009e094822d002a009c16581e3029a087402bc42b015e0ba402b421d85be1d0c14d820f8596151c02741e38252009c11682df0eb60b4c0a4c42b015e015e0b681e2804f009c116812900ae052417182e9029a07ee15f8291151105260b68149015e10ac0f1c60f035e01220ddc2a30ec9050e0b6809f0c66174c07386370d1607dc0388a8b0c5e235402482a30842152426980c7069e05b414887c30eca12840628a3d0fa203343e281bb0f99012631b868b02da050c0244149852212740b68251062218cc2e98a8b0c5e23541a7863112120a8c14887430eca12843e88435146d015e013812900ae0b8c174814d02270a441f44057804e08b4094801500ae108408981e3029107e60b68a0d04a60c220f1c2b30546013a0a4c14d0ada07e4210854909a605b412c83a9061d044e1168129004e015c21184290292078c089853f115a18bc318863311aa223c2e9834f14de155453684f9157507e625186ac83c70534148842b0f0a20cc3a141498252009c04f82910f0a248c35540578292015a0d7c6330c6e174c345840701d905260b6811304b20ea44c54101862a004c12a889b063a00fa02bc16d02020534456862f0c6218cc31b88d5111e174c3458a8b022614fc56f845703ee2af402b414388be1b4c56f8685111e2682080c1430201012624180710c5e18c431988d5111e174c024414385220a8c3388764820305b4188862f0c6218cc31b88d5111e174c34586d3090604041d4811385221272080c48300e22a2c024809f015e044c148828502020afa024ca8b069e03b41e589a1150e0c54024411380e20d3c04f80af05220a1455e8113093a07dc3124113843a0c0c0a482c302031e14107874280fb0a343be4027804e0ba4171812900fa10842158b290eb62d7c2a481090815020e0068b3080fb01f4116816d0e16009c17582ed05d20b8c09487d516522d7c07c828d0efa0924041807902021d6c05780ea82030afc38685e90212161403b84eb03f22de2041c2bf16be) (ReplayFast.packedGroup 6 0x54080809900e202143dc803b0efa005c039854b060a1cdc00a840108ea20ec385881504aa01fc481848b025b1b04353869b0a16152c4358b0b09760d7428d84a9093100ee0808085105201c43dc80730a960c1439b80150ae621c4042877d00e21ee400b80730a960c1439b8015020210fc200847510761c2c40a803b0d3628ba080c08510ed01fe17582ed112617f40a7807f0625005e042884f000621c403887b900e6152c1828737002e0052042c071010a04cc14e830500e6152c45e8014810b01c438c871d0a721ce44f881cb13c20404398807301c61cb439487250dbe1ccc042844d0e2e053c34d86a70d82292424c837b1376059c12a84fb0a22237442281b7014e02dc59f408580e6038c042872c820301cc071872d087e02160e589e10d2d01c6038808481a30b6c3ad40cf833e137448c89e281930d1428e40998ae621c203fc07f03a9024e3dc808581921cda038c2a51445005e2b98876800701c403980e30126005c0428b290e1620ec45c8a670a7e076c136861502be055c31088d5129a0adc53685550aae105402b84f9000501c604c87b90f420a6c04c87b901c614bc3da854b04ba1bac3d587a7012602142858b9d0ec6033c3d9816d0a9a1a9456a87a90c6218cc31a80710c6d033e04c87b90ade04b2049c01705d22ca2044c1c10511005e04c809300e61ee43d0829b010a024c0398099025a005c3a087b90ade1ecc0b6852f0f6a1e842a5825d0112142c5ce87630a9a0c443d4863107ee242448e82870dc209d43c140938112005c04c808501c61ee43ad80b50ee208943cd4089802e04b404c80850a16152c171808900e614bc12e87b90e821e843da82d1058215bc2ad87b3053615344f987a881130b8c00b812d0132021407187b90eb602d416882bf03ba014c3b8879b03521374049828080a70944044404b826a026c0104017827202140578099019e01cc07180530c5e18c446a888704fa14a400b8a1b16e9005e04c8139019e021405780530c62221c13e826f0a5202a44ae85e5112601cc071883b102a1c2c0af812d05660b8c025879b059e0afc16081dd01f2044408a8017085e109c2cd865909f213542e1404b85da02a4057815f08ce1774525804b02220464213810280a702140af830d027202640298073019f051c3dc4053810a057c595831301c61c2c41d808501321ee440a815f025a0b8c128879b059e0b0407c82bf03ba069c2e8825914960214057815f019e1b7433582ed0b821a042dc85b30b5a0944024847503e603b4073805314f200842a9847104d6109c0804053815e0ecc4838a7f01a2004c029892e8273051404c812d010a18c44478139010a026406e830505610516042809902be142c0a280e300e62e74189414591921df209cc0e30a4601cc47e81178ade1eca089c2bf01eb13440c6848e813303d43ea8099037503d6148807d0133026404282550a9603d4024852f100a14dc3e186ef0f8e1f543e7816d022e28f435287c50c6218cc31a8637096601c61fb8339111e24242e9898f0cf61a2c05981f700e2290c34685ef0226124c514849882270c6c1ad8357005e0e745428112822f04b404c80f500921f3c08b874305be1f5417181fb0579045e042852304aa02bc47e87e10cd6153c27340f5813204b42b787d48133045c0ce829104aa21ac04c8a2b16510266148886b0e1a051402481a507ae04e417c82f700ee01e441d88150e1611d412a80990a6613ec042825502be064c188862f0c6a020c33d83350c7603d20d2c29110d6051412a885b034a026429941a5810a09540af80af0622258c25a862f07b2020a09cc139025905160a2819d852229820cacab5022617c40c04193815e0c8456c819d0ba206540d2888f12121a841e34163969a07144898288828b0ba4594812d05c604e61488255059621ac04c879b128a2bfa096c1f9025a01cc3dd412d8fae07e408bc52f05222dd2042c08500e6045c09687b902670a743d0412d822e04b415287d4825b0a3c08bc0850e3e01cc38e82910e6d032614787d48177027c1a9408f8596058c025808f013e0a140c7824b040e134c0ee85490586108407c8116811f0464088842101f2152416184d30415021604280e30fa902160648219011e04b4042862f0c62188446a8887026602a40718b290e16205429f826d115622542ab82b5056e02ec0c18138810b038c064804908ea023c096814506160964123830d16521c2c41d8084828b05141508218825b086404780c901c604b20b8c2d1059e1cfa096c75b051e1ee43b8879b047a21f2042c171010a14fc13685570c4604b20a2c145011e086402484750192038c594877d0e16205441d853f051e1ee4552821104da18bc31881930342188446a8887056e155c054813982722542099c0e304390216186830b010a04ca181c24d013101ee00f807a810f088c04340ef950603ba164caaf0de9034618a80d080eb0b4403a41af82d606ba15cc2d1062d020e29783f280f701ec041404585c2011213ac2d10cfd09ae138839284730b842da402d859e00b2116c3890659051604780c901c6086440a870b0efa1d6c14787b90ee21e6c12a830b0c62221c0548633131e066c0a289fd0c32073c05d826f09f612e2047c0c904320a6404741c38596070a112c87d0c62221c588421d851e1ee2047c0e30efa)) (q (ReplayFast.packedGroup 6 0x25c007854b02462ca403f825d01c60ae43b687a91042207c0d1839110460ffc59e42f78c72061a16dc54b000a1eba163c1a313da22c215cc56d00fe15bc16282b90eea1ddc1d1845b12850b163db886317420b0e0b683fa857300f415c82550bee2a92150ca910f6101fe03f822185221f1203fc56d00fd04ce0b689d280ff15bc03f87750ef61ddc22d8a4502da088203fc56f00fe00f415082910586063c338813313110b0e06082df05090a8629f8a4105420c4431788d5052228e2150c2551736216453d875880ff0b0c2b7807e850f1484071884880ff15b403f828701c61dcc42382a110910b0e2a5882d01c6207a147c249130e1b3a143c07f01c62132091c56d0245099622d80ad0c1e25ac19f41578f521d2c0d181a68247048c132856f0a9609741de81570eda1ea440d880d0df62084413882304aa068c22d816d0d4a2e444c480370909055e2a581570ef621643db8863007a116c135890f0fa6113416885e90f32152423982c482af152c12e828702ae1dbc3b587630eea1ddc22d816d074611fc32288c5006a1a0c34786850cda235444989091262156418881df0a4e05a6287849507ba066456e41578a96097412a803d051e11342a484d305720b0c0ab816902da21543828813034626a42f985f5131e235448486b9166a298c28b831f09fe119428242c3807a09540d1898885731ec43d982a188b605b41e7428f84aa290418886370d1606543d88b6d0f650a1e16882cf14820a1c0ca89250eea1cf40a38776850f0b0c0e142658ade0a443b287c50f9a1f3c0b6845b079e1272091c54b060a048c12e80e3050d048e2a582910a6e038c3e54041812e003c17480411651045e0568a148083037402082a3022e069406cc3f1053603644f2833c822f010408b829b0f89045e1718041022e03740918309093a089602186aa828f116c05688c10502187430d868b112e12041a2849882470104151814705d60bb42b6812305361f4a091c56f0246290414d87c70f861bbc3e687cf08b60c3a0a2c25106d9048e14d8742822f152c151828e808303740a2812300821db43d480730346038c40f83f10ada209c0c0825504c9010606e814502460bac17181a507e2152c2b68181022e0104112418196e2113448582d1001615240c083cc844b15bc112803d032a09ae2b68ba112de1d62112c56f0eca1d8408082cf128a0cf4256821d93860a220cac255007a290448d404187e22dc40ff8041089a0b440058549079a15b40c0c48d0c9501060d483f10082264c1248b91106101060d4825117221cf437187490e9a00f41818b0104221d5c2fa80410302221c04f87ec822f1e843b187ab0dd6045c01e87830386251413a856d13aa123c3a087b7173a127c46486330ba6263c0ca41a58a960c140d2807304d506963d7800306a9048e171854b05222d7c468856f0a72048a0a2c2eb05da0b8c06e854b044a09740718145034a1db43d4881f0f8a068c184856d0e96209c12a8b90834b152c12e80dd05420b1c0d282b90ade0c243e78765043a1f320d2c2db02da0bdc22d8025034a1dbc3b5873d0ada1dec187c6450d1e224c30f8385040506960d2883910610bde3ba81a50ea50b6e17b81a505b50c2613a829885ef15bc3bb42db8ade1d52163c54b051f097414742a181ba1e843b18783038600f413a856d05821d043db8b9d169a23241c18288828b05143b287c5007a08440b6856f0f9d05160ff854b044a097407182e301ba05143b687a9103e09240d1829904cb2e443a54117822e05b4161414581ba0b8c0ff82250a960974132828f05320bac17682a102da116c01282c3035205143b5873d015a2e444b78281049e187430d868b112e1204077834509b2126a0a2c03d02890b0e3b1803d04210a8606e82e303fe08942a5825d051e0a642b78777007a29041084299889a0b444948549057e2d342668aed05110a3e071854b060a0a1e3d7826b8ade0012132c775007a08440b688a2844b0a443b287c50f9a15bc2b6821f0fa608760b6845b04aa2abc470864484330b1c5b94097812e21da108c19f0289082e11683d481a31e6c0af80d081e300f407841fb82be02b449941f988a62bca0d0c073000903c60af80ad12de175c07681a101e107ce00187d282931ebc12e80e2812f025c5cc877e825b010c0054097974e20ac0078085034600f40f9886702da0fec4b78b290fae1d740d18711025a0b8c4c48249012d04b60d1827713222e7c3ae81cb0e222644124879d00b20b344eb812d029107ce007803d034625bc3ae844107fe17e20edc9e7150106ee14d877a83671d8445d873c81e3174c364863301e1009654588f5004904b60d9812c834f057c056891f0619069601e819d834625ba0c9c03d0ba619245a788e7069105161248990827309544af89830d4904d62408689069504ce0b687ce825b13bc132410187e21d12042cba700e6038c428407f8a9626d40018524801f003c042873700e2251c3be82990fa9003e04287d5010a1cdc14c800e80771c3411a801792ae21aa007c071010a1ee4039854b060a1cdc00a8101013201fc01d80850efa095403887b90e6e005c039854b060a0054200890302fe1c2c40a8aa30c6218cc4498887131e04b4140827b1166075424f827111b208bc011800f14f901fe03880850f7201cc2a583050e6e) (q (ReplayFast.packedGroup 6 0x1fec03a40bb857e06342688aed0439026e02080530f7201cc04b854b060a213c091800480ff028c04d80e680bb010402987b900ba04d4594405d8082014c3dc800f012e0b443ad80ad02be0b3c3cd800707ae20ec0d48145050221c430e861b111225942d288970c6615cc43288ad1722039c175824f00960444102849480a7010402e8133077a0104414800f0efa00f403f805310ca05b404b854b060a08443cd80bb0ff62b8a05dc3050a96003c04b804100a601fc099886502da1df4414803d04221e6c0a38b2914b218cc2e980bb12d1051e5718439025e11340fe407580ea1612099c04100fe014c414800f109e0124291877d007a21940b68321111a169c2fe8969013e0a140c7835103aa09243cd407f8082025c16e879b05a6003c414805310ca05b403f808a80a7010402980970ae621c4001884f000e03461f6843f079a118c1c3854880ff00f414740538082025c386800b0132010404b82df0eb60b2c59482d3001e25fc31788d513d62822013c2e90265001e020885b001e001c432816d1186010442d800710ca116c007816d0a9624b4013830501a21ee4002807f1052025c0298157030221c40c8879b0f16098c09787fb005a063c0a34191835205d20c0c19510c9055e0078097008220a442d80d10f72001c432816d00a6152c4968305000a01fc06e82e30faa0b045a6808910d62dac0ab8a5b0f35055e02088290faa0b8c00780dd012e216c06887b9000e21940b6854b125a0c1400281ff0352051c14c875a80a70b3c168879b0eb606a40a34007808203443dc800f0a9624b442d882910761c2c40a809700a62ca4174853f04da15cc43880d902ae18bc318862111aa221c15a8a6d0aaa22ac44a84f9014602c40cc800682af09b429f82e903be29d418582470b7217040ab81ab033224442c68615077618020abc53f05d2225430a861b11aa225c2aa855714c6143c2308659063e125a06cc2e901b104d6136853f05d2003c020809703f61d6c170879b0352225430a861b1112188444b8633056a080418541098766172c45c40d9835223fc43e405380821f540208829012e216c06887b9026a213c0ab857310e210fc2a484d30e1a20ec385881500a603643cd888309d213c42438b7907d604243ad81550d4e1f7c00b40d98352167c43e4053808220a404b885b00fe03443dc8135109e055c2b98871087e1524269800f10761c2c40a80dd05c60bb417582c1169a022443587df01b21a9c02982590c3e080c3ad4157812e003c02082cf05a21e6c3ad8145013104d602080970247000c04c40d180fe010402e407f808220a4007885b0a9624b404b877d007a01fc1de80d110ca05b422d8123026a1ee44a3896f07f61d6c3fd8b2905a208443c54135801e0104068886502da025c2a5892d00fe0ef4414877d007a216c18288c7026a2ca41748a7b051e102209ac0410efa03444328097001e05b442d88c71052152c496807f08b6048c438803d02ae0a3c3cd878b09da04bc244845b10521df401e870d10d612f419986750faa04d427a839d0a3e275417c825e82af025c020800f10b61c3406e82e316be1f545a68157038a002a0abc09700821df4007816d118e0f82091c00f00821df441c882881a3025c2b98123165214fc174854b008224b403f88290efa003c01e833b10b621c425f825503220b1c43587b902ae278c068831082af18bc31988d5131e15544ec81d28247025c2a58041125a01fc21f88290efa003c01e885b10761c2c40a81230f72251c4b7875b05a215cc2a4887109a6095458085f30bea263c33689090d72125c54b8a630a2e1474191831f068613fc1d38add07bd048e04b854b008224b403f843f10521df442d82cb0ae6152443884d304aa2dd406cc7df09f61ad203fc041012e213c00180990091010600780dd00fe060406c815700fe010404b800f062e15b409141698f421f343e782650e85048e091829b0f8a1f4c2a5829b0916097422586b302da0e8c22d864508fe1a0c34786850cda235448b8893121223141a78a390ab21e840ef83110a4e00d40b441238536048a0cac3a31285060604b81a502af0a8c03f41398006055c071407f812e15b403f800f012e010409c856f0a960c140ca876300e600141f8876d0eee05b43b586e50ede1dec1d181db0e7a249c0c0809f07f1076e039816d015a069c0aa8943067e06ac34786dd08ae14a43648881064e15520cac139001e025c020807f0ade06543b9856d07e224e439e876d0eee05b43bd83a312fe250c319863708a6192434583e313020cc42108b0d068d065600189928273025c2b6813883271ebc03982da82af01cc1aa4139801e01fc0208097062e055c5948139058a0ae40c987a91046068c161419387e2095401e8195124e027c2ea82c70f6504e60f9822107e224e4520803d0272218c3ac860f0fd618cc06389dd032504e606e821f02720a441988a8082af076c15c83f10302055c01e819504d61eda0caca4104aa0c4431b868b032a04e4322833103f106560ca87b285730ae418c830883b703740f983f116e20a440ed41f385720c64426829103e50c6601e800304aa1bfc40788490d4a05b41d189850c6a26241e78399063e124433d845f08ae107444d43178ade025a187c1f30f950c2641e87b68573207c001882682471c243e7407f8082) (ReplayFast.packedGroup 6 0x19ec34582030a3203b204bc0eb000a15b4007807501e205b406880eb000e03c400782550d4a18bc46a834f0c6e1a2c31a867b0cda05b404d849f0682290c067845b13de24c448b8373012e0cda067c0f1000e001401280eb001e09543528631121205b403a84030f62033c0d1844d145d03c604d8019106d03ae007809b01ba0b8c1748b290002058c16040cf8f621d4c0d180ad11b9026e00c8005004a15b400780750002026c06787770eea1de428a877a819f003c1de80c502da033c068c8590f6e2e8422d8174819f152c12e80070682003c12a86a50c5e18c431986350cda2354484898f0cf60d3c067895312622e4c49a853b1566065a067c34f1022215c3d88a1b03462acc5218196818b003c4318b9b10c21ecc11a88cd03461e542698ac517222ca43aa844d0729026e00780dd05c60ba459482c1169a0f8203ac2910eca1d9c03a40978a7a2b9203ccaaf11be082203ac0050ada001c0128403000a24e40078291003229043e780570f9a1f4c3e8845b0969015e00082e302260af2012c019000a0c1401282910272064a012c0050ada0c3a00cc56f000b001c0028ba30f7601cc07188510efe1c441fb8019021e068c34b8053087500660038005004a2e8c3dd807301c62144007886702da1dfc3878817107e0fdc3ae80ad142a068c564814f0d2e2e440d3861d0d361084121825305da169452484990b7204641bd85b30031014e246800a808303740614005804a219c3bf8ba30f760c142a5800f000e00140d1885d07222ca422d816d0e1e205c41f8711080605d417682eb0136160c3ce850b01d6003c0b680070682033c4b740258efe15e44398ba30f7609543878817107e001c1a0800f03462b145c88b290eba1abc3ce84dd0d262afc563830b06260bb402b85b700a6196c34d86c10592125c1b8851c8003003c06e8305008201d4000802505360a8c09c854703262c1c04f87cf02da1e841fc805d85a2030a012c00700ea0004012830500820fdc09c81930ada01e4007805d16520ba429f82c5115a18bc31888d5110e23b404b80730aae114c1f1833911621de204bc72b0f690176007816d000e0b3c168872b012e01743b0873d028a1dea04bc1c30f6a1edc4ba8af709f6031203cc097004b001c0008075001e03742a582cb16520ba429f8025052222b431788d500f22a0419c88050aaa1f4427d849c80f3003c06e820f00e90096020800f01ba01d416580010eee151c1418b0716f5000603a8041000e0d04007854b00f2072c068853701e21e843e7816d0f9a009c22d8b29004a1f1c16782d10f0a05a43a181a905da0bac056896f17220a04040861d0a1216e42d2868b00020134482887f0207040c08840f1854601e2068c29b00f101fe0138b2880f301d403c807f0f42025c3b2800f02da034417b8b2881a305b416782d10f0a045c3a1407f80ea010400782cb165201fc3e74079800e01e42018075001e0a4404b80d10ada03c43ba877b004e2ca416782d1038d03c6007812702da0b3c168892501e2048c12a8b91013605c2093cb29004e0a8202ec2cf05a2249402e81238f32045c3ac40f18f26045c3a940d1800e01e41488097001e05b41de807506821d8c3d887ab0f4e009c22d8b2905a2070c3a0819f04920c4c31886330c6a18dc48485d30cf61a2c055887f06e615b43db84dd1486162c24b409780ea010400787770f66068c2b68b5d17362b145c88b2905a21d5203cc04100f200162a5830504ba001404b4079808201e400780750a960b2c1488b290a6e009c0718846812f152c0a440798a960a1a03acb9900ea01040038341001e01e42018ba700e620fc40b870f10ce1dfc439816d034612dc1fd8b2901a20f5c395886d012e1e74166875d034e053c5c882ed05d61a6c35382530b72292424c81b90c820dec28084e2812f01cc50a8b51012e084404f833107a60c6c0a640d1801e05b40d183fb16521c3c40b883f000e0d0442e845b02ea0bb4175809b0f3a0b343ae819d019f053c01b868f0b8212041b98b088137116c50a8b51013e18dc3458442812f068c5a882110c6200bc4848a3080ff009c3e640798082152c18281a1174d01d62a58041060a0242020c56f0081017612a8b9102e208d43ab4041973215e44398007001e01041a0883f102e1c3c3bf81a304aa2b145c88b290eba0b343ce84dd0d262a8c55f8ac705da16e42e0865f00a61a6c3608b350a3a0dc416440538346187c2fe8b4504f6195c137858c808315bc5d34035961a033a003c00f00822054385883b1052014c3dc807300ea2ca4174853f04da001c432816d115a18bc31886330c6e188446a88870ba61a2c15b894d14de15542ab803500fe131c1158457144a120c02e8183112901762838591085a1952003c041012e026c02e800711c6027c21f83ed079a014c3dc8075165209b429f82e9001e08b40fd827d12661d6c30a81510b52049a03ac09701360ef402e804100a61ee4003882910761c2c40a800f0a960c1406880750f362b8c3fd80f10a960104182800f012e001c029805d0136034403a879b15c604bc27485850a161ee41de87fb03ea1134224883b0e161df41318215042e063c02d81a7172201e417682eb0c2101d602080530f7207fc0078097000e017404d80d110ca05b41de854b060a06a43ea80bb05c606440d384530eb6)))) (q (q (ReplayFast.packedGroup 6 0xb8c04180c70512157c0c58902804b05b4012404b800215845ad88708093026c024855f10b5012604d804900ea0b8c17382e50ac602ec041855f0032219441d8aaf02da18c431985e50ba60a343be80a50eb602bc21581e3022a057402540a58abe158c4328019155e18cc2e9828d0efa1674414816d016618dc34581f7131e18c444786070e16205441d810f05be030c06380e713562dfc04f80a500f6165c1428a070b22063c3cd81e1040d030e2b1855f10ca142c14481b501860dac2358727127a2b82061c2df0efa07dc41d8363039e074c3cd818f006e08e41428b79013e130452e8aba8177157c4d1409b8f7602663eb829110ed025e43380898ad221da024c04900eb1ee402bc55f0f7501265948057010a01d4024855f0112023e0b68864811301242af8865004b006455786330ba60b8c16582bf03ba009404f8285140e063c3cd84dd00f1009617182cb137e039c063802480930a442858048810b1f5c041c55f0fa901d62b4805d8ac621da02bc05710e6157c43840598856045202bc56700a7158443b404d922a1f4a024c3050b0d00fe1eb870311ea03a201dc0890561009e09f8026805b04c45c24027826204ec58240258312002a00bc4cf15d9004e1e3801705e6017c09d80e50026032401f40178462145a007c22312b1001e000805f001e00dc17980a5000e26aa007ca7312c22afa003c0d30b3218aa002c14312b9000e1bf8492800300043ea802500060ef4000854b060a005c3ad87fb000a001c5ac879a800f00040028865001e05b40128003077a005c3fd875b0a960c1401680070f7206a41fd8b290a92161427288cf0d8a114c1718190800f000400b875b000a00b4432802500060ef43fd8007001e152c182803b1652009c42d83ef127100ee06085e9009216142728b25119e0fbc239402d80022194007816d004a0b7c16887b9165206a41fd4005804a000c1de8001002e1fec3ad870d000e0ff400287b900e600b42a4803b0f3604a43b8823909d22ca45bc853f04da2c9404f88ab0c2a188446a82b70aae03e422983ea8077009400080050f7215cc01d8870805b009400082d105c22ca43cd80d901310016003800100060ff400280178002000c012870d001e057c00b80530f7202b44998b2900ae142c02680590f361e2c09789d505c60be40d3825f031e00b202cc04d0002005c02987b9001e057c0568933165207fc0d481a705c602ea026c001002e014c3dc8865001e057c05689331652000c01280dd059e1e6c0d4804d0a8e01741e8404d801e057c05688dd049e000438582411076069c17685b9120a0a0430e868b0b4a259450a89330006001c1a083ef12de2d0c073885b0a12032c026810280a7000401280030e1a152c18280590f360b745718053025d016602b800110ca003c0af810f004a000c02c8075051a1df4124819f062618c4484807f0a92134c5874075800221940128003077a001c1a0800f05a60b2c1868b290c5e14fc01388d510b61f24297855708a60f9c06b810b07d601d403fc12f091a240a03ac70d079a002c195899e80b3142c007815f004a000c000883b102a001c1a0854b07de216c496845b14f62ca4146877d0492067c189862f0c6218dc46a85e50c0e1a2c047848116860dcc23e83ad08421974024868d09a614ec10484c70aa5015e000854b060a161200bc001004a02640038001004a000c1fe843f001e057c08780dd002e1ee4056814512661e6c594839509d213c45bc803581862c9200bc001002e006612a807c802f000400c8025000610fc007815f0e1a0c4431a867b006a1e6c16e854909a6145c27d8016806b000400c8007004a000c1fe843f051a00d43be40498596152200cc0250002003c17182e900320b4c1468b290f361df412884dd033e232415f863103ba181c10440038002213c0018871004a15cc2228048804b000443b401980020b8c174821916510016472875a8003003c00380dd000a00641fb82a3004a0a6c02b856f0ada2a0419883390f422dc400087c70dde1f0c3e887cf0fa605b411a835d0f0a1a9c449818716521b0c0aa812d0e85009600282a3060a021409c856f0325006602b856d0ade0014151854b003214dc071800f0f9a1e843e386ef0f861f3c3e9845b004a033c0b6830d12860ea424240258032015c2b687d3000215bc3e787c30dde1f1c00282a30f421f3400782bd004a08943a1402585d60bb422d816d0136096410180250c3a13e434580ee80af00643eb402585d60bb422d82030c2a187446a868b0bc214ec07740198536001602c8765001e00640028025000e01d42b6805901ba2a0419c87cf0662015c3e982550d4a18bc04187d080b3009403a8007000a15b420180190002003c39580970eee1de43bd816d0522001c00780dd00fe016459485bb13d5025e0078019000e001403a856d004a100c00080dd00fe0a440628059165214fc16282550d4a18bc31888d5110e22c45ca405996e2025c22689bd0a92002c265805909e5025e04b848f031a030c592810c812f0dac268810c80ff0b8c1748113165101d600780dd060a01d415680eb00ea025c00c87770eea01fc22d800f02da00142b681bb0ec61b9c3b586e50ede064406781b280ff01fc00740cf815a055419f86dd1295026e05682eb05da05b455786310c6618d431b88870ba6) (ReplayFast.packedGroup 6 0x1dfc007829b0021003e007875b0f361df400888770ac221c4146801680231d940418010802f05143dc4011801e1f54026875d0f3a0a8c0a287ba801f003c2af877f010a0a6c007c0850efa1e6c43b800f09ba268a007c28d0f72158c43281a9001e0b442b086c710e207741288078801f0234594400d88da041a003c1bf05fa0a22002c00700020014007886902da0c34318888700221e040068a9f0f790036003800110f20a4400640118002001c4d38878801f001c0008475121a21e2006c0010fb2001e0068007001e004400b855f000a217443380190f75004600680070022005c013802f07ee10ac057815f004225c431b402f885602bc0af8005061a18c431b80f30d160ebc3db4017801a0a4400b40278096003200ccb49112222b2008c567001b001c3ea881510761c3438580af02be043c002830501ba0c3431786310c6618dc31085e5111e014c2e9868b10e201740bc886510ee078c07688d7110210ac0d78059018e04f4017845301e604644c084830796268407c84150f72011c0068829073a0c6c00c828d004e0bec17f8b29012a01a40ff889f04e6273c00882b4804f0a242ae84af09560d6200cc87100320e7418686310bca04640068047005e18d433d8633131e18bc4538621102a20ec386870b060a21ac03e81cb11de143401382fb05fe2ca404a806903fe227c0db827316ee060c15a4027851215745af81b504762ca425281c902fe03ea010c15f000a0c32008c3c514060ed43cb81e6800f001418280dd000e008413b8073016a157c2b180bb004e1f5417d886502da22b4385862f0c6218cc4538887111e03cc2e9883b102a02a44ae89f914ba10a432380ed002209bc063888b028200ec0da886b09ee1292013c005004e22e44448633115a2192013c7e902da001457a8b288043001c010855f0f71008600380210abe1d6a010c007001e00141de80170abe1584432887100fa05b4186863112121b843cd81cb01ba281c3b88044802f020c003400f8ac6001e00280990f7602d4044886702da1f5c43b830d0c62221c14d804e800b003c0108001121a001c21580af02be005c1d983d70002001440c88430e261ef412e8b8908e203cc4d989b1004e19ac318868504da115430f85eb010e0c4a009c0010049003e00280010ebe008400b83b307ae21ec42182e301ba003c2a2890d0ada2d6c0b680250f7a097405a80270fb2004c3f982e504da27a44d7892b010209540848508802717a413a80db05120afc2668aec801f008400b83b307ae0004002887b10861c4c486856d16b605b400387bd04ba02d401380130a92108407989b30c6209b41c2800f155d009614887d8802f0004010890d000a21ec2b68b5b000e1ef405a82e3002e221c07988b912ba1fcc1ed82750861001e0108291000d0086002800110f1005e0b68001000a206442187130c62174455782230061004e16882e10fe61e7c12889e8800f00043ec8005800e157c002816d0091001640a8025004202d403983b3004e00fc00080130ba2174c443888f0c6627e445c890706260014111862705e5004e40a883b004a02d401080730766009c01f80ed00262ca417288b904da27a430a861d010219a42e08ab10c01004e0108025016a039c06580c70faa205441d8073007e0ecc1eb800704ee0b8c000830501ba0acc15881cb002e0b44167875b0f361584438861704a209bc36883130b26162431886350c5216ac44780f30cf629fc213801309ae222a00bc30501ba0ac40a081bf00760b0407c856110e2005c3ad805f13aa0e6c2ae817d0296018202fc79b04a2047c52b40178d8e0ac40a081bf0bd21b1402f80170aba01862b1846e8043001c2b1808f0041017e15f81f50582041401d814107c226fc0eb81d900ee269410d4021809200943858001000e02d441d88150faa00842e785d10ba6221c44780f30c661a1c054895d13f222e452e842908560c4c294852b04de2ca43ad822312ce0b4400e80050d8e222c309862703ba0bcc02f813f0902096c26a83068043205441d802500e61c2c05a8001005a039c0768061044602042e0802112b202a413883b708e2185451685410c01018636883130c62221c054807513f100c605a80ed01ce00b40398031117209b44f486150c3a020433485c100422ac453540318002256417983850062189c04b86308093295c00340398c8a00e4024400790ee001c0b6804a809f2b243bf4007804a02d4003887700e60ecc01387d7102e20fc387856710e6013c03080a50462088c11488dd0da20c4c3188893110e223c05489f914ba29fc294826f11162aa42e140a5902e20fc387800112b20bcc1c282590c4e18c436880978d922c52030c87700970004486400790ee025c0b687d7004a02d42b38873009e1fc4030804b000e1d742e8842b01e5018640b870f016a018411186d1062618c431988870ba602a44fc80e700eb09bc2e2404f816a27a412a84c8809705b417182b3000e174c319897515de1e72003c7d7000220fc38780b5005a256412c80070991011648181b1008a013a024c6cb08d10096024809b00ea012c041855f1076205438580190ac621940b68aaf0c6218cc31b89090ba61a2c0fb80a503c6039c3ad82df051a1df40128b7f16520b9417385b9148e02cc2a484d3152d02ce3858815084226644aa847c814b)) (q (ReplayFast.packedGroup 6 0x144a031c0211575018601085b8809b0084031404b804216da021c0210ca901060108596807f00844ac40399372213a010c83f1076157c42180010041006629f8018800715d4001403588ea160a018c4750afd00be2b18078805b15f403c402b8aee01e2001c5610ae6000a011c55f0ae215bc00140218ae21fe200ec56f007100562b780788007000c00a80010f590056001800110f203dc001800110f201cc00a8021004601e439d850b0b06007412a802a803b05b41de8713062618c431a8887121219ec4e3804b16aa0074269806b0ebe02b4564802b934e1e0200ec51d092612541d0801d03322cfa011c079000601cc00a80010e7621e443d856d10ea008c11e89748047000443c887b0ada21d403c83a30e7600840b683bd1032210c5aa80230d2a0c4c21086350c6e19ec345851d0a361914269837f09ee10441ca8595165219f44f480ad0865008e00088790042091c12c807907460d04015873b02da2064389884300e6008c0cc802d10be0ccc018802f0d061a3c342866d16fa187c48483b90a1e012c034403189aa13dc33c402d82022a02011c3a30046135453184f707c9008e123825902da2064389807300461d7c226802d013e2c1c42f8333005e1a0c34288a71212099a017c3a30c8a26044ca837906fe28d2016c24704b205b4140861d0c3622244b2868b112e18cc0738645130222b409d841106ca2b02011c24704b205b405681a7050218744b2868b005a260444084251581000e0018807012215ea001c0791016201c2bd8073002a00c40118b2904da14fc001802f07e2249c005809f04fa18545d28060805f113402086b10ffe116c2bd853f04da09f430a88d505b20022001c57b10161c8c3a380ad02c200bc20183f10fee1ffc3e080030536169c4b48768805f1c8c0b080ad04da1fd437b857b101609f430a861d12ca1a2c01a802f0ffd00d603980ad04da09f430a88d514de187434581610a7e116c2f085d716860dcc591889a805f1c8c405853f0af62e9423d804d0fed008e403857b005e207400587870086008c3b4402f805e00c4403880b00e6005413b80790e8e020401a803e805f00c403e8787005e1d1c040c073002a1c8c05688070ce615ea03ec031059e01ac03e4035808200d203ec031072a10e435d810c80f321944868001114101a65b284928013002403440778f8229dc3e94075815a2c0a005c009001501be24f80f4809b1cac026406d893e0732034c9570099019649e804c80c3122c026405f893e229202ec49f091d00ae24f833c805302c457840098e1a002414b86f08013017415986f100de01b401580290012152c02f40098e220024351855f0e19017e180828880bb1bc4037806d00ca1f8c014802b02821c54004828905ea000437c404d90da21ac2b8804c807301cc01c405984aa009a01cc5710071015617a82be80a709b415d404f8856176201dc6650075013640180010abe21ba011c57b0f82008c14e880680471374126872303361bdc3fa87070d36187c30685fd168a004432b8807113a09bc2c685ef101213741048a01044e1a74011404b81460482024c57b100d00fe01f8786808f1384106837d092d010623a854b0062100c020833b0a6a1fdc2bd87ff16d6200c28585830e46000c2fe861f0a06012402384d30fca1522024c27b050209b405687db05a21d1a023c57b16d6200c22d83a300e6011c46d84f509621f040da81c103a21da2023c0730a52149c13f84950d221a64336868b07ba037c322404585221f02020c3f107ea00c201fc4e905e100ee34388ca8073157c00a40318342202a017c44d16dd009e0b383128043000442980050e75006617782b504561552008c24d06c5000e22d85310d1e19dc3fb862d0c8a05640b5800300220f72001c6dd0d361bdc3fa85270826154c44d83790005004622d868f0fee19145b5880302d6056431683a30a621b7432786f70fea031c07087c102e60b8c28283790699003e000879b0ae21e1a006c40507a1001e003855f0efe2e64003c00f000a0c1406e870d0efa21dc2b1808b0f72004400c809f015a1d6c3fd82e10a92005c00687d5000e01541308903035a2ae2003c17b00ee04945a68006803321dc2b18865001e1df404580110f721584002884f060a03743ea8021003225e4594401985f60062010c00f10ee158c2b0808b0efa00443ea8005109e0c1406e82e300322ca43dc87d50efa21940b6870d115618744b280e7018e002c0de828880330b3c0f789d5058204bc5a683950076005c1cd817c80231ee4002884f0022027c056875b0ff608e449383d507de0cb2008c7b90faa0064594856310ca25e43dc8005109e1f5400c8b2907ae158c432816d0ac221c440a883b0e16152c17282e700220084210812f098227a445582590c3a17042d2868b0d02045407f89f4804315842b187d5000a21940b687b9109e0064594801105ce0b941eb887110761c2c2a5802707a20fbc0108828804f0014432816d0f7200645948011021e0102010c26d02da22ac2eb861d0d162604212803880230b9c17282e3109e0f5c438883b0e16152c3ad87fb05c215242748017081e004439389e9115608fc12c861d0b821a2c340846900420f441f782368043240c08e81ad0916084c0f6839a80331c3416789de802f13c44be401188d60faa007c00f0abe) (q (ReplayFast.packedGroup 6 0x363eb829710ed00260048053001a0042004c739052a1c7c00d8009001a1f2a00dc71f003a0c1400a801b00050036069800b0096035404c80c904160264069800c80230024008401b80ee142c01840018006000414b80ba8013000c00080bb00120a5c0048003000202ec2b887d6801321dc0018001017621043ea8003000202ec004828b011d002600a801b003e198c414800902c202bc2158003006a216c06e870b0346252434f85d10d0a01d4027847d018e114c01e8064803f000c00080bb10ee210400d83bd0012002c001800101761f5414580dd011e14cc00f842116f5007e00a83bd0012006c06e8003001601cc0d18039116e252419285d10dae28342998b2904da2634536827f0c3a186c334889714ba298c031401b8faa1cdc00bc00300020a5405d4015800600ac009c00101750026001800101760024042800300020a9c05d4011802a213a007c0030002008a005c00b0006000404e80ba8017000c005806b0109002e005808d0005002e00180010092210401d4005852e015a001c005000500263be85710efd001e2b887d4800b022c05e88768007001400181cb005a0212002c04710ee1ce4155800380060144016877c80070144052800f017602840b682550006067c26e8005004e0844318801f12120e0400840058176137412a819f010e05b40028032800702ec285800f000a001c0288003011e037403c80970026002c062801b10b6002403780210a9202cc00b806d00be009405f841f0152019c134805b01450086001808f002601fa00dc00f0176000c04780130e162054002800700a2037403c800b012e0954050816d0012006c2a484d30166005c207805d016a027c46486330c6a174c33d80e7019a23ba00dc003011e004c3858815012e09540b68421025e13040588b29119218c431986350c6e17942e9868b010202ac43f888102ca11f4241802108ba26540db80cf05ca0794119400f80a2003c13b802d0125003e05d800f00a200fc050808f003602e4021403f8176003c02880a1011e02940cf824909ba2d2c31986b90c12278c1898091012a08340ad83a1046201ec4d483970be9003e028803f000e010400780528017025c005404180a200fc00380bb008a0144050808f003702940d1816704aa016446e89910c6218cc31a8637014e02dc00f88871212263c5a5867b0d1612644578a63003622cc26d831504de1b240108b2d108a191411784590081011602280d30a92134c01680d30142029439b894704aa02645a583d10d7223e44e08828807f01c405d80510142023c01f8b27111218cc02c80a4807f02ec028809b014a09540508045011e068c039802d102a1c2c01f8549018603445bc80b1165209b4458861b1112187c44b8633062629c4030852d00d100fe385881504aa023c0d184d3002e2d2c20786330d720e1455183130a2e08c40ad8061007e01a444c88b0814b00b40528870813700b43ea403b90e600ec43b40518182011e4048003013500ce37989910c6200dc01986071212083424b8047026e0142060c7d702361ce205fc0cb017d0286050890d10ed002e060800a8177035c40340b1819602ea02ac0b100a9021e1d18086804715c401140d79012008e00980230f49016e087805a8153043c08540458152011206ac1770089034e226804481a3113c02240318a9600c2012c46b0049032e17d802481171594012407980260aba01ec52f00f100be297808a802b005449d4007802a1ff2001c0030002009400388770e1e00ec06588728007000c01780010049000e0018001004a157c003870b007a21c2062c4490189033e27b84fd0719005600a884e819700f448640c98256011203ac0750e6d030e21e80448183030402240bd8ad60092052c561004902860178024803b15ac00e402d8abe009200ec025000200b4154801d101100b6152802c813302f4022404b814a0112021c1671429009601288788023093401386350cf618cc4c786311212181c2f28005033e137436a8ab3008e125c00880950412092c194822f030a131c31e8b3f008617fc02580a1084a054c0f5408391622ca2022c75b0eba15c42af875f00021d1a01ec1a302da001412a86f3132218c401e8887010500ee2b3850b0ada02642bd40358076273a00ac00112f5004e0648013008a15c40098015053e15ec285803480270324009400b8186002a064c55f174500564cb8014816302c40054015802a0ec404cc00110f5003e04c800e818b11e400740c39242003a00bc017001d02fe4a2800e8177275400740b59246003a059c4e9001d02c60f8800e81530b8400740a585aa003a051c213001d026605f89230015014e39b855f0ae2014a04bc2dd001d02561268b1881231374380406b86060022029c73b00021c8a026c04d00d6181421280ff0a8604542f185e70c4222240298281030607a2047c02d0f7101e627d83a30752116c22f8078811b00042bd408b836e276a016c08b005a1e92045c5710f75022616b800e80c3056c0b78060810f1bf4505408580ae1f52041c9090035003e3cd879d001e2d5202bc77d0526201c06a87370002001c43c402d8002015c3de402b805600b443b402590f6008c01287bc810303f4050811480870ca431f804280fb164402040218042222a03dc02100f501e601081b880d7008447540698042) (ReplayFast.packedGroup 3 0x3002600240068001001a005c39b800d0016000c0098877011221043858055001a001400180150016004c145808f000e02b40b081a300e6020c59486150c3a186c13682790c4223543458897006e0064537888114c60132002c003000a004a006c7d7001e1f52003c0030026001c004c8150ae2205a003c00b009600540018009001a001c008801d01a60a2c00d808f04da01cc2b8870b00ae251c00f893f092a2334348869b048a095c45388d50c3e00bc5378029168a01f200fc00d0ae22dd2003c007001900762b8884080370c1459480230a65))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h58 h62 h64 h66 h73 h92 h113 h128 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4072,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1080,Z2262,Z3519⟩,⟨(R u7 Z340 7),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2460 u44 44) u64 64),Z3757⟩,⟨(R Z621 u5 5),Z1603,Z2817,Z3922⟩,⟨(R u1 Z814 1),(R u37 Z1915 37),(R u128 Z3313 128),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4106,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1135 7),Z2329,Z3589⟩,⟨Z441,(R u92 Z1434 92),Z2611,Z3787⟩,⟨Z699,(R u50 Z1726 50),(R u57 Z2919 57),Z3944⟩,⟨Z878,Z2025,Z3333,(R Z4017 u27 27)⟩⟩,⟨⟨⟨Z185,(R Z4129 u62 62),Z185,Z185⟩,Z1184,Z2368,Z3642⟩,⟨Z485,(R (R Z1496 u89 89) u125 125),Z2700,Z3832⟩,⟨(R u71 Z736 71),Z1818,(R u57 Z3123 57),Z3962⟩,⟨Z952,Z2135,Z3390,(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4148,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1220,Z2394,Z3707⟩,⟨Z551,Z1546,(R u50 Z2772 50),Z3896⟩,⟨Z771,(R u37 (R Z1888 u5 5) 37),(R u128 Z3292 128),Z3980⟩,⟨Z1028,(R Z2195 u44 44),Z3449,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4077 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1098 u30 30),Z2269,Z3530⟩,⟨(R u71 Z361 71),(R (R Z1393 u89 89) u123 123),(R u121 (R u113 Z2525 113) 121),Z3761⟩,⟨Z635,(R (R Z1627 u28 28) u30 30),Z2855,Z3932⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),Z3317,Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4111 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1143 7),Z2340,Z3610⟩,⟨Z450,(R u92 Z1439 92),(R Z2620 u49 49),Z3801⟩,⟨Z703,Z1734,(R u57 Z2925 57),Z3949⟩,⟨(R u50 Z882 50),Z2031,Z3341,Z4022⟩⟩,⟨⟨⟨Z259,Z4133,Z259,Z259⟩,Z1193,Z2372,Z3654⟩,⟨Z494,Z1532,(R Z2722 u49 49),Z3854⟩,⟨(R u71 Z745 71),(R (R Z1842 u44 44) u52 52),(R (R Z3209 u122 122) u125 125),Z3966⟩,⟨Z966,(R Z2142 u58 58),Z3427,(R Z4040 u27 27)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4152,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1233,Z2408,Z3713⟩,⟨(R (R Z570 u28 28) u44 44),Z1557,Z2788,Z3901⟩,⟨Z775,(R u101 Z1896 101),(R u128 Z3296 128),Z3984⟩,⟨(R Z1046 u5 5),(R (R Z2220 u105 105) u123 123),Z3456,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4087,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1122,(R u37 Z2278 37),Z3545⟩,⟨(R u71 Z367 71),(R u92 Z1424 92),(R u50 Z2560 50),Z3775⟩,⟨(R Z673 u30 30),(R (R Z1631 u28 28) u64 64),Z2869,(R Z3936 u62 62)⟩,⟨Z865,(R u37 (R u7 Z1973 7) 37),Z3322,Z4008⟩⟩,⟨⟨⟨Z152,Z4115,Z152,Z152⟩,(R u7 Z1149 7),(R Z2353 u62 62),Z3615⟩,⟨Z454,(R u92 Z1446 92),(R Z2645 u123 123),Z3820⟩,⟨(R u7 Z713 7),Z1765,(R u57 Z3011 57),Z3953⟩,⟨Z895,Z2061,Z3372,Z4026⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4138 u62 62),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1197,Z2377,Z3661⟩,⟨Z515,Z1536,(R u113 (R u101 Z2745 101) 113),Z3875⟩,⟨Z758,Z1851,Z3231,Z3971⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z2166 u105 105) u122 122),Z3433,(R Z4045 u27 27)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4162 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1245 57),Z2432,Z3719⟩,⟨(R u92 Z578 92),Z1569,Z2799,(R Z3906 u27 27)⟩,⟨Z780,(R u37 Z1906 37),(R u128 Z3303 128),Z3989⟩,⟨Z1054,Z2252,Z3501,(R Z4063 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4101,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1127,(R u101 Z2304 101),Z3566⟩,⟨(R u1 Z395 1),(R u92 Z1428 92),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3782⟩,⟨(R Z678 u30 30),(R u37 (R u1 Z1677 1) 37),(R Z2883 u64 64),Z3940⟩,⟨(R u50 Z873 50),(R u101 (R u71 Z1999 71) 101),Z3326,Z4013⟩⟩,⟨⟨⟨Z159,Z4125,Z159,Z159⟩,(R u71 Z1169 71),Z2361,Z3619⟩,⟨Z459,(R Z1471 u30 30),Z2693,Z3828⟩,⟨(R u7 Z720 7),Z1799,(R u128 (R u92 Z3097 92) 128),(R Z3958 u62 62)⟩,⟨Z924,(R u57 Z2076 57),Z3384,(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z293,Z4143,Z293,Z293⟩,Z1202,Z2386,Z3670⟩,⟨(R Z540 u73 73),Z1542,(R u50 Z2760 50),Z3883⟩,⟨Z765,Z1867,(R Z3235 u64 64),Z3976⟩,⟨(R u92 Z1001 92),Z2188,Z3439,(R Z4049 u27 27)⟩⟩,⟨⟨⟨Z334,(R Z4166 u60 60),Z334,Z334⟩,(R (R Z1309 u28 28) u30 30),Z2444,Z3733⟩,⟨Z599,Z1591,Z2808,Z3910⟩,⟨Z807,(R u37 Z1910 37),(R u128 Z3307 128),Z3994⟩,⟨Z1064,Z2258,Z3512,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4074,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1088,Z2263,Z3521⟩,⟨(R u7 Z341 7),(R u92 Z1326 92),(R (R Z2461 u44 44) u64 64),Z3758⟩,⟨(R Z625 u5 5),Z1604,Z2821,Z3923⟩,⟨(R u1 Z817 1),(R u101 Z1932 101),(R u128 Z3314 128),Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4107,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1137 7),Z2330,Z3591⟩,⟨Z443,(R u92 Z1435 92),(R (R Z2615 u49 49) u52 52),Z3789⟩,⟨Z700,(R u50 Z1728 50),(R u57 Z2921 57),Z3945⟩,⟨(R u50 Z879 50),Z2028,Z3335,Z4018⟩⟩,⟨⟨⟨Z187,Z4130,Z187,Z187⟩,Z1187,Z2369,Z3645⟩,⟨(R (R Z487 u66 66) u73 73),(R (R Z1498 u89 89) u125 125),(R u37 Z2703 37),Z3833⟩,⟨(R u71 Z739 71),Z1819,(R u57 Z3124 57),(R Z3963 u27 27)⟩,⟨Z954,(R (R Z2138 u44 44) u58 58),Z3408,(R Z4036 u27 27)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4149,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1221,Z2395,Z3708⟩,⟨(R Z567 u28 28),Z1553,(R Z2777 u62 62),Z3897⟩,⟨Z772,(R u101 Z1889 101),(R u128 Z3293 128),Z3981⟩,⟨Z1032,(R (R Z2217 u105 105) u123 123),Z3451,Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4078,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z1100 u30 30),Z2270,Z3531⟩,⟨(R u71 Z362 71),(R u92 Z1421 92),(R u121 (R u113 Z2529 113) 121),Z3762⟩,⟨(R (R Z646 u69 69) u73 73),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2859,(R Z3933 u60 60)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 Z1941 101),Z3318,Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4112 u62 62),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1145 7),Z2342,Z3611⟩,⟨Z451,(R u92 Z1440 92),Z2627,Z3803⟩,⟨Z704,Z1749,(R u57 Z2928 57),Z3950⟩,⟨(R u50 Z884 50),Z2033,Z3351,Z4023⟩⟩,⟨⟨⟨Z261,Z4135,Z261,Z261⟩,Z1194,Z2373,Z3656⟩,⟨Z497,Z1533,(R u113 (R u101 Z2732 101) 113),Z3861⟩,⟨(R u71 Z746 71),(R (R Z1843 u44 44) u52 52),Z3211,Z3968⟩,⟨Z970,(R (R Z2143 u44 44) u58 58),Z3428,(R Z4041 u27 27)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4159 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1234,Z2420,Z3715⟩,⟨(R (R Z571 u28 28) u44 44),Z1562,Z2793,Z3903⟩,⟨Z776,(R u101 Z1901 101),(R u128 Z3297 128),Z3985⟩,⟨(R Z1049 u5 5),(R (R Z2222 u105 105) u123 123),Z3458,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4089,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1123,(R u37 Z2281 37),Z3547⟩,⟨(R u71 Z368 71),(R u92 Z1425 92),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3776⟩,⟨Z674,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2875,Z3937⟩,⟨Z866,(R u37 (R u7 Z1974 7) 37),Z3323,Z4009⟩⟩,⟨⟨⟨Z155,Z4117,Z155,Z155⟩,Z1151,(R Z2354 u62 62),Z3616⟩,⟨Z455,Z1447,Z2681,Z3823⟩,⟨(R u7 Z714 7),Z1773,(R u57 Z3013 57),Z3955⟩,⟨(R (R Z914 u66 66) u114 114),(R u57 Z2067 57),Z3373,Z4027⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4139,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1199,Z2382,Z3663⟩,⟨(R Z519 u27 27),Z1539,Z2753,Z3880⟩,⟨Z759,Z1853,(R Z3232 u64 64),Z3972⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2167 u105 105) u122 122),Z3434,(R Z4046 u27 27)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4163 u62 62),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1253 57),Z2433,Z3721⟩,⟨(R u92 Z582 92),(R Z1579 u27 27),(R Z2802 u114 114),Z3907⟩,⟨Z785,(R u37 Z1907 37),(R u128 Z3304 128),Z3990⟩,⟨Z1056,Z2253,Z3508,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4103,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,(R u101 Z2311 101),Z3568⟩,⟨(R u1 Z398 1),(R u92 Z1429 92),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3783⟩,⟨Z682,Z1712,(R (R Z2884 u52 52) u64 64),Z3941⟩,⟨Z875,(R u101 (R u71 Z2000 71) 101),Z3327,(R Z4014 u60 60)⟩⟩,⟨⟨⟨Z160,(R Z4126 u60 60),Z160,Z160⟩,(R u71 Z1174 71),Z2362,Z3620⟩,⟨Z460,(R Z1472 u30 30),(R Z2695 u114 114),Z3829⟩,⟨(R u7 Z722 7),(R Z1813 u97 97),(R u57 Z3116 57),Z3959⟩,⟨(R Z943 u27 27),(R u57 Z2080 57),Z3385,(R Z4032 u62 62)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4144 u60 60),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1205,Z2388,Z3689⟩,⟨(R Z541 u73 73),Z1543,(R u50 Z2765 50),Z3885⟩,⟨Z768,Z1868,(R Z3236 u64 64),(R Z3977 u60 60)⟩,⟨Z1019,(R Z2191 u44 44),Z3443,Z4050⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4167 u62 62),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2456 u44 44) u64 64),Z3735⟩,⟨Z602,Z1592,Z2811,Z3915⟩,⟨Z809,(R u37 Z1911 37),(R u128 Z3308 128),Z3995⟩,⟨Z1067,Z2259,Z3514,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4075,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1092,Z2264,Z3524⟩,⟨(R u7 Z342 7),(R (R Z1339 u89 89) u122 122),(R u128 Z2464 128),Z3759⟩,⟨Z628,Z1606,Z2824,Z3925⟩,⟨(R u1 Z823 1),(R u101 Z1934 101),(R u128 Z3315 128),(R Z4000 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4109,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1139 7),Z2333,Z3596⟩,⟨Z444,(R u92 Z1436 92),(R (R Z2616 u49 49) u52 52),Z3791⟩,⟨Z701,(R u50 Z1729 50),(R u57 Z2922 57),Z3946⟩,⟨(R u50 Z880 50),Z2029,Z3337,Z4019⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4131,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1189,Z2370,Z3651⟩,⟨(R (R Z490 u66 66) u73 73),Z1529,(R u37 Z2710 37),Z3835⟩,⟨(R u71 Z740 71),Z1831,(R u128 Z3199 128),Z3964⟩,⟨Z958,(R (R Z2140 u44 44) u58 58),Z3424,(R Z4038 u27 27)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4150 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1224,Z2401,Z3710⟩,⟨(R Z568 u44 44),Z1555,Z2781,Z3899⟩,⟨Z773,(R u101 Z1891 101),(R u128 Z3294 128),(R Z3982 u27 27)⟩,⟨Z1034,(R Z2218 u105 105),Z3452,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4079,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1102 u30 30),Z2275,Z3534⟩,⟨(R u71 Z365 71),(R u92 Z1422 92),(R u121 (R u113 Z2532 113) 121),Z3763⟩,⟨(R (R Z647 u69 69) u73 73),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2862,(R Z3934 u60 60)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 (R u7 Z1962 7) 37),Z3319,Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4113,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1146 7),Z2344,Z3613⟩,⟨Z452,(R u92 Z1441 92),(R u113 Z2636 113),Z3809⟩,⟨(R u7 Z707 7),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3951⟩,⟨Z891,Z2034,Z3353,Z4024⟩⟩,⟨⟨⟨Z264,Z4136,Z264,Z264⟩,Z1195,Z2374,Z3658⟩,⟨Z500,Z1534,(R u101 Z2736 101),Z3866⟩,⟨(R u71 Z749 71),(R (R Z1844 u44 44) u52 52),Z3229,Z3969⟩,⟨Z973,(R (R Z2164 u105 105) u122 122),Z3430,(R Z4042 u27 27)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4160 u62 62),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1242 57),Z2424,Z3716⟩,⟨(R (R Z572 u28 28) u44 44),Z1563,Z2794,Z3904⟩,⟨Z777,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 Z3301 128),Z3987⟩,⟨Z1050,Z2250,Z3469,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4097 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1124,(R u37 Z2291 37),Z3563⟩,⟨Z386,(R u92 Z1426 92),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3778⟩,⟨(R Z675 u30 30),(R u37 (R u1 Z1666 1) 37),(R (R Z2880 u52 52) u64 64),Z3938⟩,⟨(R u50 Z868 50),(R u101 (R u71 Z1988 71) 101),Z3324,Z4010⟩⟩,⟨⟨⟨Z156,Z4118,Z156,Z156⟩,(R u71 Z1163 71),Z2358,Z3617⟩,⟨Z456,(R Z1469 u30 30),Z2682,Z3826⟩,⟨(R u7 Z716 7),Z1787,(R u128 Z3095 128),Z3956⟩,⟨Z917,(R u57 Z2070 57),Z3375,Z4029⟩⟩,⟨⟨⟨Z287,Z4140,Z287,Z287⟩,Z1200,Z2383,Z3665⟩,⟨Z529,Z1540,(R u50 Z2754 50),Z3881⟩,⟨Z761,Z1854,(R Z3233 u64 64),Z3973⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z2168 u105 105) u122 122),Z3436,(R (R Z4047 u27 27) u60 60)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4164,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1254 57),Z2435,Z3722⟩,⟨(R u92 Z589 92),Z1580,Z2806,Z3908⟩,⟨Z795,(R u37 Z1908 37),(R u128 Z3305 128),Z3991⟩,⟨Z1058,Z2255,Z3509,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4104,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,(R u101 Z2317 101),Z3569⟩,⟨Z410,(R u92 Z1430 92),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3784⟩,⟨Z683,Z1723,(R (R Z2885 u52 52) u64 64),Z3942⟩,⟨Z876,Z2011,Z3328,(R Z4015 u62 62)⟩⟩,⟨⟨⟨Z161,(R Z4127 u60 60),Z161,Z161⟩,(R u71 Z1175 71),Z2365,Z3632⟩,⟨Z479,Z1487,(R Z2697 u114 114),Z3830⟩,⟨(R u7 Z723 7),(R Z1814 u97 97),(R u57 Z3117 57),Z3960⟩,⟨Z945,Z2117,Z3386,Z4033⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4145 u62 62),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1209,Z2389,Z3690⟩,⟨Z546,Z1544,(R u50 Z2766 50),Z3886⟩,⟨Z769,Z1869,(R (R Z3263 u123 123) u125 125),(R Z3978 u62 62)⟩,⟨Z1023,(R Z2193 u44 44),Z3445,Z4051⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2458 u44 44) u64 64),Z3746⟩,⟨Z605,Z1597,Z2813,Z3920⟩,⟨Z810,(R u37 Z1912 37),(R u128 Z3309 128),(R Z3996 u60 60)⟩,⟨(R Z1072 u69 69),Z2260,Z3515,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4076 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1097 u30 30),Z2265,Z3528⟩,⟨(R u7 Z344 7),(R u92 Z1373 92),(R u128 Z2467 128),Z3760⟩,⟨Z629,Z1614,Z2829,Z3926⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 Z1937 101),(R u128 Z3316 128),Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4110,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1141 7),Z2336,Z3609⟩,⟨Z446,(R u92 Z1438 92),(R (R Z2618 u49 49) u52 52),Z3792⟩,⟨Z702,(R u50 Z1732 50),(R u57 Z2924 57),Z3948⟩,⟨Z881,Z2030,Z3339,Z4020⟩⟩,⟨⟨⟨Z247,Z4132,Z247,Z247⟩,Z1191,Z2371,Z3653⟩,⟨Z493,Z1531,(R u37 Z2716 37),Z3841⟩,⟨(R u71 Z742 71),(R (R Z1839 u44 44) u52 52),(R u128 Z3200 128),Z3965⟩,⟨Z961,(R (R Z2141 u44 44) u58 58),Z3425,(R Z4039 u27 27)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4151 u62 62),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1230,Z2404,Z3712⟩,⟨(R (R Z569 u28 28) u44 44),Z1556,Z2783,Z3900⟩,⟨Z774,(R u101 Z1895 101),(R u128 Z3295 128),Z3983⟩,⟨Z1038,(R (R Z2219 u105 105) u123 123),Z3454,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4085,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1109,Z2276,Z3540⟩,⟨(R u71 Z366 71),(R u92 Z1423 92),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3764⟩,⟨Z652,(R (R Z1630 u30 30) u64 64),Z2863,(R Z3935 u62 62)⟩,⟨Z864,(R u37 (R u7 Z1971 7) 37),Z3321,Z4007⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,(R u7 Z1148 7),Z2347,Z3614⟩,⟨Z453,(R u92 Z1445 92),Z2639,Z3811⟩,⟨(R u7 Z710 7),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u57 Z3010 57),Z3952⟩,⟨Z892,Z2056,Z3359,Z4025⟩⟩,⟨⟨⟨Z267,(R Z4137 u60 60),Z267,Z267⟩,Z1196,Z2375,Z3660⟩,⟨(R Z514 u27 27),Z1535,(R u101 Z2742 101),Z3868⟩,⟨(R u71 Z751 71),Z1848,Z3230,Z3970⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2165 u105 105),Z3432,(R Z4043 u27 27)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4161,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1244 57),Z2430,Z3718⟩,⟨(R u92 Z575 92),Z1568,Z2795,(R Z3905 u27 27)⟩,⟨Z778,Z1905,(R u128 Z3302 128),Z3988⟩,⟨Z1051,Z2251,Z3500,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4099 u62 62),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1126,Z2299,Z3564⟩,⟨(R u1 Z392 1),(R u92 Z1427 92),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3780⟩,⟨(R Z676 u30 30),(R u37 (R u1 Z1672 1) 37),(R (R Z2881 u52 52) u64 64),Z3939⟩,⟨Z869,(R u101 (R u71 Z1997 71) 101),Z3325,Z4012⟩⟩,⟨⟨⟨Z158,Z4119,Z158,Z158⟩,(R u71 Z1167 71),Z2359,Z3618⟩,⟨Z457,(R Z1470 u30 30),Z2690,Z3827⟩,⟨(R u7 Z719 7),Z1788,(R u128 (R u92 Z3096 92) 128),(R Z3957 u60 60)⟩,⟨Z921,(R u57 Z2074 57),Z3382,Z4030⟩⟩,⟨⟨⟨Z288,Z4142,Z288,Z288⟩,Z1201,Z2385,Z3666⟩,⟨Z538,Z1541,Z2757,Z3882⟩,⟨Z764,Z1865,(R Z3234 u64 64),Z3975⟩,⟨(R u92 Z998 92),Z2170,Z3437,(R (R Z4048 u27 27) u62 62)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4165 u60 60) u62 62),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1288,Z2437,Z3724⟩,⟨Z594,Z1590,Z2807,Z3909⟩,⟨Z796,(R u37 Z1909 37),(R u128 Z3306 128),Z3992⟩,⟨Z1060,Z2257,Z3510,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4105,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1132 7),(R (R Z2325 u105 105) u125 125),Z3570⟩,⟨Z440,(R u92 Z1433 92),Z2594,Z3786⟩,⟨Z696,(R u50 Z1724 50),Z2908,(R Z3943 u27 27)⟩,⟨(R u50 Z877 50),Z2022,Z3331,Z4016⟩⟩,⟨⟨⟨Z164,(R Z4128 u62 62),Z164,Z164⟩,Z1182,Z2367,Z3635⟩,⟨Z482,(R (R Z1495 u89 89) u125 125),(R Z2699 u114 114),Z3831⟩,⟨(R u7 Z725 7),(R Z1817 u97 97),(R u57 Z3118 57),Z3961⟩,⟨Z948,Z2124,Z3388,(R Z4034 u27 27)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4146,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1212,Z2392,Z3696⟩,⟨Z547,Z1545,Z2769,Z3895⟩,⟨Z770,Z1870,(R u128 Z3291 128),Z3979⟩,⟨Z1025,(R Z2194 u44 44),Z3446,Z4053⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1312 u28 28) u58 58),(R Z2459 u64 64),Z3756⟩,⟨Z609,Z1598,Z2815,Z3921⟩,⟨Z811,(R u37 Z1913 37),(R u128 Z3311 128),(R Z3997 u62 62)⟩,⟨Z1076,Z2261,Z3517,Z4071⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
