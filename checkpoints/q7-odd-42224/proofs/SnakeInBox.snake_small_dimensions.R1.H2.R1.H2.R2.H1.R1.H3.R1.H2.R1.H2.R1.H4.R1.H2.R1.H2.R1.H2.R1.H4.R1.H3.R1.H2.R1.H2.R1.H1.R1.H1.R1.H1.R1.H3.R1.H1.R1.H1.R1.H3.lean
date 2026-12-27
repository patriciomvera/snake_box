import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (lf 155653) (lf 2751766537) (lf 8302034753247350751392) (lf 3539325)) (node (lf 112711552966797) (lf 833265998702641304) (lf 139104127639781) (lf 98966515908636)) (node (lf 1253401) (lf 1925325) (lf 1153060608667254972) (lf 1695926)) (node (lf 10625756950164750401552) (lf 999917878962077846) (lf 3440961) (lf 15301640276))) (node (node (lf 4630585349) (lf 1351104630041640972) (lf 125909249589412) (lf 12080021511)) (node (lf 11879456905) (lf 139100905971869) (lf 202317522370640) (lf 98967321215016)) (node (lf 119309428007049) (lf 15906611405) (lf 3350935) (lf 15302344804)) (node (lf 11476983971) (lf 16846135515) (lf 3342673) (lf 136354877866086))) (node (node (lf 188423) (lf 97318524526761) (lf 8121016393) (lf 14362001415)) (node (lf 46732801122323) (lf 55531042021381) (lf 974935) (lf 12215222316)) (node (lf 18143888187405) (lf 6510223377) (lf 3227927) (lf 15302418532)) (node (lf 55528894275589) (lf 68725987057741) (lf 3277151) (lf 55528894275589))) (node (node (lf 110512261111941) (lf 101167352037526) (lf 16040960235) (lf 12215058456)) (node (lf 99516339626117) (lf 40136939708425) (lf 16980599003) (lf 13087703092)) (node (lf 8117414157133615890572) (lf 1531274456545771588) (lf 3408169) (lf 688207)) (node (lf 125906229436549) (lf 1826911) (lf 3359091) (lf 125906229436549)))) (node (node (node (lf 1204357) (lf 828759099802173604) (lf 7181492323) (lf 3441023)) (node (lf 1433745) (lf 137451571470506) (lf 139104127590573) (lf 13087506460)) (node (lf 1261021641035644936) (lf 1925315) (lf 141304224751841) (lf 15302312036)) (node (lf 88521223381137) (lf 136903762043081) (lf 3178821) (lf 123159664394326))) (node (node (lf 4630683653) (lf 95119232770189) (lf 108203214782563297027211302) (lf 1523719)) (node (lf 3422740499) (lf 1597507) (lf 1007699) (lf 13087604776)) (node (lf 7969822186296669536392) (lf 663631) (lf 3514795) (lf 13422362691)) (node (lf 1351717) (lf 16846119067) (lf 3490133) (lf 1351717))) (node (node (lf 1237127) (lf 3557187603) (lf 827465) (lf 15301640199)) (node (lf 29138736029701) (lf 125907571875973) (lf 17181909208) (lf 109962706092076)) (node (lf 10478164982626875818004) (lf 1008921229322191048) (lf 3408153) (lf 16644595832)) (node (lf 99517413499043) (lf 68725718556701) (lf 3408225) (lf 99517413499043))) (node (node (lf 6198790635083801870468) (lf 101167352037526) (lf 15772442795) (lf 109961363914776)) (node (lf 47830433718291) (lf 110514274869385) (lf 2072701) (lf 12080283700)) (node (lf 999887088878043286) (lf 1531274456545656852) (lf 3440941) (lf 15033172047)) (node (lf 1368103) (lf 6376087639) (lf 3424633) (lf 1368103)))) (node (node (node (lf 1335431) (lf 102816082665643) (lf 15772475619) (lf 10200743943)) (node (lf 1695919) (lf 103916399665325) (lf 1135037413930401964) (lf 10469670940)) (node (lf 119307280507029) (lf 6241787981) (lf 3162371) (lf 1523779)) (node (lf 1008894837821505688) (lf 123709622395033) (lf 3227975) (lf 138552827412566))) (node (node (lf 10000375941) (lf 8707709974640019669132) (lf 130857387475110) (lf 1597575)) (node (lf 14161207443) (lf 1614019) (lf 13651140118577370775602) (lf 11274977320)) (node (lf 155037179535378) (lf 1712335) (lf 3195149) (lf 1695939)) (node (lf 55528894275619) (lf 68725987057755) (lf 3424599) (lf 55528894275619))) (node (node (lf 22541666164741) (lf 1387137825643986964) (lf 991305) (lf 16643981319)) (node (lf 46732801122309) (lf 56630687899719) (lf 140754200232120) (lf 117659287601196)) (node (lf 121506840682651) (lf 6107603027) (lf 3195163) (lf 13893173320)) (node (lf 95119098552453) (lf 123709890977949) (lf 3539297) (lf 95119098552453))) (node (node (lf 9887797112474236461060) (lf 136901614297269) (lf 7315742765) (lf 117657945423896)) (node (lf 100615582834835) (lf 972891882211819656) (lf 208915598770268) (lf 126455917625396)) (node (lf 53328528777241) (lf 12618104419007622332438) (lf 3391797) (lf 15435874383)) (node (lf 100617059377319) (lf 1008928926708908190) (lf 3187075) (lf 100617059377319)))) (node (node (node (lf 873787397950718084) (lf 129205167055019) (lf 1876069) (lf 11274616839)) (node (lf 2214731785) (lf 139100906021037) (lf 7449960551) (lf 126454307012636)) (node (lf 119309428007063) (lf 100344827939109294114897932) (lf 3260675) (lf 1695930)) (node (lf 3422855203) (lf 1794139) (lf 3244363) (lf 138553498501216))) (node (node (lf 13221798021) (lf 16040468655) (lf 6913040425) (lf 1105999)) (node (lf 29138736029715) (lf 1613893) (lf 16779067602) (lf 126455112319016)) (node (lf 120409073885339) (lf 1712209) (lf 3260687) (lf 14362894422)) (node (lf 29139809902597) (lf 68725718605853) (lf 3391835) (lf 29139809902597))) (node (node (lf 84122371432581) (lf 101167217803412) (lf 1925227) (lf 85772107743256)) (node (lf 99516339626131) (lf 8486430125394151096454) (lf 8389615707) (lf 138550008840236)) (node (lf 8117288054694580748428) (lf 14698602707) (lf 3440925) (lf 125357748158536)) (node (lf 125905424130181) (lf 139103322218653) (lf 3285391) (lf 125905424130181))) (node (node (lf 95118293082253) (lf 101716973658265) (lf 8389501005) (lf 136349643374616)) (node (lf 118209782145171) (lf 876611) (lf 1153060609606910172) (lf 1491011)) (node (lf 2214797329) (lf 118211661586583) (lf 3522869) (lf 16912449615)) (node (lf 127005875364007) (lf 12986944728738600452128) (lf 3416479) (lf 127005875364007))))) (node (node (node (node (lf 286739) (lf 1333088032240467976) (lf 9445746397716005191840) (lf 3359103)) (node (lf 918828891648401540) (lf 1116994424628641944) (lf 130307900350637) (lf 12215091228)) (node (lf 18143619768341) (lf 1794255) (lf 974943) (lf 1491028)) (node (lf 88521357631641) (lf 123709622509769) (lf 3506497) (lf 15435874388))) (node (node (lf 1409392645) (lf 1351139264859291684) (lf 1062975421309026468) (lf 12080701492)) (node (lf 7674638256168252833928) (lf 139100905906333) (lf 1007735) (lf 12215189544)) (node (lf 6789122479188201341064) (lf 14832738445) (lf 3416479) (lf 15436562534)) (node (lf 15235080355) (lf 14832853147) (lf 3375445) (lf 138553901154406))) (node (node (lf 319495) (lf 97318390276241) (lf 8121016361) (lf 14362402902)) (node (lf 15944596496389) (lf 97926681079912863791333380) (lf 2039929) (lf 12483657772)) (node (lf 51129505521677) (lf 101553310987325458780586000) (lf 3277079) (lf 15435874371)) (node (lf 95119098552483) (lf 68725987057693) (lf 3318163) (lf 95119098552483))) (node (node (lf 92919001391241) (lf 12349530278) (lf 15906726059) (lf 12483493912)) (node (lf 702645114753925252) (lf 4899528713) (lf 16980598971) (lf 109963242962996)) (node (lf 10805829787) (lf 1531274456545771540) (lf 3457321) (lf 1695828)) (node (lf 6641602578041397330052) (lf 53332690034775) (lf 3252619) (lf 6641602578041397330052)))) (node (node (node (lf 1335429) (lf 828755251310133384) (lf 15504023779) (lf 3473791)) (node (lf 1695889) (lf 137451571470490) (lf 130307497500845) (lf 109961632350236)) (node (lf 1261025489527685128) (lf 1925339) (lf 17249042680) (lf 15436529766)) (node (lf 123705863938201) (lf 119311441666201) (lf 3227973) (lf 125358687682646))) (node (node (lf 4630814725) (lf 130303739125925) (lf 130857387704518) (lf 1523847)) (node (lf 10134659219) (lf 565315) (lf 1007667) (lf 109962437656616)) (node (lf 7969822190145161576584) (lf 647239) (lf 3547567) (lf 13423370312)) (node (lf 24741763391523) (lf 9224371956933029675162) (lf 3539285) (lf 24741763391523))) (node (node (lf 1368199) (lf 1482805) (lf 827433) (lf 15301927012)) (node (lf 46732801155093) (lf 1026932878649893058) (lf 17181909176) (lf 11543371820)) (node (lf 10478164980977407000588) (lf 1008921229322190992) (lf 3424537) (lf 16912449603)) (node (lf 125905692565667) (lf 105180088500219139439820828) (lf 3440993) (lf 125905692565667))) (node (node (lf 7379454313395251101828) (lf 12282282134) (lf 1941613) (lf 10201194520)) (node (lf 1252013892092182534) (lf 972891882211819716) (lf 1711436586065690716) (lf 117659824472116)) (node (lf 1318945) (lf 1761367) (lf 3457325) (lf 15034081376)) (node (lf 1324114368157466630) (lf 12913153249393756520526) (lf 3449251) (lf 1324114368157466630)))) (node (node (node (lf 1335443) (lf 102815948431523) (lf 15504007331) (lf 10201653272)) (node (lf 927837191354318982) (lf 103916399665309) (lf 1957999) (lf 117658213859356)) (node (lf 101715631349911) (lf 6241755205) (lf 3195139) (lf 1597626)) (node (lf 1008894837821472912) (lf 136904298930329) (lf 3260743) (lf 125359358771296))) (node (node (lf 11074117765) (lf 8707709976289488437388) (lf 1071983720075411622) (lf 13422362631)) (node (lf 14161240211) (lf 1630403) (lf 2056419) (lf 117659019165736)) (node (lf 102815008792731) (lf 1695943) (lf 3162383) (lf 688195)) (node (lf 29140078370853) (lf 53332555816989) (lf 3490135) (lf 29140078370853))) (node (node (lf 22541666230281) (lf 169328347742228) (lf 991273) (lf 16644104312)) (node (lf 83418980732527781374738436) (lf 98531217785703672605851654) (lf 2056315) (lf 123156845821996)) (node (lf 121506572230805) (lf 5704933395) (lf 3244315) (lf 13422461000)) (node (lf 125905692598437) (lf 139103053766813) (lf 3359079) (lf 125905692598437))) (node (node (lf 9887797121270329483268) (lf 101717107875993) (lf 68726792478765) (lf 123155503644696)) (node (lf 118207768879251) (lf 972891882211803272) (lf 141304224768237) (lf 136351522422836)) (node (lf 2214830097) (lf 12618104422856248573974) (lf 3424565) (lf 15436734566)) (node (lf 127005875314855) (lf 1843297) (lf 3219847) (lf 127005875314855)))) (node (node (node (lf 1089541) (lf 129205167022243) (lf 130307497435301) (lf 11275395112)) (node (lf 5436088337) (lf 139100906021021) (lf 131407344681134) (lf 136349911810076)) (node (lf 119309428007061) (lf 15906513101) (lf 3285391) (lf 1523796)) (node (lf 11208532131) (lf 6376104027) (lf 3260747) (lf 126459138850916))) (node (node (lf 7231862348606289805445) (lf 11745452199) (lf 991335) (lf 1695879)) (node (lf 46730922074131) (lf 46734412161093) (lf 991351) (lf 136350717116456)) (node (lf 981871590655615122) (lf 6510223437) (lf 3326223) (lf 15033172035)) (node (lf 55528894308389) (lf 53332555767885) (lf 3277149) (lf 55528894308389))) (node (node (lf 92918464454789) (lf 103366241058964) (lf 7449976939) (lf 92369177608216)) (node (lf 86321931657349) (lf 8486466157489704943750) (lf 1007723) (lf 12215287860)) (node (lf 8117414157133615939732) (lf 14430134419) (lf 3522845) (lf 126457259802696)) (node (lf 99517413499013) (lf 139103053652125) (lf 3408241) (lf 99517413499013))) (node (node (lf 112710479126669) (lf 136901614280873) (lf 8389500973) (lf 138548666662936)) (node (lf 118209782210711) (lf 12175328519692063703106) (lf 1153060609606910140) (lf 1597622)) (node (lf 53328528744465) (lf 999917878962176198) (lf 3350935) (lf 16913129596)) (node (lf 6715398561535624495238) (lf 1585320401457250336) (lf 3441021) (lf 6715398561535624495238))))) (node (node (node (node (lf 9518817198302440767492) (lf 101716168335497) (lf 9445746396616225063072) (lf 3383707)) (node (lf 148439304372230) (lf 1116994424494424216) (lf 139104127639725) (lf 12483526684)) (node (lf 18143619768329) (lf 1925327) (lf 909407) (lf 14362787926)) (node (lf 123705863954589) (lf 136904298930391) (lf 3522881) (lf 16643981396))) (node (node (lf 2483134469) (lf 1351139264859291660) (lf 129757741613220) (lf 1490951)) (node (lf 1543675923) (lf 1135011022027194524) (lf 974931) (lf 12483625000)) (node (lf 7969714099905612644488) (lf 15906480269) (lf 3449251) (lf 16644522104)) (node (lf 15235113123) (lf 14967070875) (lf 3391829) (lf 138555109113976))) (node (node (lf 581639) (lf 97318457409680) (lf 6912811049) (lf 15033171975)) (node (lf 29139004497941) (lf 125907840344261) (lf 25233924214) (lf 11543273516)) (node (lf 10477894764999764770828) (lf 123709085556937) (lf 3326231) (lf 15436636262)) (node (lf 99517145063587) (lf 68725718556749) (lf 3342687) (lf 99517145063587))) (node (node (lf 110511187435657) (lf 12349530262) (lf 16040943843) (lf 10201096216)) (node (lf 810731505810817156) (lf 5436416069) (lf 16846250171) (lf 12080242740)) (node (lf 10671579287) (lf 1531270608053633044) (lf 3522857) (lf 14362001487)) (node (lf 8412526040113757855906) (lf 6510338139) (lf 3375481) (lf 8412526040113757855906)))) (node (node (node (lf 1597573) (lf 828759099802157192) (lf 15772459235) (lf 3506559)) (node (lf 1433759) (lf 1126003273486385306) (lf 139104127393965) (lf 10469629980)) (node (lf 1261025489527668744) (lf 1053962173398220994) (lf 17249042656) (lf 16644489336)) (node (lf 123705863938193) (lf 136903762043033) (lf 3342661) (lf 126458199326806))) (node (node (lf 10000343173) (lf 6936768500368374268044) (lf 130857387704486) (lf 1597447)) (node (lf 10403094675) (lf 581699) (lf 811059) (lf 11274936360)) (node (lf 7969822190145161560200) (lf 778319) (lf 3178761) (lf 1695811)) (node (lf 29139809902627) (lf 1810525) (lf 3359063) (lf 29139809902627))) (node (node (lf 1630343) (lf 169328347856932) (lf 8120999977) (lf 15435874311)) (node (lf 29139004465157) (lf 918844288368394372) (lf 140754200232120) (lf 13892943916)) (node (lf 10478164982626875768844) (lf 1728595) (lf 3490073) (lf 16913031292)) (node (lf 125906229436579) (lf 105181121531399715726917660) (lf 3490145) (lf 125906229436579))) (node (node (lf 1155085) (lf 101717107974313) (lf 7315742821) (lf 13892780056)) (node (lf 10256777027746147745798) (lf 936859236700815496) (lf 208915598884972) (lf 123157382692916)) (node (lf 18143888220177) (lf 12618104422856248672326) (lf 3522861) (lf 15301640271)) (node (lf 100616656707747) (lf 123710025195735) (lf 3506553) (lf 100616656707747)))) (node (node (node (lf 1597587) (lf 129205167038635) (lf 15772442787) (lf 10469212167)) (node (lf 1187857) (lf 139100906021045) (lf 909419) (lf 123155772080156)) (node (lf 119307817394327) (lf 7315628109) (lf 3227907) (lf 13423296584)) (node (lf 1008894837687255184) (lf 136903761928345) (lf 3342663) (lf 126458870415456))) (node (node (lf 11074183301) (lf 11879702699) (lf 843877) (lf 13422878792)) (node (lf 945840594210685075) (lf 1728707) (lf 2056403) (lf 123156577386536)) (node (lf 102814874558611) (lf 1827023) (lf 3211535) (lf 1597524)) (node (lf 24741763391493) (lf 68725718605909) (lf 3539287) (lf 24741763391493))) (node (node (lf 40134926082057) (lf 103366442524836) (lf 598057) (lf 16912449543)) (node (lf 86321931657363) (lf 127008023060679) (lf 1024123) (lf 125355869110316)) (node (lf 103914654638221) (lf 6107619411) (lf 3277083) (lf 117661166649416)) (node (lf 99517145063557) (lf 139103322218701) (lf 3391851) (lf 99517145063557))) (node (node (lf 86321394720901) (lf 136901614297257) (lf 8389501029) (lf 125354526933016)) (node (lf 100615985504407) (lf 630851) (lf 141304224653533) (lf 138550545711156)) (node (lf 53328528777233) (lf 119311441748119) (lf 3473717) (lf 16643981391)) (node (lf 100617059360931) (lf 1585320401457348688) (lf 3375485) (lf 100617059360931)))) (node (node (node (lf 1409359877) (lf 1053937981860438178) (lf 129757741859012) (lf 11543085063)) (node (lf 10805715085) (lf 103915996946589) (lf 909421) (lf 138548935098396)) (node (lf 101715631349897) (lf 14832738501) (lf 3293443) (lf 14362820694)) (node (lf 11476967587) (lf 104576584825608357357961242) (lf 3342667) (lf 136354743648356))) (node (node (lf 1105927) (lf 16040452267) (lf 843849) (lf 688135)) (node (lf 29139004465171) (lf 55531042054213) (lf 8121147479) (lf 138549740404776)) (node (lf 981886983952621714) (lf 6510223433) (lf 3178773) (lf 15033983072)) (node (lf 29140078338053) (lf 68725987057749) (lf 3342685) (lf 29140078338053))) (node (node (lf 110510650499205) (lf 846777897163456660) (lf 7449960547) (lf 94568200896536)) (node (lf 99516339658901) (lf 1646665) (lf 1007707) (lf 12483723316)) (node (lf 8117414157133615939724) (lf 14698569875) (lf 3178785) (lf 136352864600136)) (node (lf 125906229502117) (lf 1135030266232520908) (lf 3457393) (lf 125906229502117))) (node (node (lf 95118293049477) (lf 136901614280857) (lf 7315497005) (lf 92369446043676)) (node (lf 6715326495144419672198) (lf 1695949) (lf 1153060609606779068) (lf 13423263816)) (node (lf 6509830169) (lf 999917878962176150) (lf 3375425) (lf 14362001492)) (node (lf 8486285992611741450374) (lf 1585320401323032608) (lf 3473789) (lf 8486285992611741450374))))) (node (node (node (node (lf 1106053) (lf 6789194545579406164104) (lf 7181475939) (lf 3408255)) (node (lf 1302673) (lf 103366643761306) (lf 139104127590605) (lf 10469531676)) (node (lf 1261025489527685140) (lf 1794243) (lf 1720442135784570974) (lf 15033876576)) (node (lf 123705863954585) (lf 123709622509721) (lf 3547567) (lf 16912449620))) (node (node (lf 4630618117) (lf 1351139264859242508) (lf 1892455) (lf 1491079)) (node (lf 1812127763) (lf 2621472) (lf 974899) (lf 11274838056)) (node (lf 7969822190145161576596) (lf 1695823) (lf 3482023) (lf 16912957564)) (node (lf 1017906985415508131) (lf 14698569883) (lf 3424597) (lf 1017906985415508131))) (node (node (lf 1122439) (lf 3557187619) (lf 991333) (lf 15033491552)) (node (lf 46731190542357) (lf 112713432342661) (lf 141303956054201) (lf 13087637548)) (node (lf 85837127537679366701088780) (lf 123709085524113) (lf 3375385) (lf 16643981379)) (node (lf 125905424130211) (lf 51132995575837) (lf 3375457) (lf 125905424130211))) (node (node (lf 110512261243017) (lf 101167352037526) (lf 16040943787) (lf 13087473688)) (node (lf 1237015) (lf 114912455614661) (lf 16846119099) (lf 13893009460)) (node (lf 14966579355) (lf 12544200348022960848916) (lf 3391789) (lf 14362992726)) (node (lf 8412526040113757855876) (lf 6510338135) (lf 3408249) (lf 8412526040113757855876)))) (node (node (node (lf 1204359) (lf 1400875) (lf 15369789603) (lf 3539327)) (node (lf 1695903) (lf 137451504222362) (lf 1067481769849749676) (lf 13892812828)) (node (lf 101715094462613) (lf 1679437) (lf 17249009888) (lf 16912924796)) (node (lf 123705863905425) (lf 136904298930377) (lf 3211591) (lf 136353804124246))) (node (node (lf 11074084997) (lf 8707709976289488486540) (lf 127008761233574) (lf 1105987)) (node (lf 10403111059) (lf 680003) (lf 679987) (lf 13892911144)) (node (lf 1269787) (lf 909391) (lf 3178765) (lf 1597519)) (node (lf 29140078338083) (lf 53332555817045) (lf 3408215) (lf 29140078338083))) (node (node (lf 1122313) (lf 169328347856916) (lf 6778593321) (lf 15436144742)) (node (lf 46732801187861) (lf 1630279) (lf 16711876792) (lf 11543412780)) (node (lf 88521223397517) (lf 5839167571) (lf 3522841) (lf 13422420040)) (node (lf 99517413531813) (lf 139103322218715) (lf 3514795) (lf 99517413531813))) (node (node (lf 24740957921293) (lf 101717107974297) (lf 8389501035) (lf 10201235480)) (node (lf 1252047976952643590) (lf 972888033719779464) (lf 208915598884956) (lf 125356405981236)) (node (lf 2214830105) (lf 12618104422856248672278) (lf 3375413) (lf 15302516836)) (node (lf 127004935774371) (lf 123710025162911) (lf 3539321) (lf 127004935774371)))) (node (node (node (lf 1597603) (lf 102816082649251) (lf 8634112179769926238370) (lf 10470088732)) (node (lf 2214731789) (lf 103916399599773) (lf 909415) (lf 125354795368476)) (node (lf 119307280507017) (lf 7315496973) (lf 3252619) (lf 1523791)) (node (lf 2885984291) (lf 1117015867454570696) (lf 3195211) (lf 136354475212896))) (node (node (lf 13221666949) (lf 11879702695) (lf 8121016421) (lf 1695751)) (node (lf 1220629) (lf 1859779) (lf 1859795) (lf 125355600674856)) (node (lf 120407060603027) (lf 1958095) (lf 3244303) (lf 14362001475)) (node (lf 55528357437477) (lf 51133398294557) (lf 3359067) (lf 55528357437477))) (node (node (lf 79791760605864921497911300) (lf 103366442524820) (lf 8120770601) (lf 16912539772)) (node (lf 99516071190675) (lf 7896134315035445444742) (lf 8389615723) (lf 136350985551916)) (node (lf 6936696433977169445004) (lf 5839151123) (lf 3391773) (lf 123158724870216)) (node (lf 125906229469349) (lf 123709890863261) (lf 3539307) (lf 125906229469349))) (node (node (lf 95117487743109) (lf 136901614297241) (lf 7315693613) (lf 126454038577176)) (node (lf 118209782161559) (lf 745539) (lf 141304224653501) (lf 1523894)) (node (lf 6509830173) (lf 119311441649815) (lf 3506485) (lf 16644694136)) (node (lf 127005875298467) (lf 1585320401457348640) (lf 3391869) (lf 127005875298467)))) (node (node (node (lf 2483101701) (lf 1417261) (lf 129757741858980) (lf 11543830572)) (node (lf 10805715081) (lf 139100905971885) (lf 909393) (lf 94569274638376)) (node (lf 119309428072601) (lf 15906480325) (lf 3326211) (lf 15033909344)) (node (lf 15235063971) (lf 14832853203) (lf 3490125) (lf 138553766936676))) (node (node (lf 73735) (lf 16040452263) (lf 843817) (lf 1106004)) (node (lf 46731190509587) (lf 46734143692805) (lf 974951) (lf 98967589650476)) (node (lf 1286173) (lf 53331750363153) (lf 3211543) (lf 15301640259)) (node (lf 55528894341157) (lf 53332555767837) (lf 3211615) (lf 55528894341157))) (node (node (lf 110511187370117) (lf 101717107859607) (lf 109412288176133265261609002) (lf 98966247473176)) (node (lf 99516071190661) (lf 44535120453701) (lf 16980599019) (lf 12080144436)) (node (lf 8117414155484147122316) (lf 981902380672499858) (lf 3309863) (lf 138551887888456)) (node (lf 125905692565637) (lf 1008927827197264028) (lf 3482023) (lf 125905692565637))) (node (node (lf 112710479093893) (lf 136901614182553) (lf 68726792429613) (lf 94568469331996)) (node (lf 7895918115861830975622) (lf 1794253) (lf 1139548160517701820) (lf 1491023)) (node (lf 6509830161) (lf 972895731106496662) (lf 3408193) (lf 15033172052)) (node (lf 1384489) (lf 141302345490641) (lf 3506557) (lf 1384489))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14de2fc85368a6717e429943198b9e0c622d9c5cf0b65167e2ef85dc873b18141ce445f8bae117a29bc5d508bd0e762db839c8a6716e41ce43198b3e0c62042c5330109147629b8084800b147400245198a32001228fc51f0009212e13687d0903709cc40d43eb866e212a02bc03f00ad07ae25e84c4832b0e240ca418f890a063a021c04303d503ae02080ea85870aac161434b865a0faa169c04505a50d0e194834281df010407740ed808203b2166c2b1059901ae023806a80d3011c034433186620d2a1a4c331069103fe02480fe81fb012407e41fd809607f20fdc04b03f50d7e15a835e85970ac4165449b866e126a20bc2b7082d0b6e15982da85af0acc16b42d985660b62452c23d1149214e0a9885282cf0cd40b347d580921f5246fc72308821c5246ec2d5085514e629c808491530f2445448db8492091c0dc85148a27144c00248d9850a098a258c6050961235e109828891ab139414448d3868e1002468c4b70859169607d82648af317bc2f385870bf215e42d28885910a093a191c321064608ba2f5c5eb09dd233e04988cd8092012c13048cb852e23262728215051115762ae808485bf0fd416f836c8abb14cc2f8855c9153033c45448c789aa13ba462c2d5070114e62ec8538918706ec36a43a187420e8c14548c18e3e0f9c38e48bf80f2055a45ec0cb0cb120a602480470c2e20a430945b1869e16c426248bb8572109245cc07d03a208c245bc34f06c5206e132826301ea206a2b9c4d50ae522d621d84510eb522ce0df81b30d6d22c6458845708821ae2458c6ab08861d6a457c1e70bc922b61a783709157102c21548a98ae6093a453c4d50976213629184ee8ae715cc42684ee914b119c10e48a383b2107a450c1c3042608b244fc213034d0f8e1aa83e306d91fbe03c818902c114462f885110009162e2f1858a8b631fbc1b0452587ee14942d8489d82b6055c1cf832307b90fc61bf838106b20fc244dc24f0f8f1f1c1b1459d898a179c2fc85a5019e22142dd42fb8b3a0bea44cc27b099d225e148825a912b1434266489383d209aa448c27104c9223e08585f78f720a9a102c265040a09aa291c5230bed2236065810c91170a4c12a4889877a0d8a443c251110b12bc1b145eb90820d8a2b1c3850999153e23a84ec8a9717ac2a5452b8a56153a29ac5350109149e29385629107066c131488181ce099243fc33d07f916662cc82fa90df1fd4437487d896a21ee07b837e90f30e54267487784ea099243ac17d020d21ce06783bf10dd21c615e87f890df0af41b4486d81ee0992435c2b906d121a61c784c890cf0154086486584ee0e4c266486381ee218613982648f5b032c1b245bb8f5a13122cdc1ed04c5146e2dd82fb0a36166a42fc081046521762f6854d8b9e153242dc2c908411ee63dc854a831f0a6410a8230830f061c0c7485981ee099a42bc40b05aa10ba3d6c7ad049d21560be87e309d916b6065825283cf18142d641e583ca002c0f34853815a14f61d1813a81a7001406985110be214f21f6c3ed06b20dea428c1f3085d213e07b8808909b17ac2fd484b88c2126c11e8288832b0b5440484b7085d06460c880870329059e0b383a507e121261a7836e908f032c12784af06c9211625d84c490871bcc0dd879c908317ec2d3c5eb0b4d20a61c88828907f0d341be483d895613ba41dc837012620e6099828a906f0844144483586a20ed41b345978b2e0bea419c4d509d920c60eb8258905f0a8412b482d8a1e13f2415c213051920a60c58124904f129c1284825894e1312290c54505f614842ce416382c60a2a411c2410125208614d84fc903f07c413047c181b2095a2c2c2a70b0a1f04262481d877a0ff240dc1f1012520663e38364902f071c1054815881610722abc5f90aad148e29185e709890a7e0e7829f04a9204e1c984d0901b094c2b8c80d0ae120461c8838b0efe1fe43c4480f8ffe0bbc17882c50695164e2a185d90b252036291880b8afe0a9a404c2d506fd11fe26a847f09d9201e25484ee900b11ec3fec2270ffa13b2401c01905620acc177480183da09823ffc33106660bc22adc52b0ab51ff62fe856b8bbe15aa3fdc1c504a9149629285ca8ff30d3c1b245518be615422b3c5f90acd15a62b485728fef035c12b45698bd615a23fac3fd0fbb1f742d247f3891213ea3f8c18d0afd1fbe3da85e68e6b1cd400c47ed8dc6075c3ac44d18a1213423f5c3950f091fa631f876301251c4e389862b00311f9e1ca838b0f1d1f9604282fb0a6a17cc2cb47e38f7e0a9a2e6c5cf0b991f861fb87df8bee1f762fc85c88fb70efc0bb83f68c07181430147d989c612e22f4c5eb0bd11f5e205842c8fab059405780fc8fa705bc15347d183e6098a3e7c6090f9b17ac2d847cb8a5615e23e4c5710bf215223e3c5290aed17861e484ee831f063c04944b18bc212c2296c1a9083d015e04280570a6617c429647c58b2a14ee04285210a751f0e0d9824c8f8314ac2f745a98f6217ea294c5290b511efe2bf87bd8bf217da3ddc2710995174e30285d28f7317ac2c04517800a021428985f30a69145600285170a291ede29585848f6b17e42d247b3800a0bec28a85e30b311ec629285728f5f17dc2fc85e68f5b179c0c6c5f90ae106160c6818501250c2618480188f5710ec38547a988761e6a3d3c4470e11) (ReplayFast.packedGroup 6 0xfec437c86f0ba1269e05480ea934b05fc15349a392461c6a4d0c4dd0fc9267e20884b88dc30d0437047c981961f224cec0390599266e0bb80cf054e1fc63f8824e93331ed41b14997836626563e182531327092412380d10a2d21be3db82a682e3031c0b883bf10dd14b6284852c931b263435249918a12132a4c5c98b0cc5263e12987b10b021f4a296c52d0d4a132c4c6c2750ded262e13b86f68a5b1424296454786de151c08349898a1225c24c3c26d0b3520c613d88308d531c6424084870d51261613d897e8c87032440682a7003e190a4c0c23b1301260e09a828a9303068410e497f839e0a4412a497d831a1ed4423496f92de160c3e9496f8a9a25ba061c2710e1d014602880c3021925ee137826692f3086c0d340e981d2145a3f1c7e309e125de26083e70a0d25d623a81bb09da16a412648fd8982079c301836d11fa141a4b9c369121608fe15d87e483f710bc215823f03f525c61c284c892df031c0b7886692db0e3c47249578d3203844ab496b8d0603842f1496981c2165a4b3c0f906b620224b2c29d01b2096a4b1c27104b125863f184ee92bf1ef4277495d8792229a4adc5fb0b4e0d82426c3bd109925363b4894c92b31d5c16a878892af1a6406c85d692ab252c3f2495387861a424a8c0e101b217724a7c41303ee10b2200c3e108012536322873b0fc9252e0bc82a68a371a5414e86d28797146c1e549498d2a03640708018928f0f1423c84ea865b0ca419683f4928b0abc155836092870774360494190d624843f2493f8d96187436287e4927b1db439f86490fc924ee0f383709273103c15b493780fa00ea309c77b002e003400a85f882db1d8c309405380a605b40864935897a212227cc45309f124ce30f8598926303640708712925f1cbc2d6892d848e09240dc85169257036407085f292530ebc1fb403f808200fc0854927856a0adc25c492586520cb41fd492386760eec1fa431386c60c4c1b2491b92360d2a490c2af05560d9248fc48909fd247602981790219246e1a8839b06c50e761a883af07ca0e7248cc0850a6a1624289835306c60d9418982c2922f0cbc196850689f313e43524915857200ea489c6af001a005c00a85c289f313e43934911871e133a487c257033600d406c85f889f313e4392490d892e12fc283490b86a20ebc1b14909858a1072483c4c10f1d241626f848109fd13e627c871a91db1fc41264613801a184a27cc66309f223b2481c0e704d51f262d687c910cd1a260068688918706cc461486b808200fc08444f990d6032c27c890302fa1c7c39084c9071e112438a49038e4206ec40644f990d6032c27c817d0e3e14b6264838f11d513e6481848909f22034259852c91fb0b3c249842a90d7142438f80cb02fa240c225872111fa1224151880d054e1a140d4857f077e10943da886a92071b0c480c1b3101923fe30f851c91fb1c6424484ff0966137c270841d0d520b1447548ed91da1bdc47dc7bb0db923e60be82a691ef121c24087358dce1cd247ac0ab01fd23ce0be816f0d2923c63808017001a00542f148ed8a12198c37b86dd0e3e05f4476871d1182130447882a1054e1a142c183bf0b9a0fda478c27104ae02dc440834f10ea0dbc2a3c1e70a8d23be21f872291db09c43a488eb88aa1c52474c0c7077e0d8a473c40b083d239613884ce86ff12cc25a842f04be0dfa471c40b0e920e2416a88570856012c12f81f903ee202424d835b06121184470c2c90839233e1388254907f10ac217823f093520ee16a840b10ae10ac11f849b03f611840cd841e8f6703443d947cf8a0e1f3c1b6474d875e0eec17d47498712133a3a2c51d0b220b4a3a0c03302c11aa600686a88c9f0034327417b80a605ec086473d88aa10ac16a875c8d8f0034363473986a60d8a39ac017002a00342ef473181c203642f8472f8196093a395c38909911bee1f9850c8dc30cec3f246c7802a005c2dc46a9802e00543894689802e00542ea466787c220fa309c0170c25193e00b80150be1192e2058421083e0c7c16646438f72043231fc3c302ee052231cc793089a1ad231ac6ad0d4e145a2bdc73b0ed2191428b42a9855215ec28b463184860904467462f8426235400b462d919200521d5c4e70755187e12382490a29186e09982868c2f11d435b4613802a17722dbc211042616dc0494605852e20ea00cc647003117e632b85f88be7184c2f945f18ca617c22f1c6270bc5177e31185de8bbb18fc39a45d98c8617722ebc64f0bb1175630b85d68b9f192c2ea45c38c36173a2dcc61f0b85165e31a85b8861b18ec186457b8c72165a01ec03d0af50ace02682b2855318bc15442db86660b6a16bc33305ad0b6619982d88b6f18ec2db42d386560ab4169430d8c620c3200bc01706190036006830c802b005418640198e7a00622fcc74d003117ce33380188be31d2400c45e38df600622efc6e10031177639c80188bb31d1400c45d78d1200622eac7410031173e35480188b871b1c00c45b98e5600622dbc7310031165e39780188af718b400c4307860e0062159c2b300310aa61548018856b0ad400c42b18562006215bc2b70031147e2bd851e8a8b15ec2a240058b86001228cc5d90a3115062f185408b23178c2c845878be6165a289c5f30a2514c62f98530810b17c404245658b0e15922b6c5870ad9)) (q (ReplayFast.packedGroup 6 0x27144b946e1865e2552154c3290dc103a602080e8807b00f4154406183b2018227cc1ff09f127fe139859a8c6b186431a473d88a61cf2427c38b109d26d613a89b493fb09d426749fb84ea1f421cec4dd0739242620589089257037449546c78d9a1b1a327c7770c9d237e46f87248c27139430942db809a0b6a16cc04d05b11c961aa872493f306840fe49f781be075412c49f5842a0a324f9c43d0dc510ae21e87588603026c2504061859201844ed8424810b102c215883f0602118404242d7809a0b5a4f8c1f104c527be2e6849e93db11d4384846b08f6239c0e986c093d7258c4e98956936b26d4267433f867e05fc1fe49e9867e0fea4f3c4d50a0d273e34b80e1139d082606c825881430824050824493cb13b4254837085db02ac132406180c20b2417649e388d610724f0c47b1065270605789c086bb0d7400a49df86c2034416149dd891208724edc31b066116ce0bb83bf0b6527661c784d093af091410649d58526095a4e9c0c7079217aa4e8c29506a9273e2e780d90d2d273627182950515272e1d684fc9393079c42445b38b660fda4e3c4cf09960e3c286429d853a09724e2c2af05560d9a4e1c2950e49219e0be88669383059407f49bf83ee099a4dec00b03f9028610480a1041526ee06780c50cdd26e61e187e0936b07cc4da8430936f102c0ec81c7056610ba344c68f0d111f763ee83f49367102c217883f085607dc272846108ce12e4473841d051e02cc01c82b493631ddc24084870c9d184e27184e70c2526b636081b30d450ece1d983e507ed136619e83f487730ee426c47af8f5e20ca412c3bf0b3917a62bf8581031a17a4412824e935705cc15349a984e603d409549a382e614724cec1f304e6098a0d8c1b10382187c28984d7817a093a239c4d708e613b24ccc7bd077a231a498c255038a24c2403c7bd0f6a0ef4403888891f705f41de83f691df0ed43f248eb895613b21aac3550ded1f1e14e825489b3136427744f189de13b418a83b10b310d56278835511f51c5e129824d0192187a314c61f0172093a1aac71b09e21bec35288eb0c520d543938395071e198c38f8711877a18aa37dc275099518ae065862b0c0217ec3e585a7110918ae065883d09de1cbc25487c68c531324278c6fb0e3e18ac38a838f09e21c6c1a783550e4e23bc33186290e221c5c26788e504ea1b7435280cb089610fc3908723131a11ac4198601125f1edc3e5894b125d263620588e7083a06a415c88199032094a315c4f106d618ac16e82d708aa1a9421e84490e461c84428c40b10a1262e23784d709d9255624a87e48fc31f84277481d8822126a278c4f10e3916ce4cc85c889e323bc33183550e4e18a4388871709e21c7c1c284cf11ca09d436e86a50b66252c28e871b0196207430087cb1177093c46d8252903b13543efc83309de251c23783b512a916ce278871f070a133c13a86a511ca1b7447786630afe16cc0c681a90b5a1c6a278c7df0e420d5439388ef0cc605f427888e50dba0a9c2bf818d0f7a1c6c1de883d0e5d13c60be83550e4e0e2438a871b067a0ef422a881d0d4a17243da87bd09e213bc235847b09521b0c1b081d311751f7e1aa872711de198c23a898b0e3e05f44c683890e2a1c6c19e83bd103a1f7c278498d82fa0d543938475099e239413a86dd0d4a06ec15388550afe12ac0c6824c93170e14267827508961a92477c27711de24a61c984ce814b029407546fb86aa1bea477c3550a191f3e3db87cb12961f3c0dc81ad105f20bc47f824e905f02e428b47cf84a6093406488fe8f8b252c28e460d896e21ea2d9c57f0f7a0d54393883308d611d439088e711dd16961e188c68a5b07dc13544b389fe12cc20f449f867a0fea1aac6f706aa127c13a84550d49127e1aa898d0e2a07fc21f844b0e461c8424f852d11c620ea296c3550a5a1c7c2d2860f0f6e0a9c0be898a8b4b14b438f83550e3a230431487110e2e25dc26d84dd0dee1b842d2449f887e1c8c225872108161c541aa852d0e3e124c24f842b05aa230437b85a584ee198c0be89a88a5f16941f8437788160c04240808591ce267420e4071810a14bc038435586aa16cc267852d0c1a0ddc460460d8a5a1c7c4d1871b0b921ed4267852d0e3e0ddc38e834f13660c4c38a80b7072a198c47480cb0d0a20bc36e437787121c54224843d08aa1c8439186a508160dda1aac4cf0a5a1c7c1cc83e50c1a1f142e385c906aa1ed438e83890e2a1c6c224843d075e0d44390872306c2102c35482b908391f164d583f486ab0d5426083e503ce26dc1b7460d87ca0cf43e287150b8e0e54331871b02fa24a22d9c4cf0a5a1c7c4d68715072a0e24331871d11821c6c26087cf092e26c426d89770c1a16cc42489b781ce099437b49b182fa26a431487110e2e1b823e7c7150e360e2438e834f072a198c0be86290e221c5c3e785990b220b4c4d881e70b8e1b841fd47cf8982136c24a89770f9e183416985cd0b220fec1a0851c935b133c224843d08aa1a9439182dd13590dde37b81f304d309a41bb842e935b1c84205862b135a10bc16b86f7136b0ddc13449b387760aec49187dd8fba0d823e2c33d0e2a0e2438e833b068218a4388871703ce180c4d887c505a6125c4bb89a189b626824d8c3890e3a1c6c26089af869e0db24d6c1f30ded26ae1d7871a9353) (ReplayFast.packedGroup 6 0xd941d680910d9a247c223876e812317bc3e5872d0c6e093c1298199049200ac0df85110b121144161408b8e32033c34780cb0cda02dc47582fd0c2617bc3db85e503ce1dec048808b060a0a24153816b0d5e1dac2db83d9043a058400580828d5f18dc19383e702fe24d428e854101490cde19b86ae90630cdc41886ae91d71c0446d877309d20cdc357843b0eee09d44e3843d0ea1236e19b86af03e625ca31dc3e7109116de271863b011e022c1ec818b1306227c2db40cd819a094a46cc0dd0c5d22ae2ae861f0182093a44fc07d01b60582437c4a91219213e27184fe893f21bc24f44dd89b61374154482b869e0f9c2d940fd81fa0dea275c2bd08ea0d8442084ea81fb0ccc047833501f90cde21f833688fb11f40f743378ee60cdc225876e81fb0e041ad80fc9047236c2d647ff8366094a317c26f04ad0c8e191851c8c370244047830505120a2c10e8853033a096a2b4c29504ad12464d2851c882b077444b43c382fe14ea119c3c3114d00c60e880310465103e03387fe873f05bc2c2433786660cdc4554205809e042c0738204860715a411141ef8366088a0b1c3db07a6005a050c41503de0276271829b014213fc1ed8163013a12443b94163881e0e7a050c1630ee60c0c18282fd11e20bf4182809101421224248c4350edd02860f682750142123a215c50907b213f20b1c4e30536058c04ec61b0139058e14d84e305fe0c841ed850909fe121c192831f0636058c25c81a50511058e009816308561d241af442b8856166c384442b886a11243ad41638c5e09d413f84c702c50686215879a82c7002c00980e506be05840af81630326059c3ea809f07020bcc16c409d84260a6c271862f0016004c00b813907a60a3427f809d0342085c24780a104fe039220ac1ef0ef61e8c10984350f3e103c0e3841f08420c7c248841503da1c3a317c29309ed02860e380a0873f071c20f41ef882607bc4b9842d0c5e09d43878413073d18be20981ef085a25cc317839f89c60a6c25c83eb073d18be0f78413085e0d7426782d7871e0e1416b439f896a13fc1cf83db002e186e10d828889ef09ec3fd4213845e022614b882b042623ac27b861b1046022220dc781019619d2191c24d04a6034430f41a7834e0a5c415821311d613dc384422f834e0a5c415821311d613dc384844b113e1a8c0d3c2970836084c20981f7034e072414b889f105623ac27b832302d608bc3e482d70c5e14b413180f7050918be0fb889f0c5d1f2620981f7085d18be50d84330c5e112c3c0462f913e084c20981f7034e06a43178433089619d43e4875888671adc22486aa845f0a5c109841303ee069c0e4889f11d608bc30d81c309d2287c51282d508660fac25a884f11b128961918213052e186c511c1f7002614b4131811301fd18be109841303ee069c0e4889f0dde112c3504323852e20ac1098a23064618ba511c2970016084c20981f7034e0724475801302c20394510c1f70a5a043c1314a1f802610bc16a89c70a5a09dc07f495989821baa20dc8c90472253a0e1c2971056084c47584f70386106c4ac898d88961e7a118c4350f45070e14b882b042623ac27b8231038626343cf844b0d7908e611c849a931b0a5c109898c943709dc42c49e5928a0304289498d89c60a224acc6bd0c36208a475c82b052e0204317489f83de227a450c4470d6d208e00888a10486208a413c79d08ea1e9227bc1cb066208c227ac6e309e71154350446180d2112435b433189060cc220dc48d090a005a1aec50d09950cc6245801683c71aac082c43d0d710226044844b087e1e6a044c6b7086a1ae2034c44b08aa1d62017c4c704ea09dc01788e511c604143c4402f91ca1bb433986b505ba102c21782cf12b200bc210877f0572032c3fc85a30b5609ac0f387cb0a56039c08488ad0402209a017c40b085a078c28684610836121c24d808906620bcc017806883c7102c16e842f12b2239437684f30ce5041614282810dda1ad4339876b03d2012c0fb81050f320d740d486ed081619cc3b5898f0d2a078c279c77f01960d3c4c641e389e6121c244848109ee13d425c81e3006a00cc00683a702bd0d7620588e7084213cc2438481059212e41ae82b0820b102c08288e7084211ac3bf82b901961fe42d585a70f9617ec475824e820b102c0d48a21143e06a426382530ade15dc2ba87b103ce14a429385fb0406013c0828a2305de1074167846b14362792511c4550eae0ae43bf87f90f1210fc47187949443203450fc0cb0efd263e062898e943b0e341ca82d6864313ec19084fc9437128c276409d82b6057c04e8082907b06343de883d049d0336066861e90570a5c09c84e7105528660658362817702ec39c4a1789c6241427f848711e128561a68362942706f430f4a1182720572443c7b5110d283e108822c941b139c09c828a91ab118c46a4a0b80ea0582504c6010f6e23e22a1c5390a8603ba503c3c9069e17aa502c2711251280e0fb8262940303744ea455d837206b428a41818aba060244fc4130386227a1d5c139075516c625b841c897b12f42d8497984f6132a20ac41512f12716025804d086125ce1998337086116461de84d509de17d4301897703ce0d3c26083e706da17ec2d383610bfe173416f8849065e01041fb83f5013614742c8849705a52466490891892ab))) (q (q (ReplayFast.packedGroup 6 0x1c0625f86768dcf0e5450e80848d9b00bc13b84c10ce212fc33b865b0d5e112c33a46af91c618c622a86688c5b12341ed884e8c0b0f4c1ed88f08b630f4c1ed864e8b531234327457388d611ec20f81d30dad15c614d828a8a5f0d6c25c446790ae0d1c0fc809288cb003400a80170bb110c600a800d002e0062209c457089a1d620acc3ad02b10aa645988c30d3d058e22c82a88117022c0b142138116084a044c08b0111069e04581a6845f022c117433181160cc20e1c08b0385103e045852e801b022c0064015811600521ffc08b0c590fc60458630802f022c00b43ed8116206a1c1c08b07e1061e045818685d7022c30240938116024a0c2c08b03090b1e0b3837c811f022c464862d001a249a02ec0cb10e900be17584bb005e1aec25f87a109821e3c38683ff058e1d741c187a5094a129c207872f0aee14a4047805d0f390e0e25d872509760bac01786bb0e1a103c25f87a109821e3c1ff82c70eba129425384e30e5e15dc29487ad011e0ae43ce840b102a12e41ac89b0858f07cc1c1896705aa0fb421784110826193c16385f087ff0bac25d879707fe103a20dc50f1395103e25d878505d7106c17584c10e0a0e14207441b897e106c17584c10f1a0e143ca83ff0f05106e175802f0982106c1c289fb0d6509a60f98275136a27c440e8268883727ec01786b5005e0ffc35842eb805e130425f84a705d61c2c38286a30e06106c4c4870f0e5e1ec42fd89ed1065106e175840f8e061c1c1ffc4a702fa0eae2b8872e85d712fc175802f07fd0bae1758637005e27f435880cb05d6103c35e86b700bb102c02e42eb805e27f426083ab0992133c28686a509c6106c219840b09720d6435884a5094e0ddc489848705d616c220dc2d5083612dc208880906f6097c0b38431051e08f424d441b85aa237441f842f08ce097c14781671189103e25384c913fa142435e8475049e16a441943ff93fa1ae21d5c6b313fa1c121bfc4a7068b15cc126431186b20eaa175c2b90d990ade0d488e685031e743c787a10eba0c4416a838303ee0fb44b385f113620b2440a402f897600bc3ba87470ca20a043c24195866a1e72017c455005d017625284a701961cbc2bb87b10a5217ec1b288330572278a017c4bf005e1dc43a1864d05021e0a017c4c1005e1cdc320876505021df2017c4c1081e1abc01781ff0202092c1c2819500ba1d3c31987290ea60a0620d84a3094e1cbc3d885810bf61f7a0cac281099d01764b88385099e0e144b3805d01160e1416a83ed0862065421784650092104c15b800d058f0b1c1a282ea80bb022c16a837f12ce012c0fb81f904be249c46283ef07fe024c02e82f0805f1e2438387570f260e24267802f09911abe19a841b898212fc25d841b0cae1e443d1870f08aa1d7c392898d0c370b544d9441b881e12fc20d861b0f2a1424434866d88aa1d6a30dc40f098219b435783850712186a366c7ad0b561f2c39746af8f120b5c1c7868f8eaa113c042878a8cdb130433686370f1119b620781ff0202092c336870705020c9a336c40f0c6e186c471844b0f25186e22a875689bb280c2f8441b89ba12ec20d85cb88961e7220dc4bb0e1a04040ff824b050a106c34d872509c60a6c144891f04c624144c044dd8976129425383ad0c36172c26e87848b970eb420784c1094a129c2e583ad094a129c1c284dd0ef9186e1d684a5094e186c33684dd0f0d19b61ec84bb0c6e106c34d46378a12132230dc3ad081e129425385cb8efe1376065889a8837129c06287f10fa5103e0be84bf0202128c25384dd035206ec20785cb10aa0a9c235857f031a093c20d88e70f05172e20784bf0f06103c26e81bb0f0206cc0d488e70f0e1224367440f82fa032c26e81b90376129420783bb11f215fc2c085830f6a152c2e687ad007e219c0bd89250586162c28e440f82fa129450c85a70b96103a2a3c5030fc113760be8336881f140c1fb4337894e23b415343358946129c4ba43118f421e3c3ae88570f390c16367891f0f010bf61fb831107f503f62a080ee811f0af43d6408b811612fc17e408b811e1ddc04584c4811f0c14047876b11d626443bd408f85fa1d8c07e843d0ea20cd43368701066e09d41a7817d07ce0dac047843504ca1dbc07388f50a8e20c406586e6866b0cdc1ca840e81fb0cdc3b380fd04fe0cce1c684ce864f14242b140fd8ece0cdc1998335064e137413a84c701f913763b387490ea210f417e432789960c1618283368117022c17ec77311b61c02045c08b0eee0cdc17e830584ea1c0217ec08b0eee0bf421e88790ea10bf60458777092e23ac3bd85ed0b9a1794301872d0c6e19b417e85090ed605f4267843d0ea20e243b383e712ee13741fd42fd8116132c3bb408b81161b9c193870111d61dec19b830505fa09b414f87190c260a5427f825503ae123a2dbc2a111b10c9e04586e70e320c9c36688eb0ef60a5417e8613066e023c0e7889710a60a2a193c8eb0ef60a5417e8613043e186a0ccc50f09f5022e2f7876301161f2c3db88eb0ef61cb431b83270e320a6414d86cd0d1e033c153824f04a605cc0cc8249037a145a045c763066e022c3b3870110c619b406585e70f6a17bc3e587b70e5a18dc193872f0b5a12bc0cc8365005602464a5882e81171d8c1a788eb05fa1c6430985e70f6a1dec04583630626) (ReplayFast.packedGroup 6 0x272627186a10d5a1a9c30c86ab0b86001c00d886700ea05840ab83ad07a60f6c0978913073a1164208881d10e60d340d48361049a0aec49949b58e4e213626a884c9033002426189c88013267400442e590620962004c00904de0b943cb89b50d3605dc4e587e70fd60f9c40c49cb80120b9413789c990da0e5a4e3c0d701be17c24dac00909d709bc500872485cb0e5450e808511b20e3413782e50f121d5c3bf86950f260d3c3c5825713a21e6426a83c909d51e2e06b80df022200640fb897a85cb0e541c6826f05ca1d543a9868b07ce0d3c0bb83bf0b660fdc05b85c904ae1ef44e888c70ebd0b961ca8a1d010a0b9403486b085cb0e5450e8085071a267c4da82e50d66113c3c549b584de274412b499f8222224246cc8d90ed70a4c1aa449f8b221d7a172c59108aa1af2004c99d0ed6002413b82e5093e1bb437586e90d020f9c4b8c17710330efc1fb89710b8d127e1728a1d072a127c3c486b50eae1dfc34a834f019e2064042879292b31354503481983760af440c449f872a25643be87530d220f9c0bb849e92b30e544ac89738eaa0464345495988aa101635986b10cfa04661f3811885cb28741ca827705ca101427a468f88aa1b8a202c40512b21a3c4b3c6b30b221ac24acc95906aa0a6c14b879112ce1b624acc6bd05360d52172ca1d072a0b94202c6b5010a01a2172c39509ea0b9435986b1080a24de2c886bc880b09dc1aa88cd08091186042846085cb0b941aa48f58266233404981f904c50b9613b88cd072a24dc4ac897305ca101647a807989c6084c175807901aa101203cc0790312084c27187ef02ae0f4c1ed813506be249c40e800c85cb1d7c17286d8932b016404942e5842625d441f85f900fa1e1c1a783e704ca039c08a884902c216bc0f383ad0f6a171c1b082e507e925d606a80db0bf125ce10f88f512cf0f9c3a586550ef21e1c4b3857d12e3079c440884892cf0f9c153817f04ca23b407389c892b309dc466879109c62564368821305d6259c06a80db0bb1259e03c81890fde055c1e983db026a0d7c40e846492b3087c47ac4e3130615c41318289027223d44c04937943a0e54347c68f0b2224da44ec0d501b6177241fc0f1026a02d441f889c926f1d4c22780850f0100263b587970f1e0f9c00488eb0f1e230e3c28591118500263cb876b0f1e0f9c00488eb8d36236e379878502330d3c3ef40098012046c08888da80131bcc3b58725072e1e5c35d878f07ce1e1447587a509c6046432980090dae0bac3f788c90b6100263c2878f07ce19443a387750012039c42485b503ce24563db88ff934a23b2004c00911d61e942718653107e219c03a81610b620f4c47ac35f1039046626e81190dad1376329821305d617c40c48079026a055a08cc8f501e2046426e48f585ba0d3c32986510e8e1dd42138867012a23b40f3874506d923b60d9856f132923ae3c785910f09236e06a80db137e17c2459c8b30d3605dc06783bf0e4a236c3d2829911bb240436b48db819e135445484af0bd522ce45988c38ec61e92459c6510e8e1dd41de84d509de17fc2e6833f064606cc36b8893852e1c92191c4d5077a13bc30087cb064521e60d488ff049921ce25c8867069a016403a891506c10b2e0c482ca90cf216c41c80928597016403a816100760f6c165485b83f209aa3b5c38d0ed61aea42cc8590a1e1fca42cc6f3019e1e74421885910e51dae1c6838b0ed521662d587cb04a520fe08f8264906307140ea85f08a8f05f425183bd0a8d0b1e1ad80f9058e02d23bdc7fb04ae1dec12a481d89be267a279c02f09e5206e260877c902f1304349480f89821762404c02f12b11fc609a80b48fbf033c2d9407b80f60582366c00d002e1b32211c9a50fc900de01b8422861b036c02c81890249023e186808e805f12ec017477b806a17c2166c2cd01020c740b04777897e1e8a3b9c4c10f111dbe26087908ecf036c49b46cd802a17ca357c29909f5129e06d80d50be1119e2448422880b036c49341ed83da205a1f7c1d900ea00ea0cac05903290cce0328092832b0624096402f832a1c34134802f0cc20e34199833584fe133a199c6a3066e0ccc13489890e1e0cd41c3c70910760dde22a86fc866f12fc38543338d460a04199802f0cc209a41c684c90a1a129c205835509c612e438383590e060ddc478899b090e1a0c14d8605109d0cce351826910760a06225870884d313043824195805e06541348679097e130413987a10f1e07cc42c426984ea0a04199802f05021c0413489fc850309d43e88718832b1abc35d876705021e9419b819486ff224c10143378d5e1aec3b382810f4a142c19b81a9097e1e84017867909821e3c1c3876b0816216c3664337805e19e4260878f070e12fc3d0865306fe0cdc1d6845502d61d74201840507de119a140c5cb098212fc20c845505011d9e35786bb0b96130401786790ece1f9c3b5476789821e3c25f87a1005e19e43b3876b88aa1d723b3c0f705aa1b341c1805f010e203a3b1c29b0e491b3642b896703ee17c2357c6af0d9a24a401784c10ce21d461c284ce8e5b130433846e788aa196a357c6cd0dce0ccc35784c10d66112c3c546e7805e196c26086710e9218c2357c6cd005e1cb426786e7005e196c26086af0ce11cb63808719071a03dc3a482d9081d1c6625f84c10f19)) (q (ReplayFast.packedGroup 6 0x6cc2b3818d044207bc129802308d602dc036815109fd23b63078603122914ce1f3834f0afe16bc153884902fe23b428e853b0a82187c1f180a50e9a226a036c1b307ce159c0c6822103de1f0c03683170956091c124816112ee147c1d684990a660bea3f9c4e30a1e1fcc2e548b3872e0d541cb827709c60a6c1448263047627e2004c3dd000e0e341c5875d0f0a22cc392838d01ee138c00449a78fd621e63c187b3887a1d4a1eec0070f6621e2119c3dd0d2208cc3c349998d7a213435842ad855a0abc39b83e706d9034e26285e70f7a179430181e70f061e1c3be87610e66135446383e701a625dc1e083b106de12642c3853f015121e635a86d188861e5218ac8450bde15b43e587b70bca180c0f3813f09c60a6c0908289041e0c5443c86d0932f138c14d8009916200224a9c69905a21a2a022c041008a0dca4a2c1570d25167614c84e311ae00220ccc4c50bde1edc0cc88f507ce13142f281e70826145c49a832b0922167247ac6eb0d2620943be48c1853620b245fc491126922c614d84e30512086c045882c82430a6c09086e88f6705d408084530d421ab430c86b10d660d3c1f388450bca079c1b78491908a17bc3db80a90a8212423c5c26104760a22199c0470665003e0078135117e024a2cec4430de1048609086ce862b06cc15387c303de094c110817f0956034418b891700e105d6003838b116100261358289047607f2003c1750012167434a8845000e1e2c322873b0ed209bc2f785e70f6e1ef4460879909aa13b4277831504b21ecc07888f50da607240ed801891eb0ee423982a705f605cc29d48c18c5e21ce14a871e8b3b00242ce8844907f13541f3881d82ee26e22cec0090b3a05d400385e503ce207441f80e710e521e61f3893490e718ec453884d12a518ee3c8863b0f0d20fe3d98006903b17bc3db87b3022218bc40cc29502ae1a123d9c26f04c91d1613788cd052a138c317862d81ae037c49341758012001c2ce862d02e91aa64b386bc8c5b09bc0f3862d04ca230438e871b01ce24d2316c26f14011676003859384de21b21abc0db0bbd05d62f28844800f2674003411b82ea27a2069c4c50bde1f2c25783570b7609340dc81ad01a5001e004800702361dfa26fc9a30b09136e2ae80cc817b092405e85ba82371bb426285ef0f961ad408d86950b3a033c1d683c904a61e640dd81b30e3e138c3c986d302c70a6448f411b8dda1ad42c2813f098a17bc32385e70f7a15b43e586450e761da4080816b0302025404b871f02c61e6445383ad078a0ed426d86d311960bac273843101020a5c0b0815d023623d226dc1b30f8611cc129824704921eca0b1c64709c60a6c17582890da6083c0d98220800f00242138101000e0b741c581630c421b7c37286eb0dd20f9c22ec34f098a17942f681e70b9a145c49a82d30b1e16542a283e3075e05fc27043af87ee0bf41d7858687c7180c26d897708ba269c2584163800e0e2c004816308a610120b1c009000e0e2c16e84270202058c26285e70f7a17bc3db85e50c060f8c3be87610e6618f43c383e707eb229c419811f823e279a1f1c4c50bca079c42685930f21058e0038009098a17b42e685e503ce0e2c16e842709be1df4399863d0d621c6c1f3829b09c620e409086cf042620dc44e87e90fde02541d683d307b613841fa816d07c6058a26fc009098a17940f3838b05ba109c08084df0d66164e1f38517126a0b4c2c980a9814a03ac05485ba89bf0e2c00484c50bca079c16e842709be1614209817f09c2145c38e44df801213142f7838b0bca079c3e584270b0a0a6c20982dd02fe138428b846709bd145e1f389ae89bf1cdc26f44e186561d1226fc765132e1b42233c4e30ae204e4465862d08c9116e246884e8827010402288ad0c810f76412831d909a1a72133c1770b090336066824c826f114c3524007800e002409b84510dc504de26285ef0f6e04dc0ccc69102af05dc1534137904a1a2c22b867c823f0ec41e0845b0845001e003811e824313142f7856d0f96179430184e3027e06cc3e1858504a612ac0bf89170512083c0f78221062e008c31e8070823f1ac405ac4550ea5001e0048007016a213435e84570ebd02d614d86a508ae1c5203fc0d104a5001e00484c3072e03dc003811b01aa036c4df8713098a01fc2f3899912e901fe13384e3119a07dc49340078012206408f8121000e26d4261839701ee14b441f84c3072e03dc42d84c50bde1f2c42686f50e9619543bc86570bf202d404988670266184c03f8156816b006c04a807502c2055c1d183dd063a21e401d40078012130c1cb80f70a5a002440c811f09860e5c07b800706b6207405a8137002a0f6c0b083250a1e1402003c0070012206408f84c3072e1a940cc84670e2506662618413081612e41ac86a90331119e27084df001a0b361ed82cb80fe0582003c819023e0024261839701ee138c4c1852d000d08fe2408198800f138c26285e70f6a17bc3e585e50c06272411f82cb0956091c1248917059a001c00d8867012a01d40b083ad128a115c3198516859b249c025826a847f138c31086df0dca1b8c2ef800710ce025403a816102ae0eb41e983db025e00341ce8459103a0d3411f83608597138c3e1824d035206ec166800710ce01d4165816108160eb443942cd8b72173c166840b08cd) (q (ReplayFast.packedGroup 6 0x2f64ed841c810f109c00480f7059e21ec306887d07060e041a68359011a021c0c18167024a09ac02f81fd13f2066c14780bd098a1c9205ec5e70f6a027604e86a508721c8204ec421083e0ae4162833106c2020c0ac4075856601ae0fa826a801303dc16c8383011a021c0c1812504d626f40354007817a00240038795072a10f43ab4009817a00240038075133e258c04e81c503aa25ec2eb409d92c6075c1ca852480eb02f40048273000e01d40888801071a027437887830f1a0d3c1f387df0d32036c06a85d6813b0e541c6809d01b6035408b411590fe22142e44075817a0e34003807502460e541c6809d82a205d203ac47f022a03d4078804901ce02f41ca838d09860024139800700ea1e0c3ad878d069e25141f3836f03ce171c39289f10536024c26c809d075a282c2eb407588fe02f41ca800905ca1ecc1f3811501ea03c402480e7072a130c139834f109216bc0f387b50b8e1c944f88093012a166c2c8843d0c661d3c2cb875f0a3a006c03a829b0b1605841d6843512460b0c1b04525886a0682172c395071a10f43aa41758dd61b8c374868107ce14920a8c1510f65048e37887830f1a046434c4117887a165a05ec00904e605d405e812301e2044408b8258824702f40ba800904e6048c06b80df10020062091c175000e002405e87970f2a09cc12c81d7086e1e4a08bc1c503aa006205ec1750f2e191439d8769000e1e5400486ed098a17bc2f387b70f961ed409180f701e2044408b82db0da21dfc1728695019e02f42dd82531022091c015851507df268c15342e584e610dc3c981ed0032018616483ef00c1048e3cb84c50bce1ed42f787cb0c8a1cec3ca88630f12048c05b86d105ba20443bf834f06261d041728695017a16ec12982470056147c2c6843705850b9606d82e48e8309cc40041238f2e13142f787b704e61b4403381230e6f05ac15346d18f2e1aa6220875685cb035400c417582ea0024139847f01ce03dc078811105ca09cc36886a904b21c4e0e281d50bb91b4612c81c503aa1762349c9c704b10fd62db881886e717b42e687db0b221a720bac17506e61e121d9c43d0eb90bf626285e50bde179c0f386030f6e1ef415682fd0c9a1dc41fa87a285fb13142f281e7055a17b42e6860305fa1d943c886410eaa229c4f383c1076212643f2817f13d10dce0ba800708761e0a17ec86f06dd046e08d875b0d3205dc26289ef0bd9046e26285e50bda079c30185cd055a046c1b9826712a5046e3aa869302ee046c17e89250c821a4c4d0853b0766141c24c82fa82eb00240ba86d10f4a1644431878e8da305d4003843b093f21343d14465909a1e4211ac8f5063a20942c886f4840f21344ba4175801209cc003817500ce11fc073804901e203d4088811508ca1e843f383e711b6212434d81e70f9a171c304872509c60a6c24f809303e20a2410b8235043217c410385b10e81127e1f386510e8e1dd404a849e88cb05d423f80070716039c21d86d0859b0a6c2b882890272085c10c8465059a1762368c78d0d530f9c49a88af0989146e4f88092893f243449189a088ff218400443dd81b61c4a0bac00910c60e5a004c00902ea0f741c687890efe1aa43cc84d508fe258c05b80dd140e1a5223fc1750d521e6426a800907ba127c0038795071a1e241ca875705a21dfc36883c90a36224407380f1115a16bc3de847f0f2607840e680188da31e5416884ef0bea079c45680e711211aa6004897307b9127e467862f01ae037c088873700310f760ba86b5000e1b443cb41758012127c0ba86bb071a1c941ee86a882eb127c358849f0fd61af40ba8966903b280433e47eb893e00242db867d12ee1acc1f3834f0b6602dc275c62f052a1a9224fc009000e127c1c684eb0efa1fac1f389d10f0e135446c881d0d2113ae1ca84c312e6269c1f384eb0b221e8c3af869d0a4b0b440bb83bf0a4a145a4d3c395071a1e34222875492f703c4448497389860f74392449f800e127c4b949778b2600224b9c78508861e0a3f5c26f04ae095406b80df0222177439bc19b12f5127e003849f0e6e1fac40cc5910f491fae42684430f451cde24f800904de1754004884d0b261e4224fc00904de16dc24f869b0e6e0f9c1a789c304ae02dc2d9473784de1756436878e893f16dc26285e50bde079c3db849f07ce24d440c80e7069e0f9c2db826f04ae095405b80d701be16cc2ea819b04c1127e1ee85930e390f76137829504ae0954088897b03361d12004c3dd000e00243cb87950d6a0e54222875680130f7400380090de61bc41ca89f280130f740038009093e1fac3588783088a1d4a24fc973071a1aa44b98395071a1cdc4a2843d093d25162c887a28e6f19043b287370eaa1e441de8945118d25ce3ba87470ca21aec3d28591077a1f9c463875d128b17ec2ff85a70b9a0cfc0f1c3230a6a14740d681b90aba27941a9888880130f7400380090d760e540f1400987ba001c0048945134d1abe27186ae928b24541c6839512e625141f3834f0fbe10f434c49458d260efc06788850afe251248ac69b02ee0efc06788b3901622160c687b51109054621e897280130f7400389a700120f7400388b3072a1f9c46187250fce0d3c00383950f4219443a387750202008e27187f30dae260c2b88289041e23b40118533003622c42f84023825e) (ReplayFast.packedGroup 6 0x1aec00487a1000e01ac34d803301b6035451085f080d71e143798177019e240436b87250532138c03c804f00d501e63c288590eb900ce032872500ca1aec379865300121e8400384e300660a6c41c80790ae2260c14481390be2085c10d8a23012616c403d864e80f31e143c783e70536138c329801b00f215f40f3884901ce0c3443340798f0a1e3c32887470eea040403c86d7054e14cc0bf818d0a3a187c3e140798536194c03c40658012001c03280b708a61ae4044826f01ae037406f80870cfa1ac441586b28113114c35884530d42002435c8065104a19f406d80d51442170a043c0f7081e26fc159407f893e1e0a032c45300ca09bc27586bd098a179c3de86a50b4a2072032c4530c321a9c356807f0d660f9c0f585e50bde179c30187b70f7a019435e8833023e231a032c45300fe1acc35284e30d4207ac2f685cd0bca079c1f386a70d5a002435c800702021ac42028517069e212414d80e71072216c04386ab05a60ccc2c78595024a15140b58064810f0f9c0f585e503ce17b42e6841b069e0b7c25e407f88a61a944cc86a1000e00cc33e88250d6101b60bf858480cb0f8c1d7404f85aa21f407b88c502ce0a2a026c4650ef900ce14d84e3107203dc16389970706216c02680930312049402c852d05650026004879708861ad2007c3ef09b6092426b400980da003c05b80090202013c032878510da00cc3c786f307ce0d3c06e808680cb013c004886d00fe110c49b86b2809f003c05b8009084e21b4032878f0f0a0f9c1a7804f0b6e021e2d9869a809f1e141f386bb0de6236c027869a80cb0194004886d001e02dc04385b708861acc415867c810f0024436800f108a17b42e680870dd60f9c3ed868101b6035445885de810f21142f281e70826040422186ad0d660f9c45f4075852a0952007c009001e01d4436871b0e4e164438e4075820221b4019803910da01d403fc7610c7a1ccc3be803b0f0d01d603a886d098a11941f38a0106e500ce01980398f0a1e942c8878e8067109c133803900661ac201cc84d08861af2007c009001e01fc01c86f31386095a03fc5690de615a403ac4430d41003e007806d80721c92007c24b001221b4007826700d71e3c1f388da801f001c00484e3049613a403587850d621a4414d8121107220dc0e187e90312003c096406b800e002443684e300d61dd43a386510d76194c34d878f053620e41f3806d01ce21242da81e70f6e23fc36b82eb032a1372036c129024e1e2c04f809280d721b427188450bca079c221867d0d660a6c41c83e70a2e24d416880e70d5604a43c58332801300243c2800900cb110c358403b87ce07ac45385e50bde0f041d886030f6e279c24c8422806718f4069400f801e01642ee400980661c9413780330de61aec004810f016e109c027869b02ee0efc480803b0dad013e32887470eea036c06a85f101121b5c01188b10f4900ce01c826f001200cc350884d104a1af433e80db01aa22c42e1403384de13142f685cd0bce1ed4004810f016e001c080804f00ca00cc34088f5077e1f6c333836280cb09bc06d80d50bbe22c442686f4809f13142f787cb0012043c05b8427104a013c18e859d0ffe19fa027c84d098a17bc3e58009021e109c02780b712ea02243ff86d8809f109c4cb403b8b3a1e9441e880a804713541de84ef0c021edc0d982a702fe0c8a004c26f00120f9c1a7802301ce044c1b785b50b5e079c3e687cb0b8e179430487db0b2213143d287750e8e194435d86f30d361c943b184e305120a2c107812f0fe61b5c0d9807f00d9008e00483e704de040401188eb00670f9c1b58427098a17b42e687db033219f2011c009069e09bc08080330eea1d1c32886bb11861bcc392859100461e92019c00904de164421380330dba265c37a4033898a17940f3851706560f9c49a804502021242004c0090d661e3c232803301ce09bc47a871d05361bac3208467062900ce137878f0e3a119447a829b09c620e426285ef0f6e1cdc0038125008e260c45882cd132a1762004c26f00121a8422186f28013002448a8825088619f2004c007010e0024392803b00d60474019804e8013001c21380090076017c035808d023a00cc16380f70266013c13581690eea1d1c32886bb0be227e41f08089051e1b5c26988ed1219013e21380f7009e213426285ef0aca01d42f387b5011a001c004806500be09ac0fe81a3013a0ba421084370e410276213800901ee21ec1c0834d06b2059c04e4075811a09ac0f481fd038622c436c86bd0366080a035c007084e002401d805f058e03dc03a403b8066001c2138009058e03dc092818303120e0c0268093007601ac401403b8706013404980bd0d761c9413581e9046e08ec01d81110dad00ee32887470eea006c0b582a70afa15fc2e9818d0f7a1f0c25584ad0c3e10e4214879d093213c401d40bd8072213401d80bc822301f414b822c817b10fc21a86b680770b2421282f300760c6c0aa814f0c260a2a019c007084e002416380f70066011c02f8111017a0aca088c0f710f60ad405ec19b04d501d61c18075066500e622186a48067109c00482c701ee09bc092816b030606241c18033087e1aea019c04d0126131442685ed0b9a01d401c803305e60ce41fd83fd07c20eb41be84b7096a0d6405e81e505d61c9c09e82a302bd))))) (q (q (q (ReplayFast.packedGroup 6 0x36c03e818f0c0a05843f7818301260904507410f8db61bdc06bc279052a1fec2b489f701ae178a03cc68300f20a843e081c503aa178a03cc68305420952035c70d0dfe1be43128825108a1a0c2f787b70f961bdc271829b00d61c240df807881e7071c2f1400b800e002c38340ed83b60c22005c00700161a8a01cc34f06a603b2019c0c10e71002e01c80f30016001c31286f90dfe1c0c08883e50066189c09186db04fa0d542718295021e0954095c19d0511048e1df86f90c4a05dc067899b101a0a9c1238249037215fc28c85570aaa04c40a44111800e1bfc37c86250016048c019c70f00660442091c1230db604a613e86f709c60a542b4828904aa035c06f8125833a178a091c3bf0dfe1be43128177019e008c2e883f90682266c496880c8243138c14d8982823b04d44fa8014807303cc00387030d0600e4003811c823f13541de84ef0c021f2c28e88ab064504761f387050502115437e883b023710fc38541118db609f444a4039800e00e414040a589c60a6c10a822b0c0a13fa01cc0070dee00e405286db01ba09f44ea40a58e1e0ef426a86ff0df2189427787e10bf605fc2d381e280ff0d4c44d40398dee0404088829b09c61b6c01c8705023a0d3c20c86ff0df2189408d85c70ba217240f387b510920d8c06080d1014a14fc28981ad00fd046e1a7892307ee13640bf83c3134216542c6811b0b5e181c28b890d05a5046e3da89df110900e637b829b02221b6c27186ff0df2189401c86c1135a23b403f85d11246046c08ec3ad142e04e42b8411b8dfe1be431283f702fe13644d086fd121a20ec385411181ba09f4150825d0f8200ea01cc4890546138c109803909fe178c30281df00fa063a079c0f30221045e1f387da81e7001c09f870d0e06209436d895d0e1e1bdc14a84e3105a0e840794113839a07842f8400980be0022088c0070e1a1a8c38186830222164438786f70536138c08980dd04b6260c01d81168223001c02680070e0a1a8c38686830dee0a6c0898111022f11343844113800e1c0c351870d108a17bc37f86f90c4a1b6c0898709037601fa089c6f709c60a6c035411181ba00e401d825a8073035401c410f89c618b42b440f387be143c190403b839a00ea046c4e31059022637e8085087a1c2a03fc7b70f9601e6153824d04a605fc4c9406b905a08fc302403981e600e2005c00b00c3001c383400b800e01841ca8a1d0d4601ac0058709089e1bf2005c40b03f610bc005819b0c9501ae385843d0df9018600386a300c2109c003810100d60dac1f3839705ba1c3431286f90dfe1174381406b800e1c34382838b08ae1bf2031c6d5057a1b22030c0070e16001c351800708861c32026c70d0e062134387404783c207342e1403b83c2178a01cc35b0fe1002616481df0ecd001e003803911ca002401d8063008e0fb201dc009133a00ec003800904e600e4466886305b6019416d8273009a01843d084470139018621a808c807700ec3cb86a90f2900ee003800904e60b6403c8039009a00ec0d0806107ce10d43c1875b069e0af419e87dd077e0ef434c85b70f4501863c784370f1900ee13981d704b2037c2cd803a809b035c0788128808b09cc466886101ea146a01dc1170bad00e6003800904e6133c004899d00721bb401d86950f2e191439d87690efe21142f387b50bde1f2c06785bb04a612bc1b2802b0c3e137a01dc007001200e43ca87970c8e00ec21b80610f2500ee368803980d6002401d8863007100ee004899d00d6022401d823504661ba201dc06b0112002413980070076011c03180670226039c40f80930306049c400810e807701ac044804d0222039c1f3807f108a17940f382ad126a18ec02287610075044e02683e705f90446035800904e6001c4008129021f081c44e406b8012267403540d38a1e027e14d84fd09f623542d8409d8f360bbc0f682c90bad01ae004827300d6022404e83e711d60f9c0f585e503ce099c348888112690226431800880d7002404f806b04e623340038863011210d43d0408984e6019c04488450bca079c05e83e701a61c6c49a80e710020f7409440d384e6019c4f884e3053620e404981890256039c49a84350f0502f621d878c813f0024139800705b201e404f800904e6001c46688df04e627c4271829b1072024c0318189011204b406d859b124d01ae0048273119a001c03580bd10c60b6c032879d04ce1a5a032c06704e607b417782c900ca200a05ec00904e6001c16c8079013f02f4139809f07661e8204fc3e7013d02f63c7875508821e3204fc8810235027647a878e80d7002413988cd000e01ac030808d8f521e72030c27300ce02240f6880310da036c16d8060811303c406a812880d701ac3ce879b08821d62035c50f11be138c14d84fd09f60f4c45a89b0802709dc3a2829509c621b400988cf033e06740354009801209dc00384ce810f09dc436407981ee103a032c0f104c90026004879708a61ad2004c0650012164c3c783e704de1e1403c89710d3501e613783f50ba901ae25c828d009f0e9c1af40338b4a1804011c7b70f96003a004c0650d761bcc00487a10ca21d1c3ba80070f0a00cc3d28591077a231c3c786010bf617fc3db87cb0b4e173400780230d361b5c3928297009e1d7419f83230a6a14740d681b90c3e2794127403380ca) (ReplayFast.packedGroup 6 0x47a008c0110efe001c337803300b60d540be829905361b3c34888f9131e031438185810366152c358827500bb0994073810680b70044003803300ba0d5434881910efe19bc0be84e30e060a2c09780c9043e235c41b80ff0d6209d413289c101f203ec3a485dd0fd204ec1f8805b00ee028c17f834881ff03143e9857f131e155c0dd8149075a0c12064c4e3051604bc14480c502fa1b3c47c8901131e15fc35881bf0aae09d43c0814913e2166c1d6890504390176019805d011e0d5202ec0110efe001c337817d006613a436788f90b061734381835509c620e414582890272017435880a104ea27c4132821d138223543a4884f0ea60eb443f405d841e1dfc47c857f0ace04fc0be87610c7a06cc48081ef08fa0884064846b00e2213c04a83db0fd208640b640118066001c008867300ba03fc14c871e81ff032c369835505361a54479898f0756240415381a9035e06f412486b50b021c1c2bd82750a9602544f8820513ad018e27e832101fd017600380110ce600cc1aa84e305160a24097820f00c6023c34a88f30c8a1cec3b4880b0196155c0c68885028a1cbc2d683ad076e0f1c01284ab095a091c12484ff0a2a11ac02e406386aa138c145812f01961b4c031869511e6263c1d582a7035e06f4124857f0af6155c037814480c70d542718707051604e43698289041e032c322873b0ed2018c2bf82a702f2147407285770aea14a42b58119130210c413183db04ea13fc35a846b03dd0466271828911aa11a442784b9075a2852072c72f142616b2031c0cb031a22142d683ad037e13fc3c98481090e10c2010c3d314210046019800700220d540108299053600b4065818d0f6a221439785ad027a0efc12386150d1a1a0c33f88f9037a1604417854b01c90086019801106aa001c010802d09c6032c0c687b5110a1cbc2d6813d12160eb41df83bb095612b425784ff0c2a1a3414487ad08d6083c015861f00bb018c2cc402180220084016c57f11f10086008817d0196001c0c687b5110a00b439785ad027a0eec47c81bf0afa16040f3854b00ba21d4010810c81ff0e841ef40e590ea05ec07388770cf900b60198355005a023c30e402d806600441aa80070f6a04f407f80950682023c0164063892a14da016c7b509c6032c36088390ae20a240c98139005a018c1d684ff11aa1b1c4c0848704c609d4154406382fa0d8c1fe834d0ba212e4295846910ea2604481402d89c615c409c828913061ed40c680cb0496056412883ad095e13f427f87ad11aa276c15c86c71302121c192826300c6058426380e5005a0bca07fc35501fe023e27181750426232c2b88139011d03fe1aa84e313061ed406584e90d961b0429d82891072083c08c814f0d3e028413a89f104ca087407f84590e921d344aa86c8829f032c22a81bb0372053a08cc7b5121606340ac8251075a0eec3a684ab095a13fc370846b0a6d04561dd833b07f9004601980070cc20d5400882990536197432c89bb02ee04641df89010ce2196c13a8749022a19a2008c66106aa138c30886650cd60a2c09780111192060c32c89bb02ee04641df81490ce215642ab87b10afe1724007887f0cb619a413a87488307138c0ba81390d9900461aa84e3051604bc0088659137605dc045c3bf00f705242ab880a80231974330835509c60a2427488391306004432d827513e20284132821d01fe11a425c8375099d0046271828b0272260c41c813f025e0a2410786110cca19ac12581830036034407285f31202004410d821702d6022c366807b0125060e0d9817f134a15f42bf839d0ace0634111847d049a11c4499417f8366147430f87c30aea15ac110847d00e105d61ed848d09fd05660c688868067001c019866f0efe01b43c240338066001c0ac86730ed21cec322879702d3032c2dd85e9098a12bc2f785e70f961ed412987ad0056057e30f87c482b30544388815580da1e920a8c679109a19ea0a7c1ad123102360f987d6806700cc3c287970e4a138c04683ad077e230434d408d800e00cc33c87970f0a032c0be88b28067001c01986730efe032c262871f0af2023447985848067001c019814f000e20940368659000e198c046c29b011900ce00384c50066053c41288bd0af100ce0038033029f19bc036c17d0b0900ce00384c50bce1ed409e85ef0a5601742f685cd065a15e401980cb01a2198c0aa865b02b201b432e829b029e0542036c1af0a2a01b20acc007098a15e42f7852b00ba179c3da813d0bda173419680d10f96093430f806d80da14720aac4c50bde1f2c036851d0aba187c1264021895e091c12487ad0042144c288853f0b120b0c170851701dd02361d6808c82a3138c46585710272116c366414f89d2070c27183db07a6047436685f3090a085445c413d855e0aac39987ad0cc90176020863d00ba184206ec0dd05390186212841f059224e2003c00700c1048620684811145013629a851d03620332003c007009a1c0a035c7490e090136026806b0241048e28689788243001c38785910e0a0e3419a800a809b01ac003804c82231bd442686f2821f1bac3a486e280ff030403f408983ae0952035c06b001609fc00384cf072a287437e808908921c22079c1d901e501ae00387030016043c003870d0c4e13a4005882500d61a0c36082a30dee070c09085e303a2)) (q (ReplayFast.packedGroup 6 0x5f435f808f11ae1a0406380510ba214ac100810c80a3031c22a86e3077e1b6c0be86e50c42045c08a83fd0dd60d041c4851d0a6a04442c585310bbe014400d85ab06d2112c161406d800e01b406c411f8272244a052c70f04da1af2036c01d005a001c052811f02aa0a54271806d083606a414a825b016e273409784e302fa01ec34d81531059047e0d480070cf619e414a84e3098a096c14485ef0bce1edc3da841b02b10366331806d0e4902960d4835501b209ec138870f0d460a544e6825b014a1a0c1df8150814b06a414a825b139a04fc09c8153014a285c08f4151816e04bc330817d00f61a0a08fc1b70e1103660d48255052a0d72016c011005a001c06c865e805b036401640c384b6034c13686c10d06084c4b2896a805b0ef4003811f005a001c1388660805b007401680c281df1b5c077869a805b06a401640c381860ef4003811f914e19e2061c01d0352030c016c259016e201c01640c3877a13a400e81a9000e164446386710bf617fc0b285a70b9a19a419f866112c602dc4858355077a231c2fd85a70c02156c33586110352096412a80b70526222432c83530c7e04c429c8554803b0044039801d023e0544061801d06aa05440398011003a047c003867b02fa1c3c132826301ce05c434e80c70bee21d20b8c293121e0952020c0410a85054606c815082cb0e2444a41578e120bb42e74151803a0044039811f000e19ec1de866106aa09c413188c70c021edc0ab8293029e233c0cd892a823f001c36d850d0df61bd432f811f0dea0ef426a895f0b91047e47d83e70dd61cac27a411186b603e41be40ef84261cc200ec007002201cc088801d02a203643d2870f0e4e211413685e50bde079c29580ef110218ea077c26d04ca166c07380f910ea17e405b80c703aa1a74149825c81db0974109892a803b001c039815102fa03bc07686bd0d761ab41de801c81db02bc06cc3bd1412231a057c4530f4901ce0578073004e1c1c038c35509c60a544e680d90511016e1ed805a804f01cc057887300e61e5c08f88450bde1edc3e9802680a71e5c42285ef0e3e138c29580c70bce1ed43228769105a0eb405d88b700a61ad4041870680a705bc08380530a85009e039811f015e03b438386950f2e21142f387b50bde15b429586450ed2051c35a871f139a138c09a8289041e059448e8223044211ac18b84ff00e20eb4013836882cb02dc12d819d0032078431c414784da1fec4a4825681db01cc36980af0e3e1a5432384e3042620b40ba894907a6096c218811d01d901ce0578147052a0d54039414780e6047c0be80af06aa2734097803b0117031c04540d9829e02b40a3403b89c60a244e6803b015a03640a3896b0d0613dc09c86a3142e0a0201dc4e3029e15a412d868304f6260c351803b050102962718289139a029405681470d82235c4b5414784e2233c4668035033a249a06cc15310a61a0c0b28890814b053c052825a81a719f434f821301b203842e140a58d8202943414073823e01cc1df806d0e4a034c34d41219262095a039c11f015e01b4039872481a7138c06940fd84da15a4056877a80e7138c4e6812f02fa03f403d807281fb138c063807381a61a6a028c52b0ab601440398146810709b414f402181060082077c651007e217426240af823e004437680fd0d4203bc05786db06aa09d414d82650d02039c085c0c710ea1ee447c40af81de004407e86a10dda047c00386db06aa09d4271828904ca27c42cd828b02ca02bc0b389c106d6043c19e80a10d0204ec29e81710616213c4ee86ee814309d41b5810f0142112437740a189d202840bb84e311ee13fc1ed8735081a048429785de81df047c00886ed00af05f42c286f2803b05f442285ef0bda17342f387b50a560fdc1fe80bb08a20f9c1a0851d0a8203bc0858107003a015a0bbc3d3062103f608f80110dda05f4372862102ee0624153857f0b02160c2ab854b0b9a0d5414d8681018e0efc029811710ea052428e80a701f906260bb811f0022063c34086db03121bb40ff84f5018e064441586ea8323238c21f86f0831f00440ff817709ea0d5427189830ae20a2409c80610313112c377418387120b5446287c906f6097c45288d080c3188c47b84ff00c20f6c0ce87350bbe11a447041778022114c379416d815622420acc0b706c60d343ec81a51256055e0ab8658823f001c008865f023e19841aa82711122098c14a856904aa02ac0cd80350be5053e1388256823f001c32f850f0cc6138c14a89cd09f613f419083a311aa1b3202dc48709fd00ce27188208023016c0198011000e19bc3bf87870e0613543b087330c7a143408f814f0df61ac20a7c1b911f221542bf846f031a1ef427886290ab9047e26a87610e6618f447c88550afe11bc0c687bd0e2e13c203bc3b51299016e008803300ee016c28687990e0e1bec322873b0ed21ad4048c0c5035a06e408c88330c021edc3e580908233032c23c846f01fe15fc4a5882f0fca1ec41da85fb118d03fe0c6883d049e03261da8932818b135406585ad101a1ec40bc85fb118e251c051c98b11dd01de019801100b6032c28687110e9619543bc870f00ee1bec35e407782fa23e440686430afe16040d6818d0a9605ec417405b8a1a001c33586650c2219cc33d8661077a231c30087b70df6196c4d283230372) (q (ReplayFast.packedGroup 6 0x1edc3e5894b0e5e16b41238249035206cc0dc88e708420c7c04c8483013608bc14b8a0d07fe003401e409b8c2a1a1c41740998d8a1874048408581461924048401b800a01dc225801b0e121b6c042846b08f6250c473408580320fcc213844b0e12102c31284d509da17d430085fb0bfa079c3db85a70b3e252c153853b0b2a168422a82d30dfa20ec042870480370064225835509aa02ec00d805904e2188c340809908d611ec47380d503be072c14b85df021604d41438229042206140ae40998032135405d835507e6109c225801b00b209c43108623081613b42fa86010bf617f40f387b70b4e167c4a582a708aa1b8c29d84e10c3616843758085869e23f4456850502061284189834280b3133c488805385ae021200dc6ef0d2e09c4149826304ae07dc0708156800b0064002866b125209dc37f400580ee0064002865b07261a9c30c84d50d4609dc466826504c603d407881f903ee170c04981870036025402c851d025a037c06d86a10cfa187c4544051842605840ad807d026a177a002c019000a1844312800984ee24a2002c35509aa01dc213801907e6014433086f90726026c36d807b0d06062c140840b08aa1bf441d87050012014c1e2847901ee1f8c06880c1000a0602029c34f084e102c00c83f300a602ac06880c1000a0ed4021857f0b5e15842ed82a70132080c0f4842d085e124c167830106e211bc29080ea808706343de824d131624ca002c4d509de0d1430082470f6e159400282a70abe026402182028157102c26a801901ee0eb40554009883206a44d688e7034e0a5c2418009091623c408c85e28157102c26a8253101a15bc2ba87b10132180c29385fb040620cc0f4846b093a10bc40a850705ce100204dc39304fa133a028c35509aa01dc00c83f300a202ac13b866500f6196406483c508f2251c3f186010bfa17fc0c080990136025c2b2859f06320c0422582bb092619d4334840b023610b40f482028193006405582770cca01ec32c835509aa0fcc029844b08aa19d4334811b022a02dc06888291366186c1678671023a06343de824d09de262c064411d8afe16bc2b082a701320dfc07388ac822b02544068253013215d42938114823719d420581a90366239c210865d0916120c16481a7052e1b342f9811989ce260a08ac25306fe1ec402485fb13c220cc32e846b11960bac48484e70d9903de27786010bf61f2c2d38253049e06a4257842105720d9a055c9290155028e225873e80a701ec26a80a70afe1ef405184ee80a3014413882770cbd014603b8019119a099413181f903ee045432f839301ea03dc07881870dd6177c028812d016e036c0294115940a02ae488863080ef01dc05586bc82230f3445b834a821b208c397407780ee00641f9810d0c321a9c35686b902221a8408a80dd81ba0f1431540dd819604640bc82a70afe190c06e4119818a125c26a851d0a76168408c87e508de262c2fe843d0b3e0d0c250411981960ed427786010bf61f2c2d3872f106a045e015861e822b196c13b86a2822309c4351410f854e20342bf81b901fd043603b810d023609dc21f864d0ee21d0c37880910ced035635f86c50c3a1b2c06a410d84e2046a085c3d107ae03a608e84e5002901de00c80e90d72244403b41078c560f14065897d057e0372074c019087e244433640dd8f7a262c07f40d98d321dac467814f1106255a06ac0c5037206b408c40bb8fa61efc2f040ab887e1e8a053c181054d022e1eb816080f7135401186010bc101de21e86aa80bb135402e405789aa27842f086c100ae1a0a00ec7f7003901ce1a3824480db10f43d0406181aa0d5a02fc391030e049c09680f5066501761e4895b0bc100b614a80750fee00b202bc1cf01b9014e4ac868080a3017c02c86e3012607e422286f0808f1e944e384e302550106331867b0ad20a5427189cd006a0a24056819d0be500b60eb8046804f198c148865c803b00740e781c503aa16e200ec69f03b607242e14019803a001c33980110dda00b400c86b50e3e1c1c14a829304da1e6434a88f309aa0f2406384ef0c0214ac02e4019803a00b435a80110dda1c7c383801904da1e5c0208799004e06a403a404192ba051a016c007003a19cc00886ed0e3e00b414a82930f321a5447984d500a100b601681a900220074376871f0e0e001c33980190f2e13142f785e70f6e14ac3da87bd00a61b4c02081b50356138c12d882d016e0eb448e80bb0af5014e003801d00221bb4383871f00321e5c339802d00ae2574029879880af06a434a82131292096a016c011003a1bb438f8707000e19cc039879909aa00b43cb801905261a54479805187922582016c01d00e61e6438f80070ce60044376895d098a1a542f785e70f6e1ef401680410426252420a40418f321b4c453894b08e60f1403b402d803a07fc31c401984e2233c448814f04c600d4055819b00310076008806d000e197c02b8007002201b401686f5003a197c36e86db00821a8413a826501ce014414d810b0d01014636d86a104ea1b7413181f30de20994271828b13820dac21e810e80831b740be86e50dbe014414d82990d021afc06383bf0bee06d40d5807b02f6041c05380e90081014636e84e305160a24097816700a206dc377808b0d02260c09c80610d1d022e0be808a80a31b74271828b025e) (ReplayFast.packedGroup 6 0x2fc0a085150ffa065c112404384da09543fb88308067014401980050a16001402186190d4e1ab435d81690086196c00286bb00321144355839100a605ac26a84c5114e17942f383ad0c061ef4201883307c212742834053800a161435d4043800a010c22987470ca21dd4048404388a61354002801907e61d1c32887750cf21c9403d869b087e1e840218181012e025402986d703662012029c18b0ca60bac11782971196139c32783d70102129c0b0404389aa0a9c2bf87bd1316231c4a3810f076a034406085990aba010a019c03300a31af400280ae8067001401986bb0d42257426285e70f7a278434f8053000a228435d403380a200cc0348453000a00641f980778f42102c37984d501761a6c3ba86510e4a00f414989e108f628342fa86010bfa1edc2cf894b0a76168403b830f0c9e139446a89830226107a03bc4550ca21d1c1a184a109261414370873d06a223f43c74051800a014435d86a10cb61a94351826f1402257433e4051806601a422980768037006c0284077800a1bcc33c87a10e1a09bc132826301e207dc089869280d3114c00285ca80a71a940ee8084807b1bcc36b872501de1052019c005087e10ec35d401b87ae1cd2002c033000a006c00c80530a121bec05582dd007a1c2a029c053000a00cc3d189fb0e1d014e03480770066006c00280a30e16102c4f688330c021f2c39785ad095e06a402940a380ee01a40658033000a006413a809913f61d443ad87710c9a1d0c3c681070b5e152413280e7115a0b8c0844077800a006400d803300d201dc38586db04f6016203bc27513f61d443d186f10f1a166c26a81d7069e27aa034c019000a006c01980690e16198413f805880d309d449480590ced014e20f842108d60ae441988410f5900ce00c80050066142437d843d019100ce019843d00d2001400c83f300a60e3c4fe807680a71d7c3a786330e520372019c00500a610f400c800500660264494866880ef1c3c37f86250df20372034c005003201a428486fb0db614244bc4069800a006c00c843d00d201dc1c284cf04f61b6a03bc019000a006c21e806900ee1c141a780690dee1c3c36d84d504f6075c4e9888b0d0501de03b8069883209d404c89fd12521d7c37186690fda0e1426a898712c61d541a789d30d1608244b440339252198200dc0330032006c2848005099609d438440338146006c0028019086a00cc03480ab81a60062034c09913f61d6a019c019000a00cc0558989057a25f42bf80cb04961bfc38288710b561f2c03440ab803200140558033857a092c284827510ca27ec2b186770ee21e34065897d10e215fc2d587cb0065034e28480c990d21bf2055c661072609fc26840a38036028c00280ab018b1bc44fd86da8157006428489790009028e00d80050032028c21e86db04f6276437e40a38032142437d800480ef198436d8393113100ce13181f300ed006e00d8005003200cc3cf86ef01461db439f864907e61c2406e89fb0f35028e33a800500320e4c4fe8708806700cc002870f04ea098c0f9823081330e3c4fe40338066001404c827508ea135441985f50c02180c3db87cb122e01a636d86250df201a204cc033086a11d426a8005003220cc2fa86010bf6180c3db87cb0b4e245c03b89110fa21b6c37e82bd108d01de32687430de201a62d6872f0382057a019c0050066014e13f82750cc100ce21a8005003200cc26783930fa21982019c005003219dc1c989fd0e15006e00d800500320d5413d898500661e7c36a89e10c021c243db82a702de166c34b89cf13a900ce13d8435122211243ad884b0df9006e002801900360e3c44c401b84f6133c1c98669089219d2002c0330032001400d850910d21aac01e8104803700cc00c800500ee014c350850906aa006c034867d0552263a029c019000a1424019835509c601a414a84fb0642014a03bc03300320014284865b10ca1a8a034c4e305321abc03b848509fa0f3c4894033800a006428488690065014e2478463051100ce00c80050a121154019803d087e1d6a019c4550032001401980530eb206ec284898f06aa006c345403380a60064002806901321b8c284896f00660d5204cc50901321eec37e40998a1227441aa84e3003613ec27e832109020f3c4b7868880ef0f54246850080a7006400285090c6221941bb403d80a61322019c68100370f640194005807a006c00286bd00ee032c3bc874b0caa02642bf8581031a152c086891d0a39026632a87790e9624bc00c83550e1e195c4c689b3059e032c1f9894b0fa614ec2e285bd01321e44025809b88aa1d7a04cc5b50b560d3c1b6831307d2044201ec005003201dc35e86f50e1e09c402c891100d1006e002867b00320024387400580ee001400d803d0d421ab435386190132026c419846b056e031204dc40b0c0217ec3e585a70b5a06a421082b9108d012e30d804b10ad026630b86b7106618043db87cb0e5e16b412382490382252c31a403d807a0062042c69f01a6225a01ec6a304e2016448884328037001426a807700360ca419789170c1e181c305844b0f961ef42cf876d13c2128420586cb08d6107c0d481dd0b5a1b9200dc00500ee006c225808509aa032c20580f7076a0f1401e85ab0c02262c419846b11ce06a42d6880d0aee05e42a68940807b102c1aa84d50176)))) (q (q (ReplayFast.packedGroup 6 0xa6c4c184530d4613142f787b7005a0a9c22887a70f56060437e80f300b6102c2108095142e0b24010402d9306235c44f85e28047000401180390046000c000801b0032138c21d8447005a09cc43187d105b622d434c839100ce0a6c4c1809c805b138c32c8677008619d41ec829b130607cc1f589b70965008e0008023026d00a647b84fe8047000400c801b000600762718453088e19f435b83d90ae20a6c02d8905023d003e0608249049d000e000801b0006198437b801d01ae1b6c26285ef0bce1edc3e587b51356033c12784af0dee138c31286f90dfe1474026800f019a1c2430f8367037a0eb40b186c0803b114c35140038002000c014801d08a600b4352401d8002000c014802304e6218c3e880330bca17bc0f387b7003a26ac01482730fa200cc2f28603019e17bc3e5824f0956245c2f387b50a3a10ec022878d001e1fe2019c1eb0179008e067801b098a17942f785e70c061edc3e587b5049e12ac48b80331356008a019c4530c31008e06787cb049e092412384af04a6138c28e80230d4e18d4026800f037a1adc1b380330d3d008e27180cf004606cc0dd82ab05ea0bdc17c86c5127a00cc1b34029805205cc2c240298c2219ac229865b019e14742a0843b088e114433b84e10cea19a40f984c5015216ec42b85e5095e24ec33840038002006c01480030073198c016c2730fa210ec3914003800609cc3e8802d08761bc2016c2730fa207fc14a802d13ee1fec3fb85cf086e175a001c65f04da000a014c001026e04fc000801b005200e422986a08073138c14a89cd04de18bc14487f7119a01d406f819d060e04ec07a82648057012407d80928053114c32d400389d2010403a40018036001400c86790e4a1c3427180010d7609cc3e887a100061a6c1ec8571053604e421a879d136213fa001c0050d761c9438682730fa2218c16d801b00521bcc3298019027e033c001857f031a094c0d4806d0eba0e44033802b04160bc410681f100e5000e00287250e1a00a437982730fa21e84431878f1356000a015c06704e6138c14c88370516061c02f89a9015a04ec049853d074a234a001c0050ca21dd428e80cf069e1d1c1538003095626841e3889a800719443ba85350aa2033c1a7872509c61d1c01585a30b56180c3e5855b121a0334026824f07d21e74124861f026200940de8003029500ce1d681628057033c27187750ca21d1c189836306ca0eb41db81430fca1024007856f0aea12c42b5861f00560b0436b81630f3900ae23881bd044d003e0668117049d000600286790e4a1c3401486f309c61dd432887470ca600641f980010d360f642b8818b053604d409981390512083c0078093012a1474053857f031a22ec05b80d10fde05fc36b400f842e086425385f10596193a001c3ad0005000600286790e4a1c3401486f3019e138c000857f031a221412983ad0366210c001c1630dad000600286510eea19e4392870d00521bcc3a380230b56033c00783ef054e15bc2a08173006600ac075803900060004124807f062612c41db87e5080e115448c4033895200ca015c0050ca21dd4392870d00521bcc15381730a7217043a380230c1e16ac067801907e600ac3c7891b121a141c3d0849308961e74205873c8057001432885b5115a10fc22a84e0805313a44e1826f0c5e011c12a401b803600ac01480050f4a1de43a5865502d1007e06584c50bde14ac3e587b702de22342dd85ad003e057a014c01b00521bd2019c313134100a6019801b000a1e940ff870f014a00a2015c033003619ec00287a50e1e09cc014c7d108761e8a00dc01b09aa00a40288101019616ec31584c5095e0f142f285ef0bce180c3e5852b0f6a1ef448b85ad10d604f41b2898b005603fa028c029003600cc02880531066278421d846b08ea1b04385870903a6239a029c52300510146291843b118e0ed4419898b09aa251c00c83f3098a17940f38603122e011417d85870a8a163c2df8451093a02a41698507115a0d2a022c665133a1d0a021c677011a19d2014c01b0066001400c83f30e8e19443ba80290cf203743d080431066209c205857280871dd432887470c0217ec3db87cb0b4e1cbc2d6815f0056211a014c0050e1a194c00c827310c61f4416d87a1086a1e7421e875d07220192013c2130ca628341448983042208542f881850086193a00dc01b0066009c4ae84c50bce1ef44f080290dee1b7434286c304da073c3e340298066006c01380290dbe188426a84c50bce1ef44a385e50c06245c453898b076a16140bc87e4808701f4045402989aa13142f387bd128e27844ae81ff114e0ed401481cf0522030c4bf4029898a179c3de898b127e05e42c2402789aa001437987250e1a09b405d869b05261f443d0843501121e7200dc033000a142c014804309aa00641f984c50bca17bc2f381e70c061edc3de891713c201444538833075a0074228849d0a0e0a9c1f0816b0302100c04a801b0cc60e4438a401b80360114013865e803b18444318412803707fc0298273003a1a0435f818b141a27fc46580610035007600e825480a7197c32c865d04da073c07640518cc21b6c13c8056808700cc4ae8029800a1d1c32887750de619e4392870d04da21b43c7834f00860a4414986d70d36278423d83c90c021f8c2b689a30792135402e85eb0052) (ReplayFast.packedGroup 6 0x1c0a018c2950e49002e0058008804b0004374802f00221ba200cc773000a1dfa005c0250032002c018801b005e0044002832704ea1c0a018c0190016202400286e90e06004413a8990801713a413d8071001500660188019003500c60388026804b00940044029831a00a2015c0010f0d0096012802b005b00bc008402b804a00ac00081230dd100ae012800700021d4c374877f0d621c0c02a889102fa039c4474019805e001400c875280531c5c2ae80b911750066017800500310096012802780021c0a012c02504ea27ec3a88719000a21e2012c02500021ac2012c0010169008e37488090009008635884350f0627ec381401f8f06212c381401d80021e0a00cc4550d61001e003800980021e12003c0090032001c00e802f000a1c0c13b84ce803b002400dc0010dd1001e1c683931012001a00cc0090cbe00bc002866e8013002400c867904de1c3200cc27104fa1982005c0370e1d0026000870300021e14000800f00161ac44ce8783097e0024003400b80021e1400d81ff00020064409800b0b26206a00cc00100321e1a00dc0190cf201c433d4019801e13a40ff80010032002c28684c1008a13341c6877c8033003c0008a050f09003e3378001801e006c36e80010e49003e00f8001001d004e0f9826a8003000425d84c50bde14ac065886b0202179c3da813d0f961794301872f003a05a2007c01f0036004c25d8019001e1a041ec84e30536283401484470ddd007e007801309c6006c00f802f097e202437986810db61bc414d802105120a2c2158167014213cc37181830e91007e007801309c6006c0008019000a1bcc34d80cb05360a2401c820f0f3a007c01186d7037e11dc181825280470a6c50684e31306194c1758213004e232412185f10b5200c200fc79d08961aea00ec4ab122d003e000803b0036007400f8001018e00cc2bf818d049e091c25684ab001e16b42ab87b7005e00143ba87470ca205bc00984e300461b5c14c82890516083c0978145029200941d683c7076e147c48f82fb0f3a1254236845e8047003c063816f01ca154c28e806f028a05341db8130803f1bcc00284bf01890076000801b018e05bc00e84bb098a17bc2f3852b0f6a00fc49084530d421ab400f401d8066006c00980010afe06343da8023005a000400d80c702de004c27181010de60a1432887470eea1aec386801d117620dc28e828b04ca025401589c080671f4c000402d8002006c063816f00260a643e9857f0f6a0074011c005094a00bc40488e913121bb200ec6f311ba1aea00dc013003600f400e86f70d0a09b41508120803b006c01686a4803700f40118013052a006c25d8019003a212c34183d9141a285c3d340238026006c25d80010032040401e829509c6273400e802300821a0c3ea83d9006613fa020c26d0082095412b87fb119a03e401a89268047138c14a8289139a270402180230d060f6450687d9142e11a40d284168047138c14a8289139a09b4011825504ae1fec4668035015a0c22020c26d04c900f6000801b007712ec1cf403389c60a5414488d50f56008e041826d1302098200dc01b0e1a00b40098001000a129426082690d4609ec03c806b131205bc37e80330e0d006e00d8013005a1aec3928023139900ce19e88e9077e1fd2016c013000204040ff802d0066130c14180378dee2734271829500ea15a41448035015a0492019c013005a00cc00c8707006e1a0c150870d00761bda01bc001094a031c28185b2806700b4009803304d226243864033805a0014386402d806e12ec00d84bf0f42241c009800113861c9427180330a1e00b403140378032000400984e9020200f439280370d0a0f6427c403d807a006400d8001002601042298032806f0e7c0004033852a138c08085cb081600e401987d904b60d6c1ac80e3136200da020c453007a004c27189cd008612e42058040808702cc02740418036172a01ec01b08a610fc3d0403989c60f64506805b120a193a00dc0710027006c01784bf0976004c37986db0de200e44fd86a08073006c25d8725003600bc00986db101212fc378844b0dde012c3474013803612ec00982690e1a00e4351897904f61d4428640398036004c0ff8269066e112c1c34013803612ec25f80130f4200e442586ba8073004c000801b094612ec3d280bb097e00bc01c803d00ee11ec42a4039803612ec2e540138036130413880390026212c35987490866132c02c850c8073006c25d8725002609c4000801b098200e43a481ff04ca098c07c81f700820a4c0a780e1056611842cb40418002006c251801304e2130401c87490082115434540418176026a01cc27109461e4450180bb102e0a4c3e088cf029e00d44074013800209c400d84bf09461ddc05d80d88003000401784bb0072004c02186f28027010401c80010976004c094870c802700e400084bb002601162c989068027000401c80410976004c39240418072000425d802f0082241c37985930e19010601c8001005e0104021c6db010e2022020c03904fa010201cc00109761984017865f0cf209c401c870113f61b9a020c4cb1252143201cc72d0cf21d243344033881614bc0894027852e009a016c4e3013d008e14a80fc80430a6c0474003852e03a2000c01b00320fcc00080030046198437b86ff0c4a1a0c27183d90316)) (q (ReplayFast.packedGroup 4 0x1e019800713f6000a003c00b000609d40118719000a001c02089d90022233c0a7816d0e25001e38c80050016000c13a859b0046026400c80110062053a001c007004e0094005800304e21d22001c003000e00440388032800f000c005838f0c6d000e01580070052002c001801b005e0014358843f0f0600843c08725009620ea014c0010016000c1c488e50e05000e01a8011006a202400d8041000a001c3b0873307e61c0c26a863d0d62002c01087cf0f02180430788331316231c4f0846b08f21b3c014869107960e641cd890d0a0e1e0c249872511ce205448489c5129e077c00182b0806b00d4019c269006500d602080230016001c4678271029e00d4131819b122200f40b685dc80631df44a8883f0d2100b644c8024804700e40168024802320240088022805b00c401640418f0e1dbc002403d800a151c3b9402d807200b401c850d00021ba43dd87028073002c1c78637007200bc0028787007200bc002800b007a1ac401fc0990e0500f639987610c7a001c3e786011066278423c86cf0052224c348402993161f4c1dc857f00521662010c4d5005e001439987610c7a153c30087cf004100e63928039052a006a01cc03900360a4401dc0010d9d00e601c821f001604fc152896d004d00e600d8293006f00043484033800a) (q (ReplayFast.packedGroup 3 0x8c01283790162001c1af8011001a126c013823d051d00b63d78844800f0c2c1af8006801700ac00f8a0d001500ae465803a8053217c01d4021891600ea00fc2970075005e00b86e8803710ec001401983a600ea003c019000d005e001843b0006007c22986b0802b114c001400d80360082005c015002e00340054027874e0ea425c4025802212e200ec2730049004e009801c804b1f4400e402390a20072010c7d70039006e0f9801c8033104400e401188160072005c0010bb900260b7802f0b09001e27284b8800b111c3c040038012000c003800b07122264008801b005e001401f40118006001c00583890059) (ReplayFast.packedGroup 2 0x2000c0028003000e002423d802c8013003c00b80150d620064001871b0e06006c006800b001200da005c01f0056002c11c80210051003e007800308a610ec358801d0e05001e00180050e06000c3c380150d621c6c21d84e30026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h28 h30 h31 h32 h44 h52 h56 h58 h63 h89 h106 h122 h123
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u52 Z986 52),Z2483,Z3879⟩,⟨Z293,(R Z1441 u96 96),Z2784,Z3962⟩,⟨Z546,(R u101 Z1892 101),(R Z3210 u122 122),(R Z4040 u27 27)⟩,⟨(R Z780 u15 15),(R Z2221 u123 123),Z3616,(R Z4134 u106 106)⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1097 u24 24) u30 30),(R (R Z2591 u116 116) u122 122),Z3903⟩,⟨(R u71 Z366 71),Z1545,(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3981⟩,⟨Z592,(R u101 Z1939 101),Z3328,(R Z4059 u29 29)⟩,⟨(R u65 Z849 65),(R u101 Z2310 101),Z3696,Z4159⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1209,(R u52 Z2655 52),Z3923⟩,⟨Z450,Z1732,(R u63 (R u57 Z3011 57) 63),(R Z4000 u27 27)⟩,⟨Z663,(R u56 Z2031 56),Z3425,Z4092⟩,⟨Z884,Z2343,Z3754,Z884⟩⟩,⟨⟨Z183,(R (R Z1388 u89 89) u95 95),(R u101 Z2729 101),(R Z3943 u27 27)⟩,⟨Z483,Z1822,(R u121 Z3137 121),Z4021⟩,⟨Z704,(R (R Z2138 u44 44) u58 58),Z3509,(R Z4114 u106 106)⟩,⟨Z910,Z2382,Z3833,Z910⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1018 u116 116),(R u57 Z2499 57),Z3883⟩,⟨(R u71 Z321 71),(R (R Z1495 u89 89) u95 95),Z2797,Z3967⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 Z1899 101),Z3302,(R Z4044 u27 27)⟩,⟨Z795,Z2257,Z3632,Z4140⟩⟩,⟨⟨(R u1 Z44 1),Z1108,Z2620,(R Z3907 u29 29)⟩,⟨(R u1 Z401 1),Z1659,(R u57 Z2924 57),Z3986⟩,⟨Z596,(R u37 (R u7 Z1962 7) 37),Z3337,Z4079⟩,⟨Z864,(R u101 Z2322 101),Z3713,Z864⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1245 57),(R u56 (R u52 Z2659 52) 56),Z3927⟩,⟨Z454,Z1754,(R (R (R Z3099 u116 116) u122 122) u123 123),Z4005⟩,⟨(R Z675 u30 30),(R Z2058 u120 120),Z3433,Z4098⟩,⟨Z895,Z2348,Z3759,Z895⟩⟩,⟨⟨Z188,(R (R Z1392 u95 95) u123 123),(R u101 Z2745 101),Z3948⟩,⟨Z497,Z1848,Z3158,(R Z4025 u106 106)⟩,⟨(R Z754 u95 95),(R (R Z2143 u44 44) u58 58),Z3530,Z4118⟩,⟨Z917,(R u63 Z2394 63),Z3860,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1051,(R u121 Z2525 121),Z3895⟩,⟨(R u71 Z332 71),Z1531,(R Z2803 u120 120),(R Z3971 u106 106)⟩,⟨Z576,(R u37 Z1907 37),Z3317,(R Z4051 u29 29)⟩,⟨(R Z807 u96 96),Z2267,Z3645,Z4145⟩⟩,⟨⟨(R u65 Z66 65),Z1127,(R (R Z2645 u116 116) u123 123),Z3914⟩,⟨(R u65 Z428 65),(R u101 (R u65 Z1692 65) 101),(R (R u57 Z2929 57) u58 58),(R Z3990 u106 106)⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R u101 (R u71 Z1988 71) 101),Z3373,Z4084⟩,⟨Z873,Z2332,Z3719,Z873⟩⟩,⟨⟨Z155,(R (R Z1312 u28 28) u58 58),(R u56 (R u52 Z2664 52) 56),Z3933⟩,⟨Z460,Z1773,(R (R Z3104 u116 116) u122 122),Z4009⟩,⟨Z682,(R u57 Z2070 57),Z3443,Z4104⟩,⟨Z902,Z2359,Z3764,Z902⟩⟩,⟨⟨(R Z269 u5 5),Z1424,(R u56 Z2757 56),Z3952⟩,⟨Z522,(R Z1869 u116 116),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4029⟩,⟨Z771,(R Z2194 u44 44),Z3564,Z4122⟩,⟨Z948,(R Z2432 u127 127),Z3866,Z948⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1064,Z2541,Z3899⟩,⟨(R u7 Z339 7),Z1535,(R u63 Z2817 63),Z3975⟩,⟨Z582,Z1931,Z3323,(R Z4055 u29 29)⟩,⟨(R u1 Z819 1),Z2276,Z3665,Z4151⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1165 71),(R u52 Z2651 52),Z3919⟩,⟨Z443,Z1712,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3994⟩,⟨Z635,Z2011,Z3386,Z4088⟩,⟨Z878,Z2339,Z3735,Z878⟩⟩,⟨⟨Z178,(R (R Z1338 u89 89) u122 122),Z2700,Z3939⟩,⟨Z472,Z1814,(R u57 Z3111 57),Z4015⟩,⟨Z700,(R u121 Z2102 121),Z3454,Z4108⟩,⟨Z906,Z2371,Z3823,Z906⟩⟩,⟨⟨Z287,Z1434,(R u56 Z2767 56),Z3957⟩,⟨Z535,(R u37 Z1883 37),(R Z3205 u122 122),(R Z4036 u27 27)⟩,⟨(R u32 Z775 32),Z2211,Z3570,Z4128⟩,⟨Z961,(R Z2459 u64 64),Z3875,Z961⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z991 u24 24) u28 28),Z2484,Z3880⟩,⟨(R Z296 u69 69),(R Z1445 u96 96),Z2786,(R Z3963 u27 27)⟩,⟨Z547,(R u101 Z1895 101),(R u63 (R u31 Z3230 31) 63),(R (R Z4041 u27 27) u106 106)⟩,⟨Z785,Z2254,Z3618,(R Z4135 u106 106)⟩⟩,⟨⟨(R u1 Z40 1),(R (R Z1098 u24 24) u30 30),(R Z2592 u122 122),Z3904⟩,⟨Z386,Z1546,(R u57 Z2919 57),(R Z3982 u27 27)⟩,⟨Z593,(R u101 Z1940 101),Z3331,(R Z4060 u29 29)⟩,⟨(R u65 Z853 65),(R u101 Z2311 101),Z3707,Z4160⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1220,(R u52 Z2656 52),Z3924⟩,⟨Z451,Z1735,Z3052,(R Z4001 u29 29)⟩,⟨Z667,Z2033,Z3427,Z4093⟩,⟨Z891,Z2345,Z3756,Z891⟩⟩,⟨⟨Z184,(R (R (R Z1389 u89 89) u95 95) u123 123),(R u101 Z2736 101),(R Z3944 u29 29)⟩,⟨(R Z488 u106 106),(R u52 Z1828 52),(R u121 Z3138 121),Z4022⟩,⟨(R u71 Z733 71),(R (R Z2140 u44 44) u58 58),Z3512,(R Z4115 u106 106)⟩,⟨Z911,Z2383,Z3854,Z911⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1020 u116 116),(R u121 Z2516 121),Z3884⟩,⟨(R u71 Z322 71),(R (R Z1496 u89 89) u95 95),Z2798,Z3968⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 Z1901 101),(R (R (R Z3312 u96 96) u120 120) u127 127),(R Z4045 u27 27)⟩,⟨Z797,Z2258,Z3635,Z4141⟩⟩,⟨⟨(R u1 Z45 1),Z1109,(R (R Z2641 u116 116) u123 123),(R Z3908 u29 29)⟩,⟨(R u65 Z415 65),(R u37 (R u1 Z1666 1) 37),(R u57 Z2925 57),Z3987⟩,⟨Z597,(R u37 (R u7 Z1971 7) 37),Z3339,Z4080⟩,⟨Z865,Z2325,Z3715,Z865⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1288,(R u56 (R u52 Z2660 52) 56),Z3928⟩,⟨Z456,(R Z1759 u106 106),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4006⟩,⟨(R Z677 u30 30),(R Z2061 u120 120),Z3434,Z4099⟩,⟨Z897,Z2351,Z3760,Z897⟩⟩,⟨⟨Z190,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2753,Z3949⟩,⟨(R (R Z514 u15 15) u27 27),(R Z1865 u116 116),(R (R Z3179 u58 58) u64 64),Z4026⟩,⟨Z758,Z2170,Z3531,Z4119⟩,⟨(R (R Z943 u23 23) u27 27),(R Z2404 u15 15),Z3861,(R (R Z943 u23 23) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1054,(R u121 Z2529 121),Z3896⟩,⟨(R u71 (R Z333 u69 69) 71),Z1532,Z2806,Z3972⟩,⟨Z578,(R u37 Z1910 37),Z3319,(R Z4052 u29 29)⟩,⟨(R Z809 u96 96),Z2268,Z3647,Z4147⟩⟩,⟨⟨(R u65 Z67 65),Z1128,(R Z2646 u123 123),Z3915⟩,⟨(R u65 Z431 65),(R u101 (R u65 Z1698 65) 101),(R u121 Z2939 121),Z3991⟩,⟨Z628,(R u101 (R u71 Z1997 71) 101),Z3382,(R Z4085 u106 106)⟩,⟨Z875,Z2333,Z3722,Z875⟩⟩,⟨⟨Z158,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u56 (R u52 Z2665 52) 56),Z3934⟩,⟨Z462,Z1788,Z3105,Z4010⟩,⟨Z685,(R u57 Z2074 57),Z3445,(R Z4105 u106 106)⟩,⟨Z903,Z2365,Z3784,Z903⟩⟩,⟨⟨(R Z270 u5 5),Z1428,Z2762,Z3953⟩,⟨Z523,(R Z1870 u116 116),Z3186,Z4031⟩,⟨(R u32 Z772 32),(R Z2195 u44 44),Z3566,Z4123⟩,⟨Z952,Z2435,Z3868,Z952⟩⟩⟩,⟨⟨⟨Z35,Z1067,Z2586,Z3900⟩,⟨(R u7 Z343 7),Z1536,(R (R Z2856 u120 120) u127 127),Z3977⟩,⟨Z588,(R u101 Z1934 101),Z3324,(R (R Z4056 u29 29) u106 106)⟩,⟨(R u65 Z840 65),(R u37 Z2278 37),Z3666,Z4153⟩⟩,⟨⟨Z87,(R u71 Z1167 71),(R u56 (R u52 Z2652 52) 56),Z3920⟩,⟨Z444,Z1723,(R u63 (R u57 Z3000 57) 63),Z3996⟩,⟨(R Z647 u69 69),(R u56 Z2025 56),Z3390,Z4089⟩,⟨Z879,Z2340,Z3746,Z879⟩⟩,⟨⟨Z179,(R (R Z1339 u89 89) u122 122),(R u37 Z2703 37),Z3940⟩,⟨Z477,Z1817,(R u63 (R u57 Z3116 57) 63),(R Z4017 u27 27)⟩,⟨Z701,(R u121 Z2106 121),Z3458,Z4109⟩,⟨Z907,Z2375,Z3827,Z907⟩⟩,⟨⟨Z288,Z1435,(R u56 Z2768 56),Z3958⟩,⟨Z538,(R u37 (R Z1888 u5 5) 37),(R Z3206 u122 122),(R Z4037 u27 27)⟩,⟨Z776,(R Z2217 u123 123),Z3613,Z4129⟩,⟨Z964,(R (R Z2460 u44 44) u64 64),Z3876,Z964⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1004,Z2487,Z3881⟩,⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R Z1446 u96 96),Z2788,(R Z3964 u29 29)⟩,⟨Z551,(R u101 Z1896 101),(R u63 (R u31 Z3231 31) 63),(R Z4042 u27 27)⟩,⟨Z788,Z2255,Z3619,(R Z4137 u106 106)⟩⟩,⟨⟨(R u1 Z41 1),(R (R Z1100 u24 24) u30 30),(R (R Z2593 u116 116) u122 122),(R Z3905 u27 27)⟩,⟨(R u1 Z389 1),(R Z1552 u96 96),(R u57 Z2921 57),(R Z3983 u29 29)⟩,⟨Z594,(R u101 Z1941 101),Z3333,(R Z4062 u29 29)⟩,⟨(R u65 Z856 65),(R u101 Z2317 101),Z3708,Z4165⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1232 u96 96) u120 120),(R u52 Z2657 52),Z3925⟩,⟨Z452,Z1750,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4003⟩,⟨(R Z673 u30 30),Z2048,Z3430,Z4094⟩,⟨Z892,Z2346,Z3757,Z892⟩⟩,⟨⟨Z185,(R (R (R Z1390 u89 89) u95 95) u123 123),(R u101 Z2738 101),Z3946⟩,⟨(R Z490 u106 106),(R u52 Z1830 52),(R u121 Z3149 121),Z4023⟩,⟨(R u71 Z742 71),(R (R Z2141 u44 44) u58 58),Z3515,Z4116⟩,⟨Z912,(R u63 Z2385 63),Z3858,Z912⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1022 u116 116),(R u121 Z2519 121),Z3885⟩,⟨(R u71 Z330 71),(R Z1498 u89 89),Z2799,Z3969⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z4047 u27 27)⟩,⟨Z799,Z2259,Z3641,Z4142⟩⟩,⟨⟨(R u65 Z63 65),Z1123,(R (R Z2642 u116 116) u123 123),Z3912⟩,⟨(R u65 Z418 65),(R u37 (R u1 Z1672 1) 37),(R u57 Z2927 57),Z3988⟩,⟨Z598,(R u37 (R u7 Z1973 7) 37),Z3351,Z4082⟩,⟨Z866,Z2329,Z3716,Z866⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u52 Z2662 52),Z3929⟩,⟨Z457,(R Z1760 u106 106),(R (R Z3101 u122 122) u123 123),Z4007⟩,⟨(R Z678 u30 30),Z2064,Z3437,Z4100⟩,⟨Z899,Z2353,Z3762,Z899⟩⟩,⟨⟨Z247,Z1422,(R u56 Z2754 56),Z3950⟩,⟨(R Z515 u15 15),(R Z1867 u116 116),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4027⟩,⟨Z769,(R Z2191 u44 44),Z3534,Z4120⟩,⟨Z945,Z2409,Z3863,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1058,(R u121 Z2532 121),Z3897⟩,⟨Z334,Z1533,(R u63 (R u56 Z2808 56) 63),Z3973⟩,⟨Z579,(R u37 Z1913 37),Z3321,(R Z4053 u29 29)⟩,⟨(R Z810 u96 96),Z2269,Z3651,Z4148⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1158 71),(R u56 (R u52 Z2648 52) 56),Z3916⟩,⟨(R Z436 u89 89),(R u101 (R u65 Z1703 65) 101),(R u121 Z2940 121),Z3992⟩,⟨Z631,(R u101 (R u71 Z1999 71) 101),Z3384,(R Z4086 u106 106)⟩,⟨Z876,Z2335,Z3724,Z876⟩⟩,⟨⟨Z161,(R (R Z1336 u89 89) u122 122),(R u56 (R u52 Z2666 52) 56),Z3935⟩,⟨Z467,Z1799,(R u63 (R u57 Z3106 57) 63),Z4011⟩,⟨Z692,(R u57 Z2076 57),Z3446,Z4106⟩,⟨Z904,Z2369,Z3803,Z904⟩⟩,⟨⟨Z284,Z1429,(R u56 Z2764 56),Z3954⟩,⟨Z525,(R u37 Z1874 37),Z3198,Z4032⟩,⟨Z773,Z2200,Z3568,Z4126⟩,⟨Z954,(R (R Z2456 u44 44) u64 64),Z3873,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1072 u69 69),(R (R Z2588 u116 116) u122 122),Z3901⟩,⟨(R u71 Z362 71),Z1543,(R u56 (R u52 Z2860 52) 56),Z3978⟩,⟨Z589,(R u101 Z1936 101),Z3325,(R Z4057 u29 29)⟩,⟨(R u65 Z843 65),Z2299,Z3670,Z4155⟩⟩,⟨⟨Z88,(R u71 Z1171 71),(R u56 (R u52 Z2653 52) 56),(R Z3921 u106 106)⟩,⟨Z446,Z1726,(R u57 Z3002 57),Z3997⟩,⟨(R Z651 u69 69),(R u56 Z2028 56),Z3412,Z4090⟩,⟨Z881,Z2341,Z3749,Z881⟩⟩,⟨⟨Z180,(R Z1340 u122 122),(R u37 Z2712 37),Z3941⟩,⟨Z478,Z1818,(R u63 (R u57 Z3117 57) 63),(R Z4018 u29 29)⟩,⟨Z702,(R u121 Z2109 121),Z3469,Z4111⟩,⟨Z908,(R Z2376 u106 106),Z3829,Z908⟩⟩,⟨⟨Z290,Z1436,(R u56 Z2769 56),Z3960⟩,⟨Z540,(R u101 Z1889 101),(R Z3207 u122 122),(R Z4038 u27 27)⟩,⟨(R u32 Z777 32),(R Z2219 u123 123),Z3614,(R Z4132 u106 106)⟩,⟨Z966,(R (R Z2461 u44 44) u64 64),Z3877,Z966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1017,(R u57 Z2493 57),Z3882⟩,⟨(R u71 Z320 71),(R (R Z1494 u89 89) u95 95),Z2796,Z3966⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 Z1898 101),(R (R u63 Z3232 63) u64 64),(R Z4043 u27 27)⟩,⟨Z791,Z2256,Z3620,(R Z4138 u106 106)⟩⟩,⟨⟨(R u1 Z42 1),(R (R Z1102 u24 24) u30 30),Z2594,(R Z3906 u27 27)⟩,⟨(R u1 Z398 1),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),(R u57 Z2922 57),Z3985⟩,⟨Z595,Z1958,Z3335,(R Z4063 u29 29)⟩,⟨(R Z859 u89 89),(R u101 Z2320 101),Z3710,(R Z859 u89 89)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1244 57),(R u56 (R u52 Z2658 52) 56),Z3926⟩,⟨Z453,Z1751,Z3097,Z4004⟩,⟨Z674,Z2055,Z3432,Z4097⟩,⟨Z894,Z2347,Z3758,Z894⟩⟩,⟨⟨Z187,(R (R Z1391 u89 89) u123 123),(R u101 Z2742 101),Z3947⟩,⟨Z493,Z1845,(R u121 Z3150 121),Z4024⟩,⟨(R u71 Z746 71),(R Z2142 u58 58),Z3528,Z4117⟩,⟨Z916,(R u63 Z2388 63),Z3859,Z916⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1023,(R u121 Z2523 121),Z3886⟩,⟨(R u71 Z331 71),(R (R Z1499 u89 89) u95 95),(R Z2802 u120 120),Z3970⟩,⟨Z575,Z1905,(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z4048 u27 27)⟩,⟨Z802,Z2266,Z3644,Z4144⟩⟩,⟨⟨(R u65 Z64 65),Z1126,(R (R Z2644 u116 116) u123 123),Z3913⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1677 1) 37),(R u57 Z2928 57),Z3989⟩,⟨Z599,(R u37 (R u7 Z1974 7) 37),Z3372,Z4083⟩,⟨Z869,Z2330,Z3718,Z869⟩⟩,⟨⟨Z141,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u52 Z2663 52),Z3930⟩,⟨Z459,Z1765,(R (R (R Z3102 u116 116) u122 122) u123 123),(R Z4008 u106 106)⟩,⟨Z680,(R u57 Z2067 57),Z3439,Z4103⟩,⟨Z901,Z2358,Z3763,Z901⟩⟩,⟨⟨Z261,Z1423,(R u56 Z2755 56),(R Z3951 u106 106)⟩,⟨(R (R Z519 u15 15) u27 27),(R Z1868 u116 116),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4028⟩,⟨(R u32 Z770 32),(R Z2193 u44 44),Z3563,Z4121⟩,⟨Z947,Z2415,Z3864,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1060,Z2537,Z3898⟩,⟨(R u7 Z336 7),Z1534,(R u63 (R u56 Z2811 56) 63),Z3974⟩,⟨Z581,(R u37 Z1915 37),Z3322,(R Z4054 u29 29)⟩,⟨(R u1 Z817 1),(R Z2270 u106 106),Z3663,Z4150⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1161 71),(R u52 Z2649 52),Z3918⟩,⟨Z440,(R u101 (R u65 Z1704 65) 101),(R u121 Z2942 121),Z3993⟩,⟨Z632,(R u101 (R u71 Z2000 71) 101),Z3385,Z4087⟩,⟨Z877,Z2336,Z3733,Z877⟩⟩,⟨⟨Z164,(R (R Z1337 u89 89) u122 122),(R u52 Z2667 52),Z3936⟩,⟨Z469,Z1813,(R u57 Z3110 57),Z4014⟩,⟨Z699,(R u57 Z2080 57),Z3452,Z4107⟩,⟨Z905,Z2370,Z3809,Z905⟩⟩,⟨⟨Z285,Z1430,(R u56 Z2766 56),Z3955⟩,⟨Z529,(R u37 Z1882 37),Z3199,(R (R Z4034 u27 27) u29 29)⟩,⟨(R u32 Z774 32),Z2205,Z3569,Z4127⟩,⟨Z958,(R (R Z2458 u44 44) u64 64),Z3874,Z958⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1076,(R (R Z2589 u116 116) u122 122),Z3902⟩,⟨(R u71 Z365 71),Z1544,(R u56 (R u52 Z2865 52) 56),Z3980⟩,⟨Z591,(R u101 Z1937 101),Z3327,(R Z4058 u29 29)⟩,⟨(R u65 Z847 65),(R u101 Z2307 101),Z3677,Z4156⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1174 71),(R u56 (R u52 Z2654 52) 56),(R Z3922 u106 106)⟩,⟨Z447,Z1727,(R u63 (R u57 Z3010 57) 63),Z3999⟩,⟨Z652,Z2029,Z3424,Z4091⟩,⟨Z882,Z2342,Z3752,Z882⟩⟩,⟨⟨Z182,Z1375,Z2722,Z3942⟩,⟨Z480,Z1819,(R u121 Z3136 121),Z4020⟩,⟨Z703,(R Z2112 u106 106),Z3505,Z4112⟩,⟨Z909,(R Z2377 u106 106),Z3830,Z909⟩⟩,⟨⟨Z291,Z1440,Z2771,Z3961⟩,⟨Z541,(R u101 Z1891 101),(R Z3209 u122 122),(R Z4039 u27 27)⟩,⟨(R u32 Z778 32),(R Z2220 u123 123),Z3615,(R Z4133 u106 106)⟩,⟨Z970,Z2469,Z3878,Z970⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
