import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1717801 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (node (lf 8265006124671624773784) (lf 16912449638) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115624304800) (lf 68726792478765)) (node (node (lf 112711552868493) (lf 12080701492) (lf 112711552868493) (lf 112711552868493)) (lf 102816082665643) (lf 14027432077) (lf 8255135803)) (node (node (lf 86321931657363) (lf 1490984) (lf 86321931657363) (lf 86321931657363)) (lf 11215841098488869093392) (lf 104576584825608357357961242) (lf 3350935)) (node (node (lf 121508719763613) (lf 12483067962) (lf 121508719763613) (lf 121508719763613)) (lf 106115557187741) (lf 1843297) (lf 3326257))) (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (lf 15235080355) (lf 46734143692805) (lf 69826438324327)) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (lf 11068532859376786292748) (lf 53331750395977) (lf 1711438235534573660)) (node (node (lf 7822122132367603810436) (lf 102266124582956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282405043) (lf 53332555767885) (lf 3244303)) (node (node (lf 6375596055) (lf 1597512) (lf 6375596055) (lf 6375596055)) (lf 139100905971869) (lf 15101321437) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894341157) (lf 44535120437257) (lf 1712305)) (node (node (lf 14026940557) (lf 102264782405656) (lf 14026940557) (lf 14026940557)) (lf 8707709976289488486540) (lf 14698569875) (lf 70927023726655)) (node (node (lf 1261021641035644936) (lf 12080144436) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 169328347742228) (lf 139103053766813) (lf 3195163)) (node (node (lf 53328528793629) (lf 647240) (lf 53328528793629) (lf 53328528793629)) (lf 106115691405487) (lf 59930162520133) (lf 3424585))) (node (node (node (lf 40134926082057) (lf 3359103) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663461) (lf 1925327) (lf 1859795)) (node (node (lf 15944596496403) (lf 12215091228) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 6376022039) (lf 140203706269886)) (node (node (lf 120409073885339) (lf 1491023) (lf 120409073885339) (lf 120409073885339)) (lf 67624193450027) (lf 1826911) (lf 3211559)) (node (node (lf 88521357631641) (lf 16912449615) (lf 88521357631641) (lf 88521357631641)) (lf 9371810785588751483038) (lf 7315742763) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (lf 2617548835) (lf 1597507) (lf 68726792233005)) (node (node (lf 139271) (lf 12483354682) (lf 139271) (lf 139271)) (lf 129205167022243) (lf 14832738445) (lf 16980598971)) (node (node (lf 117110136283283) (lf 1597480) (lf 117110136283283) (lf 117110136283283)) (lf 12953460911) (lf 14832853147) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 12885450816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021045) (lf 70925010329681) (lf 3473717))) (node (node (node (lf 2483200005) (lf 3506535) (lf 2483200005) (lf 2483200005)) (lf 24741763391523) (lf 97926090784102505085681668) (lf 13503516619794991923246)) (node (node (lf 1695919) (lf 1106020) (lf 1695919) (lf 1695919)) (lf 103915460059301) (lf 15101206733) (lf 139105067180221)) (node (node (lf 2080579607) (lf 11543314476) (lf 2080579607) (lf 2080579607)) (lf 12550856883) (lf 53332555702301) (lf 3457297)) (node (node (lf 10805829783) (lf 14227767363) (lf 10805829783) (lf 10805829783)) (lf 9298010295745849426076) (lf 123710025113761) (lf 3473729))) (node (node (node (lf 319495) (lf 3539315) (lf 319495) (lf 319495)) (lf 99517413499043) (lf 1477224663142137864) (lf 974931)) (node (node (lf 7674638256168252833928) (lf 10201137176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719403) (lf 46734814781461) (lf 115457138711704186634747966)) (node (node (lf 10805780631) (lf 13893009460) (lf 10805780631) (lf 10805780631)) (lf 103366241173668) (lf 123709890863261) (lf 3375389)) (node (node (lf 18143888220177) (lf 819272) (lf 18143888220177) (lf 18143888220177)) (lf 106115691372703) (lf 1603340847750594596) (lf 3162443))) (node (node (node (lf 83572078723204) (lf 3473791) (lf 83572078723204) (lf 83572078723204)) (lf 1333091880732508196) (lf 1053962173398220994) (lf 8523800679)) (node (node (lf 46731190509587) (lf 13087506460) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 1540295950055555094) (lf 70927023611969)) (node (node (lf 1286173) (lf 1491044) (lf 1286173) (lf 1286173)) (lf 94905178124557991190806554) (lf 6510338079) (lf 3424553)) (node (node (lf 123708011454623) (lf 123159530176596) (lf 123708011454623) (lf 123708011454623)) (lf 70922862583857) (lf 7181459499) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 3422871587) (lf 811075) (lf 15906726061)) (node (node (lf 385031) (lf 1105987) (lf 385031) (lf 385031)) (lf 1053944579064422562) (lf 663631) (lf 16846250171)) (node (node (lf 99516071190661) (lf 14227767336) (lf 99516071190661) (lf 99516071190661)) (lf 12953460881) (lf 14698569883) (lf 3178761)) (node (node (lf 1302559) (lf 13893107776) (lf 1302559) (lf 1302559)) (lf 106115557138605) (lf 70925010313249) (lf 3391803))) (node (node (node (lf 10000343173) (lf 3539307) (lf 10000343173) (lf 10000343173)) (lf 55528894275619) (lf 116561924366530) (lf 17114718383)) (node (node (lf 2214731785) (lf 16912539772) (lf 2214731785) (lf 2214731785)) (lf 130304007577765) (lf 1728595) (lf 139105000063164)) (node (node (lf 100615985504407) (lf 123156845821996) (lf 100615985504407) (lf 100615985504407)) (lf 12550824083) (lf 68725718556701) (lf 3227927)) (node (node (lf 12819095707) (lf 819267) (lf 12819095707) (lf 12819095707)) (lf 69823350956091) (lf 1859683) (lf 3178821))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 98967120789636) (lf 876623) (lf 1007667)) (node (node (lf 1812127763) (lf 123155503644696) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 1531270608053633044) (lf 115457101795695841518534718)) (node (node (lf 32437673631771) (lf 12080431156) (lf 32437673631771) (lf 32437673631771)) (lf 103366241058964) (lf 139103053717661) (lf 3522845)) (node (node (lf 53328528777233) (lf 14227767375) (lf 53328528777233) (lf 53328528777233)) (lf 105015911309487) (lf 13208400242012121219142) (lf 3293515))) (node (node (node (lf 24740957888517) (lf 10201653272) (lf 24740957888517) (lf 24740957888517)) (lf 1400875) (lf 7315529805) (lf 8523849851)) (node (node (lf 46731190542357) (lf 116558702215196) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 15034122392) (lf 3195139)) (node (node (lf 10478164982626875818004) (lf 105565599039546) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 7010609527555859234970) (lf 8523603999) (lf 3195179)) (node (node (lf 123705863938193) (lf 139652204838996) (lf 123705863938193) (lf 123705863938193)) (lf 1441222253865320496) (lf 15906726059) (lf 3490135)))) (node (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (lf 11476967587) (lf 1613893) (lf 15906480301)) (node (node (lf 1187975) (lf 1695751) (lf 1187975) (lf 1187975)) (lf 59926672416805) (lf 1712335) (lf 70926889607261)) (node (node (lf 117108525670533) (lf 16912449576) (lf 117108525670533) (lf 117108525670533)) (lf 3557187619) (lf 53332555816989) (lf 3244301)) (node (node (lf 2080595991) (lf 12885737536) (lf 2080595991) (lf 2080595991)) (lf 139101174472877) (lf 12987084341976450695200) (lf 3244351))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (lf 29139809902597) (lf 98531217785703672605851654) (lf 1958097)) (node (node (lf 5436088337) (lf 10200875032) (lf 5436088337) (lf 5436088337)) (lf 130303739076749) (lf 745555) (lf 2089087)) (node (node (lf 18143619768341) (lf 139649520484396) (lf 18143619768341) (lf 18143619768341)) (lf 169328347856932) (lf 139103322218715) (lf 3424537)) (node (node (lf 14966841503) (lf 16912449603) (lf 14966841503) (lf 14966841503)) (lf 69823216705567) (lf 7181492323) (lf 3162439))) (node (node (node (lf 40134925950981) (lf 3441021) (lf 40134925950981) (lf 40134925950981)) (lf 56628003282983) (lf 1679555) (lf 13651140118577370775602)) (node (node (lf 10403111059) (lf 139648178307096) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 14295916693) (lf 140203773386943)) (node (node (lf 10404368998033204142098) (lf 12886392896) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 100617260679318) (lf 9298167940976811344028) (lf 3359011)) (node (node (lf 53330676293657) (lf 819279) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866527) (lf 108203214782563297027211302) (lf 3244369))) (node (node (node (lf 9887797121271134789636) (lf 1105960) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 32438747488291) (lf 7315628109) (lf 8523833451)) (node (node (lf 29139004465157) (lf 138548935098396) (lf 29139004465157) (lf 29139004465157)) (lf 35737416605737) (lf 6241869851) (lf 3260675)) (node (node (lf 121506840682651) (lf 12482895930) (lf 121506840682651) (lf 121506840682651)) (lf 9224218816401005428890) (lf 140202699612319) (lf 3457325)) (node (node (lf 123708011454617) (lf 139653010145376) (lf 123708011454617) (lf 123708011454617)) (lf 1441222253865205792) (lf 9224444023324234498218) (lf 3277149))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 8265006124671624741008) (lf 17046683750) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 869299194305052832) (lf 68726792429645)) (node (node (lf 95118293049477) (lf 1490951) (lf 95118293049477) (lf 95118293049477)) (lf 102815948431523) (lf 15906480325) (lf 17114833147)) (node (node (lf 99516071190675) (lf 12482723880) (lf 99516071190675) (lf 99516071190675)) (lf 11215908654132681342992) (lf 14967087323) (lf 3416479)) (node (node (lf 121508719730837) (lf 12483084346) (lf 121508719730837) (lf 121508719730837)) (lf 139101174472891) (lf 53332690051153) (lf 3375413))) (node (node (node (lf 2483101701) (lf 3408231) (lf 2483101701) (lf 2483101701)) (lf 15235113123) (lf 55530236715013) (lf 61030076833839)) (node (node (lf 1433735) (lf 15033171975) (lf 1433735) (lf 1433735)) (lf 11068532859376786243596) (lf 53331750363153) (lf 1711436586065690716)) (node (node (lf 1237015) (lf 105564659515436) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 68725987057749) (lf 3260687)) (node (node (lf 6375858207) (lf 1695811) (lf 6375858207) (lf 6375858207)) (lf 139100905906333) (lf 123710025212113) (lf 3375425))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (lf 55528357404677) (lf 1477224663142154308) (lf 130857723101360)) (node (node (lf 14026940553) (lf 105563317338136) (lf 14026940553) (lf 14026940553)) (lf 8707709974640019669132) (lf 981901281160872082) (lf 70927023595583)) (node (node (lf 1261025489527685128) (lf 13087703092) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103915996995733) (lf 139103322218709) (lf 3244315)) (node (node (lf 35736342749209) (lf 1695816) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405471) (lf 59930162520101) (lf 3457353))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 22542605918217) (lf 1794243) (lf 1859763)) (node (node (lf 29138736029715) (lf 102265050841116) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 1540295950055653446) (lf 1148555359906676926)) (node (node (lf 120409073868947) (lf 1695926) (lf 120409073868947) (lf 120409073868947)) (lf 11585104751532957909034) (lf 6510338139) (lf 3227943)) (node (node (lf 106113677910173) (lf 16913129596) (lf 106113677910173) (lf 106113677910173)) (lf 9371810785588483047582) (lf 7449960547) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (lf 2885984291) (lf 565315) (lf 13429720636300764741676)) (node (node (lf 253969) (lf 12885426183) (lf 253969) (lf 253969)) (lf 837765199746654370) (lf 15906480269) (lf 17114816747)) (node (node (lf 86321931657349) (lf 589864) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766673) (lf 14967070931) (lf 3522821)) (node (node (lf 8117414157133615939724) (lf 13087801408) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399599773) (lf 53332689952801) (lf 3506485))) (node (node (node (lf 4630683653) (lf 3539303) (lf 4630683653) (lf 4630683653)) (lf 29139809902627) (lf 97926681079912863791333380) (lf 13503584176538449985582)) (node (node (lf 927837191354318982) (lf 835591) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739125925) (lf 14027432081) (lf 139105067049149)) (node (node (lf 2080563219) (lf 11543371820) (lf 2080563219) (lf 2080563219)) (lf 12282388643) (lf 68725987057693) (lf 3490065)) (node (node (lf 12819112095) (lf 14228676692) (lf 12819112095) (lf 12819112095)) (lf 1564735) (lf 15101304993) (lf 3506497))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (lf 99517413499013) (lf 647245) (lf 974899)) (node (node (lf 1543675923) (lf 10201194520) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 51132995510293) (lf 115457138711704186634616894)) (node (node (lf 10805780629) (lf 116560312827956) (lf 10805780629) (lf 10805780629)) (lf 103366241173652) (lf 139103322218653) (lf 3391773)) (node (node (lf 35736342732825) (lf 835656) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117047) (lf 1603336999258325028) (lf 3195211))) (node (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (lf 1333088032240467976) (lf 1679437) (lf 1040503)) (node (node (lf 46732801122323) (lf 10469572636) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 1843413) (lf 70926889394241)) (node (node (lf 51129505521691) (lf 1491046) (lf 51129505521691) (lf 51129505521691)) (lf 105015911211163) (lf 69825498701855) (lf 3457321)) (node (node (lf 88521223381137) (lf 14227898452) (lf 88521223381137) (lf 88521223381137)) (lf 70922862583841) (lf 109412288176133265261609002) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (lf 6644129827) (lf 1614019) (lf 139104127639725)) (node (node (lf 647199) (lf 1597575) (lf 647199) (lf 647199)) (lf 1417261) (lf 647239) (lf 16846119099)) (node (node (lf 117108257235077) (lf 15033172008) (lf 117108257235077) (lf 117108257235077)) (lf 864788446912544912) (lf 1810525) (lf 3326217)) (node (node (lf 2214846491) (lf 116561118134336) (lf 2214846491) (lf 2214846491)) (lf 106115557138589) (lf 70925010214945) (lf 3473723))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (lf 29140078370853) (lf 112163408068740) (lf 1144045712696787118)) (node (node (lf 3288473609) (lf 17046683655) (lf 3288473609) (lf 3288473609)) (lf 103915728511117) (lf 696403) (lf 139104999932092)) (node (node (lf 100615985488019) (lf 11543543852) (lf 100615985488019) (lf 100615985488019)) (lf 6863008549520194945170) (lf 68725718491165) (lf 3277079)) (node (node (lf 14966579355) (lf 1597540) (lf 14966579355) (lf 14966579355)) (lf 69823350956079) (lf 6913040483) (lf 3195205))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (lf 98967590576260) (lf 876611) (lf 811091)) (node (node (lf 82814444134824463330082835) (lf 10201366552) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468971) (lf 12544200348022960848916) (lf 140204578824415)) (node (node (lf 32437539397651) (lf 138550545711156) (lf 32437539397651) (lf 32437539397651)) (lf 105015642841239) (lf 139103053652125) (lf 3440927)) (node (node (lf 53330676293661) (lf 14228774996) (lf 53330676293661) (lf 53330676293661)) (lf 105015911309471) (lf 13208400242012121219110) (lf 3342667))) (node (node (node (lf 42334217805837) (lf 10469212167) (lf 42334217805837) (lf 42334217805837)) (lf 32438747504683) (lf 6241755205) (lf 8389615723)) (node (node (lf 29138736029701) (lf 123155772080156) (lf 29138736029701) (lf 29138736029701)) (lf 26941189365801) (lf 1794139) (lf 3219847)) (node (node (lf 10478164982626875817996) (lf 12482797626) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 9224227824150620029098) (lf 105785658228184424664121374) (lf 3244331)) (node (node (lf 123708011454621) (lf 15033204832) (lf 123708011454621) (lf 123708011454621)) (lf 1441222253865320480) (lf 16040943843) (lf 3539287)))) (node (node (node (node (lf 873787397950718084) (lf 3457381) (lf 873787397950718084) (lf 873787397950718084)) (lf 12013838499) (lf 46734412161093) (lf 139104127393965)) (node (node (lf 1302673) (lf 1105999) (lf 1302673) (lf 1302673)) (lf 59926672416781) (lf 1827023) (lf 70926889492573)) (node (node (lf 117110136348821) (lf 17046683688) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 68725718605909) (lf 3326221)) (node (node (lf 4228112411) (lf 138551351017536) (lf 4228112411) (lf 4228112411)) (lf 139101174472861) (lf 106390194929471084095471648) (lf 3277119))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (lf 55528894308389) (lf 44535120453701) (lf 1958065)) (node (node (lf 5436219409) (lf 94568200896536) (lf 5436219409) (lf 5436219409)) (lf 6936768500368374268044) (lf 679955) (lf 70927023824959)) (node (node (lf 13745439023113) (lf 12215287860) (lf 13745439023113) (lf 13745439023113)) (lf 169328347856916) (lf 123709890977949) (lf 3473689)) (node (node (lf 1318945) (lf 16913031292) (lf 1318945) (lf 1318945)) (lf 11732417495893935505438) (lf 6913024035) (lf 3227975))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 22541666230281) (lf 22541666230281)) (lf 10846892702916925472774) (lf 1794253) (lf 2056419)) (node (node (lf 14161240211) (lf 10469310492) (lf 14161240211) (lf 14161240211)) (lf 91277957943850287122169894) (lf 14832803989) (lf 140204511707358)) (node (node (lf 10404369013426501148690) (lf 1491011) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104465886920854) (lf 9298167940976811278492) (lf 3457315)) (node (node (lf 53330676293649) (lf 1695844) (lf 53330676293649) (lf 53330676293649)) (lf 140200551833775) (lf 1925227) (lf 3342673))) (node (node (node (lf 95117487743109) (lf 11543085063) (lf 95117487743109) (lf 95117487743109)) (lf 58827831861283) (lf 7315496973) (lf 8523833435)) (node (node (lf 46731190509573) (lf 139648446742556) (lf 46731190509573) (lf 46731190509573)) (lf 26941055115281) (lf 8255168603) (lf 3285391)) (node (node (lf 121506572230805) (lf 13893058618) (lf 121506572230805) (lf 121506572230805)) (lf 9224227823600260169882) (lf 1008928926708908190) (lf 3522861)) (node (node (lf 123708011454609) (lf 835684) (lf 123708011454609) (lf 123708011454609)) (lf 106115691421873) (lf 1941613) (lf 3342685))))) (node (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 8265006124671490523280) (lf 139654889193596) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115624206496) (lf 68726792429613)) (node (node (lf 112711552966797) (lf 1491079) (lf 112711552966797) (lf 112711552966797)) (lf 129205167038635) (lf 13758931085) (lf 16980599019)) (node (node (lf 99516339626131) (lf 12885426216) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783085) (lf 14832853203) (lf 3449251)) (node (node (lf 6936696433977169445004) (lf 138550948364346) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399665325) (lf 70925010329693) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3424615) (lf 4630585349) (lf 4630585349)) (lf 8338730055520019054755) (lf 55531042086981) (lf 69826438324271)) (node (node (lf 1433759) (lf 15033491552) (lf 1433759) (lf 1433759)) (lf 97318390292645) (lf 12396576851988690042896) (lf 1711438235534458972)) (node (node (lf 17044108140563) (lf 11543273516) (lf 17044108140563) (lf 17044108140563)) (lf 12148170915) (lf 53332555767837) (lf 3293455)) (node (node (lf 86441664369572614550798358) (lf 1597519) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7084401006900703232156) (lf 15101321425) (lf 3408193))) (node (node (node (lf 73735) (lf 3424627) (lf 73735) (lf 73735)) (lf 55528894275589) (lf 1477220814650114056) (lf 1007735)) (node (node (lf 11879587985) (lf 10201096216) (lf 11879587985) (lf 11879587985)) (lf 8707709976289488437388) (lf 1744981) (lf 69826438225983)) (node (node (lf 1261025489527668744) (lf 12080185396) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 99517816152213) (lf 123709890928797) (lf 3277083)) (node (node (lf 53328528793625) (lf 14227767368) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117051) (lf 59930162274341) (lf 3490121))) (node (node (node (lf 84122371432581) (lf 3408255) (lf 84122371432581) (lf 84122371432581)) (lf 26940786647049) (lf 1925315) (lf 1728691)) (node (node (lf 46730922074131) (lf 105563585773596) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 1540295950055653398) (lf 70927023841377)) (node (node (lf 981871590655615122) (lf 14228570196) (lf 981871590655615122) (lf 981871590655615122)) (lf 11585104751532957909018) (lf 69825498701915) (lf 3375401)) (node (node (lf 123705863954589) (lf 17046683727) (lf 123705863954589) (lf 123705863954589)) (lf 1581121) (lf 8255299691) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (lf 3422855203) (lf 581699) (lf 13429788191944845393964)) (node (node (lf 385041) (lf 12886007872) (lf 385041) (lf 385041)) (lf 1053937981860438178) (lf 8707854109071898083468) (lf 17114816731)) (node (node (lf 99516339658901) (lf 647208) (lf 99516339658901) (lf 99516339658901)) (lf 12953460909) (lf 16846151899) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 12885491776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100906021037) (lf 70925010329633) (lf 3522869))) (node (node (node (lf 4630814725) (lf 3359083) (lf 4630814725) (lf 4630814725)) (lf 55528088969251) (lf 97926681115943859833552900) (lf 17114718443)) (node (node (lf 1187857) (lf 1106022) (lf 1187857) (lf 1187857)) (lf 130304812884139) (lf 15101206673) (lf 139104127525053)) (node (node (lf 10256524826167014998022) (lf 13892943916) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12282388627) (lf 68725718556749) (lf 3490067)) (node (node (lf 14966595743) (lf 15033172035) (lf 14966595743) (lf 14966595743)) (lf 35738356244527) (lf 15101206689) (lf 3522881))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (lf 98967590576290) (lf 630851) (lf 1007715)) (node (node (lf 1812111379) (lf 13892780056) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 1531274456545771588) (lf 115457138711704186097745982)) (node (node (lf 720660063086346376) (lf 123157382692916) (lf 720660063086346376) (lf 720660063086346376)) (lf 99517749035156) (lf 139103053717709) (lf 3440925)) (node (node (lf 53328528777241) (lf 16912449608) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117039) (lf 13134568224772871192612) (lf 3244363))) (node (node (node (lf 24740957921293) (lf 3539327) (lf 24740957921293) (lf 24740957921293)) (lf 1333091880732508168) (lf 5436448837) (lf 974951)) (node (node (lf 15944596496389) (lf 10469629980) (lf 15944596496389) (lf 15944596496389)) (lf 16040452263) (lf 1745049) (lf 3162371)) (node (node (lf 51129237069845) (lf 16912924796) (lf 51129237069845) (lf 51129237069845)) (lf 138001528610971) (lf 8523604059) (lf 3506473)) (node (node (lf 106113677893785) (lf 14227914836) (lf 106113677893785) (lf 106113677893785)) (lf 70922862469153) (lf 16040960235) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (lf 87650737709102135901454371) (lf 1728707) (lf 16980484301)) (node (node (lf 647215) (lf 589831) (lf 647215) (lf 647215)) (lf 59926672416811) (lf 778319) (lf 9372081034554964132026)) (node (node (lf 117110136316053) (lf 819240) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 53332555817045) (lf 3178765)) (node (node (lf 2214846487) (lf 123158187999296) (lf 2214846487) (lf 2214846487)) (lf 139101174472885) (lf 12987084341976450695248) (lf 3522875))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (lf 24741763391493) (lf 116561454579844) (lf 1958125)) (node (node (lf 5435957257) (lf 17046757502) (lf 5435957257) (lf 5435957257)) (lf 103915460010125) (lf 6107603027) (lf 1139548160517701820)) (node (node (lf 711652314142883974) (lf 11543560236) (lf 711652314142883974) (lf 711652314142883974)) (lf 1482805) (lf 105180088500219139439820828) (lf 3375385)) (node (node (lf 12819095703) (lf 835651) (lf 12819095703) (lf 12819095703)) (lf 69823350956063) (lf 7181475939) (lf 3227973))) (node (node (node (lf 22541666164741) (lf 3391869) (lf 22541666164741) (lf 22541666164741)) (lf 1368103) (lf 12175328519692063703106) (lf 811059)) (node (node (lf 10134659219) (lf 10201382936) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 1531274456545656852) (lf 140204578824383)) (node (node (lf 50031738724379) (lf 139650057355316) (lf 50031738724379) (lf 50031738724379)) (lf 104465887019174) (lf 9298167940976811344076) (lf 3473695)) (node (node (lf 35736342700049) (lf 15033172047) (lf 35736342700049) (lf 35736342700049)) (lf 140200551866551) (lf 13208400238163494748198) (lf 3178833))) (node (node (node (lf 9887797112474236461060) (lf 10470088732) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 32438613270563) (lf 7315497029) (lf 8389615707)) (node (node (lf 46730922074117) (lf 10469802012) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622125) (lf 6376104027) (lf 3227907)) (node (node (lf 10478164982626875768844) (lf 13087752250) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 9224227824150620029082) (lf 140202833862875) (lf 3391789)) (node (node (lf 106113677861009) (lf 15033221216) (lf 106113677861009) (lf 106113677861009)) (lf 11806492703664705503264) (lf 16040943787) (lf 3359067)))) (node (node (node (node (lf 1089541) (lf 3506533) (lf 1089541) (lf 1089541)) (lf 15235063971) (lf 55530505183301) (lf 1135037413930401964)) (node (node (lf 1433745) (lf 1695879) (lf 1433745) (lf 1433745)) (lf 11068262641749675245580) (lf 1958095) (lf 14020102025499227553884)) (node (node (lf 117110136283269) (lf 98967589650476) (lf 117110136283269) (lf 117110136283269)) (lf 3959840803) (lf 51133398294557) (lf 3162383)) (node (node (lf 6375596059) (lf 139650862661696) (lf 6375596059) (lf 6375596059)) (lf 103915996946589) (lf 12987084341976450596896) (lf 3309887))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (lf 55528088969221) (lf 40136939708425) (lf 1941713)) (node (node (lf 82209907429036952849055752) (lf 98966247473176) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709976289488486564) (lf 14698586323) (lf 70927023792191)) (node (node (lf 18143619768329) (lf 102266661453876) (lf 18143619768329) (lf 18143619768329)) (lf 1387137825643986964) (lf 139103053766869) (lf 3490073)) (node (node (lf 18144022470681) (lf 17046683715) (lf 18144022470681) (lf 18144022470681)) (lf 11732696719070832476190) (lf 15772442787) (lf 3375433))) (node (node (node (lf 40133852274697) (lf 3506557) (lf 40133852274697) (lf 40133852274697)) (lf 10847144907794593103878) (lf 1925325) (lf 2056403)) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702699) (lf 14295802005) (lf 140204511707326)) (node (node (lf 102815008792731) (lf 1597622) (lf 102815008792731) (lf 102815008792731)) (lf 855784546461073558) (lf 9298154428528259072156) (lf 3522851)) (node (node (lf 87046200935750735069642768) (lf 835663) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551833759) (lf 7449976939) (lf 3375445))) (node (node (node (lf 95118293082253) (lf 11543830572) (lf 95118293082253) (lf 95118293082253)) (lf 10994520702001000833058) (lf 14027432133) (lf 8523833403)) (node (node (lf 46732801187861) (lf 11543085096) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605713) (lf 6376087579) (lf 3293443)) (node (node (lf 121508719730843) (lf 116560715481146) (lf 121508719730843) (lf 121508719730843)) (lf 106115557187765) (lf 9371954918371161129118) (lf 3359023)) (node (node (lf 7084274890716363292816) (lf 16912449636) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691421857) (lf 68726792478821) (lf 3211615))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1335331) (lf 106115489988768) (lf 59930162339885)) (node (node (lf 918828891648401540) (lf 12482723847) (lf 918828891648401540) (lf 918828891648401540)) (lf 129205167055019) (lf 15906611405) (lf 16980599003)) (node (node (lf 117108525670547) (lf 548904) (lf 117108525670547) (lf 117108525670547)) (lf 11879702701) (lf 16846135515) (lf 3482023)) (node (node (lf 8117288054694580748428) (lf 139650460008506) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399665309) (lf 53332690051105) (lf 3424565))) (node (node (node (lf 4630618117) (lf 3457383) (lf 4630618117) (lf 4630618117)) (lf 1351717) (lf 55531042021381) (lf 69826438291503)) (node (node (lf 1695903) (lf 819207) (lf 1695903) (lf 1695903)) (lf 130304007577771) (lf 12396644407632502292496) (lf 139105067180253)) (node (node (lf 1677910035) (lf 13087637548) (lf 1677910035) (lf 1677910035)) (lf 12148170899) (lf 68725987057741) (lf 3326223)) (node (node (lf 10805829787) (lf 1695939) (lf 10805829787) (lf 10805829787)) (lf 9298023808194401632412) (lf 15101321377) (lf 3440961))) (node (node (node (lf 188423) (lf 3506547) (lf 188423) (lf 188423)) (lf 88255274378863047984037892) (lf 1477224663142154248) (lf 974947)) (node (node (lf 14027071633) (lf 13087473688) (lf 14027071633) (lf 14027071633)) (lf 1433647) (lf 51132995625029) (lf 115457138711704186634747998)) (node (node (lf 10268893333) (lf 12080242740) (lf 10268893333) (lf 10268893333)) (lf 103915996881045) (lf 139103322218701) (lf 3326235)) (node (node (lf 53330676293663) (lf 15033172040) (lf 53330676293663) (lf 53330676293663)) (lf 106115691372719) (lf 1603340847750594628) (lf 3539273))) (node (node (node (lf 79174032212100) (lf 3441023) (lf 79174032212100) (lf 79174032212100)) (lf 10920688686960707141640) (lf 1925339) (lf 137454121795762)) (node (node (lf 29139004465171) (lf 10469531676) (lf 29139004465171) (lf 29139004465171)) (lf 12819226795) (lf 1540295949250248726) (lf 70927023841345)) (node (node (lf 981886983952621714) (lf 15033876576) (lf 981886983952621714) (lf 981886983952621714)) (lf 11585104749883086422042) (lf 8523620447) (lf 3408169)) (node (node (lf 106113677910169) (lf 17047347326) (lf 106113677910169) (lf 106113677910169)) (lf 35738356162593) (lf 7449960491) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (lf 2886000675) (lf 680003) (lf 16980484331)) (node (node (lf 647185) (lf 1597447) (lf 647185) (lf 647185)) (lf 1053944579064430763) (lf 1695823) (lf 17114816699)) (node (node (lf 117108525703317) (lf 1695784) (lf 117108525703317) (lf 117108525703317)) (lf 11879686289) (lf 14967070875) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 12885549120) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021021) (lf 53332555735073) (lf 3359035))) (node (node (node (lf 78582687194285503361908741) (lf 3506539) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 29140078338083) (lf 117111747289221) (lf 16040943791)) (node (node (lf 1140957193) (lf 16912449543) (lf 1140957193) (lf 1140957193)) (lf 103915728511141) (lf 1008921229322190992) (lf 139105000063196)) (node (node (lf 100615582834835) (lf 116559775957036) (lf 100615582834835) (lf 100615582834835)) (lf 12550824099) (lf 51132995575837) (lf 3211543)) (node (node (lf 10671579287) (lf 15033983072) (lf 10671579287) (lf 10671579287)) (lf 35738356244511) (lf 1013431976714698912) (lf 3547567))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (lf 94569074278532) (lf 745551) (lf 1007699)) (node (node (lf 3422724115) (lf 116558433779736) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 1531274456545771540) (lf 115457138711701987074490430)) (node (node (lf 1269787) (lf 12080414772) (lf 1269787) (lf 1269787)) (lf 846776247694688404) (lf 121510330736797) (lf 3490077)) (node (node (lf 35736342732817) (lf 17046683720) (lf 35736342732817) (lf 35736342732817)) (lf 140200686117023) (lf 1603340847750348836) (lf 3260747))) (node (node (node (lf 42333143965709) (lf 10200743943) (lf 42333143965709) (lf 42333143965709)) (lf 1333091880732491784) (lf 6241787981) (lf 2056315)) (node (node (lf 29139004497941) (lf 13892812828) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 1843353) (lf 3187075)) (node (node (lf 10477894764999764770828) (lf 17047142526) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 138001260044443) (lf 6376087583) (lf 3522857)) (node (node (lf 106113677893777) (lf 138552693194836) (lf 106113677893777) (lf 106113677893777)) (lf 1441187619047604256) (lf 15906726115) (lf 3473751)))) (node (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (lf 11208532131) (lf 1859779) (lf 16980484269)) (node (node (lf 9961593105864873607174) (lf 1105992) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926403964941) (lf 909391) (lf 2072701)) (node (node (lf 99516339626117) (lf 835624) (lf 99516339626117) (lf 99516339626117)) (lf 3959857203) (lf 68725987057755) (lf 3195149)) (node (node (lf 4228128799) (lf 12885721152) (lf 4228128799) (lf 4228128799)) (lf 106115557073053) (lf 12986944728738600452128) (lf 3211583))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (lf 55528357437477) (lf 6912811079) (lf 16040960209)) (node (node (lf 3288604689) (lf 85772107743256) (lf 3288604689) (lf 3288604689)) (lf 130304812884133) (lf 5704933395) (lf 139104060407996)) (node (node (lf 1253401) (lf 138550008840236) (lf 1253401) (lf 1253401)) (lf 1387137825643986964) (lf 105181121531399715726917660) (lf 3408153)) (node (node (lf 14966579351) (lf 1597542) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 6778806307) (lf 3342661))) (node (node (node (lf 40133852209157) (lf 3416479) (lf 40133852209157) (lf 40133852209157)) (lf 56627600613411) (lf 1695949) (lf 679987)) (node (node (lf 10403094675) (lf 138548666662936) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 14832804051) (lf 140204578693311)) (node (node (lf 32437673615379) (lf 12483739706) (lf 32437673615379) (lf 32437673615379)) (lf 104465887019158) (lf 8265136760400524181660) (lf 3178785)) (node (node (lf 53328528744465) (lf 15034081376) (lf 53328528744465) (lf 53328528744465)) (lf 140200551866543) (lf 13208400242012120989734) (lf 3211601))) (node (node (node (lf 9887797121270329483268) (lf 327687) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 58827831877675) (lf 5167947789) (lf 8389615675)) (node (node (lf 46732801155093) (lf 10469818396) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622121) (lf 6241869907) (lf 3252619)) (node (node (lf 103914654638235) (lf 12482838586) (lf 103914654638235) (lf 103914654638235)) (lf 9224227824150619963546) (lf 140202833862815) (lf 3440941)) (node (node (lf 123705863905425) (lf 138553498501216) (lf 123705863905425) (lf 123705863905425)) (lf 11806492703664705503264) (lf 16846250155) (lf 3440987)))) (node (node (node (node (lf 872488965) (lf 3539301) (lf 872488965) (lf 872488965)) (lf 11476983971) (lf 55531042054213) (lf 1957999)) (node (node (lf 1695889) (lf 14227767303) (lf 1695889) (lf 1695889)) (lf 11068532859376786292772) (lf 1712209) (lf 1711438235534573676)) (node (node (lf 6641530511650192507012) (lf 12215222316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840787) (lf 68725718605853) (lf 3211535)) (node (node (lf 4228112407) (lf 589891) (lf 4228112407) (lf 4228112407)) (lf 139100905971885) (lf 12987084341976316379168) (lf 3326271))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (lf 29140078338053) (lf 44535120453641) (lf 1941681)) (node (node (lf 10805715085) (lf 12215058456) (lf 10805715085) (lf 10805715085)) (lf 8707655931444491223180) (lf 14295916691) (lf 70927023726687)) (node (node (lf 1261025489527685140) (lf 105565196386356) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1387137825643986964) (lf 121510733455517) (lf 3522841)) (node (node (lf 35736342749213) (lf 17047249022) (lf 35736342749213) (lf 35736342749213)) (lf 106115691405495) (lf 128658095751330) (lf 3408201))) (node (node (node (lf 40134926016521) (lf 3539325) (lf 40134926016521) (lf 40134926016521)) (lf 95668720124038) (lf 1794255) (lf 2056371)) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 990909030104334484) (lf 140204511576254)) (node (node (lf 102814874558611) (lf 1491016) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 9298167940976408625308) (lf 3178789)) (node (node (lf 87046201075363972919820304) (lf 1695846) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 7084410014100092207262) (lf 7315742819) (lf 3391829))) (node (node (node (lf 112710479126669) (lf 12080021511) (lf 112710479126669) (lf 112710479126669)) (lf 10994736881380318601250) (lf 14832771277) (lf 8255266875)) (node (node (lf 46732801122309) (lf 12080021544) (lf 46732801122309) (lf 46732801122309)) (lf 35737416572945) (lf 6107586587) (lf 3326211)) (node (node (lf 121506840682645) (lf 123157785346106) (lf 121506840682645) (lf 121506840682645)) (lf 106115557187757) (lf 1144036915530023070) (lf 3309873)) (node (node (lf 8264866511433774596240) (lf 17046683748) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115624304816) (lf 59930565189677) (lf 3244383))))))
set_option maxRecDepth 524288 in
private def p1717801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21643f0c84d0fc12c8632886a0963f2c5c0558b1d82ba0f4c1ba4b1785022c5a58dc7cb08a92c661c28374962f0f441b9474f8e121d3a58ac7030fbe1342589c3d707b202aa568c28306f10f061e08ad09623159c3654afb86ea0de40d58afa961f0e3c3594b0d87aa0d5a13fc29d0546178413f4b0b8d061aca584c6850d0e11a2583c551160b0e6c3594b03879a0f3c0554b01877e0d5a57fca6b09a12bf6535833e95f70b9c0554af995660fe257bc39f15eb09241a74af384922b9a578cab102e91d2e42b874a95df0fe4576cab306812bae2fd85130d5d2ba61ee835695cf0e7c1a44ae58d061aba571c68f06f52b8633886050d3d2b7e52385d495bb19dc3504adb8c9e1a8256cc8090b392b161518ac50d3d2b5e41f885a95ab0f2c36e4ad39466172a568c3c301552b3e40d883f0fc52b36408885c95970b84564c1ab01552b1e38387888ea31c343a84ac590b61de641f8778902f215c40b4ac3878a0dd2560c6170d612afe382880a957b1ac435b868514512aee25984d0957314c4351474190a21d023bac8570ee91dde3bb8786956f0c9c081834a8eef21343bb4a4b9496205a55ac3ef066e2ace50787a48ee321443b84ab194961d2a4d5c9ab00352abe2598658955b22844e980aa955712fc06e4aa98eee2066426881892eb25d4444801a954f29e41fa4aa59512201a551c1b302c92a8604b84550e3e21443e54a9f86aa0d640da8134953b1a2454dc5510d652a6634186b0952f20841fc4a958b322a4e3d5880f9022203a548c59910ab215442b8808951f1e941fc4a8d864e04241a54a7994f22182412c84d10492a2e29281d30b312a264318860950f0c841ab4a858d12199a541c5670b312a062728a7f90ce29f642687ec94f712f43334a7990c61e8a53bc5490a7611a23c6c70d0f1929d631b85ae94e71e14538c8570e6d29be1e586de94db1964350884110c6214a535ca5d0f1529a629886a094cf210432c4a65812e018c38e884f0e21298e08d834e8e4f01f41624701812e1c043934a5b8a56166252bc23306711bce120833880a7014c4af42978dd60a6a029c297139a1b6c4e58897138618b4318861f0dbe0eac1e583d507ba26344bb80ab0cee1bcc02989c70dd61a8442a88590e061c143d287870c7618d44e4890b07e60fc40e982f911d624a403e8a51073a2514524c31704760ce214dc1d907e5014e4e6898d12ee19dc52489c5015a225c4e189c1112a13bc4648053143606ec0f888eb01e2288c3ef87e10e061c1439b87a50e9a216409f814507de05d43518129003e0a6c23d80770e2a1bbc485871d05ee025a029c98d09de23244e689770cee29244e289c31342295c234853b11d6072c52d805294c30c5c351833b14bf284c42c405391d6014c4c64a5d8e121f9252dc4ef119203c4035817514b31d44511870d0fcd295e4c684890a9223ac029c1cb11d603c40298a558e061f7c5114a53862e0cea029c4ad131a1cdc3d283ef05e216ac0a280530191294616282c104320a42524ca49149f13ac4e34a4d90420fca525c8570f49292637584ed119228de0ec8a1d87e61a84410c7a50e1f215c42a46f3943a28dc4e284eb138e1bac056867707e61e8c3d287ab0e1e1c0c384882110aa203c4e0899f112a242c27589c9138e16cc28b85270cda1a7c2e985fd04b211543e487cb0dde1bcc3ea871f094a025c2b4859c946f144c44b89c30a4614c44e388eb03e2286a50ec5130376286c4e381d90a46232427689c4943712b42d742978db61b7c51b8297141718d435742979342270c3168a29138a28744e38a0911d6144c50586170c2a1ab449484690a0a0a5c4c683cb12bd0a5e4e483ab139618b43188897138626844af83d507ba0c844bb80ab0cce0a5c10e8a1a948f2054522c8631041282e4af86b1138618b41d58631112e0f740558a0b1391290e00d825f01aa0d62520c63b0191282e19089a1138628244758a1d138e0e544c6838912ee0e7c4948a29138a144c4e5829701be0d3410e8667141628ee0058015049d087610e85be852f242c0e98296945721343d3429785f208dc2d980ad0c3e28ac51d82970ba6192426787df0e061d9c13442979042208c38787030e921f7440a879102ea133c2e482970c9e0d8a51dc2f91382267c44a825904ae28fc51d874a947f05d40b8807102a6054451ec007012e1bc4428871e9457195c51584ce94771c0c3d283ee946f1b7c36d89cb0c5a18c430f89c31342251431a86b10d5e2724485851314122874514823b11d6271c4e280fd146e0cfc51cc31712ee0f544af4a3791d6251407e823b0b661e0c3c387890f161c3c38287070e1220843a6881b0fca17242e58475084e28dc2e98649099d28de47588971386267c44a825712be0f2c1ea83dd144226344bb80ab0526074c056817502e201dc0a987190def001c37ac6f70de928d62e48a338f1228c641f881a945f289c19d4a2d862e0ce2515c7e707de1eb638687ac945314f42a68468944f1e2c512c7090fca288e25984ce94430f2c1ea83a4943f215c3ef4a1d8a72151c2344a1b81be0d3a50cc00708aa1bd442587cc942f150c3574a1588ce1572509c7050f0d284633b869e941f215c3c241f183e207940554a0d92ee26044be841f09991196232801a94171414234854d098528262a0855308d1281e28c85630b31) (ReplayFast.packedGroup 6 0x15f2261c415098510c620984308867104c2194435882610d210ec417043916fe20b85be8aff126c2bf457b893615ea319c49d0c6501a60268068968b0ba45e5417b82f62d1260cc3cb0809305e56b86a086ef0ddc04b4bcd8a622f32371c68f0dc5305618d831904721bda378c6f1000d304e20f84448f2b1ebc3ca478f90c61e3a565c0c51595304632a833c94cf218c5334307861e0c1c0554c0f82b20d9a606c0eb1479302e141837298131a441b946f582b2001c37a87428f97115431487cb10a220da603c65f0dbd141e28385030dbd28a6514833a980b121c24482c09807013c028835c98031e14350478792f61e1a5ffc32907162fea5fec32917f71a44142837297f318b436e4bf7917208ec4694bf588fe121c3214bef862212b43214bdf87022fbc5ef4bf38ae215b45504bf1899213325f7c68f078a0e041848b3702ba0dc41ba832f17961b723abc757012d10ee2ca843b09c51d5e38e884f0ead2f3607e8bcc8e4719c4350455d88ae117c2ae437790721c8a1b8c3770cbe0dc25f6c23b12652fae283850906e92fa64bf8567130d2f9e03e818497cb18643214be38ce21b2a5f0c37f17bf0f142014bdd8c5a18443214bdb867a1dac13444c98ca613242e542058ce208125ecc12309c92f5e1d5812306b52f561e483c701552f4e1208233122929de4848a7711b52b361ed83dd0155285622e8a148fcb1f9456686a497a31a8432784cc979f12cc273455f88ce15522acc55f08b615625e6c20506751e1e44480aa840b1e1c10286a0979717d41464bc9862e0cfa5e3c4b90ac6138a5e2c6710dca1b2a5e1c07d03d6063a376c84f0dda001a3dac84b0f692f0609184e6977f1fa43de4abf8b321fb655f87ec977b06240c28505091215525ddc6150d5d2ee65228852976f29143b24bb586762ece53584ce976319dc5d7c52b0d412eb60778ba08fa71f4c22a4bab81ee2e825d4c323070a0d3a5d3c25506b92e960a18b5507f12e8e28986b297430514539833a973f128c2234ac986b20d5c1758ac896472c2459186a0973b202c2cf4b978ca219543518b858e7217225bcc4b3083e134456785c696df16e42dd8a189613148c2674ad78c9e133a3efc7df088a215c3df4ac784aa0d6255ec41f16f128a632b84ce90371fa43b2476b958e1daa3c8c6a30f0b2c8c2674769886e175239fc30b060a02aa39ec69d0e732b5c40d471f959a1cf2386c84d0e711c0e341870313f21c2427589f08e0f1c3439f47038d061c0c48d47058e3e025a381c68313ce26fc58486150d062e5c46c87910e1227c44df89e70d12261c32f8abd139e27fc0308b9d0e0625541ca839f133a24e417c823704de1da43b587050e0e1e9c39d83ef02860eac091835712dd1c0e06f8683137e279c38489f1157a2e5c46c868514522c2434489870cde08ec077878511f61c0c5b783a30ece26745c28938973b018419b8955072a0e841cf899d11f624e417c8b6d046e2e6e5bb826e866f0c5c11d8337173329cc0a24b978d061c245cac4ed13e128ce519833e8f231a0c38489f10f2213b446c4b6582360d2a3c8c6830d0a1a1c34489bf13ce2c2438489f114521e4427589f88f2306ec4f389bf039a076447d899d16de0e6c200848b031606c40c780d702cd1e1618b87850f220cec19c80ef044e09045b24b938366059a384c6830e12273a5c8c08505852e3e383876a971b129404b87d5109e1c7216ec2dd051d2e2e10b8a9e9487197c00a80d514860d641758356971328ac1374b87909a1da25c2c2f904dd2e0e0788b6c8e131a0c38489fe945728ac3b44b8194561f023e6c7cd08a92dfe0e583f296ef1dac41f873a94e329c43ef4aaf902e1d9a384c41f0e121a0c32f8aaf10361c1c3f18b7701be0d2c1d088fb01e2236427789f90a4a12cc2664aaf8e121a0c32f8aaf044e2b9c49c823712352de62d985c6955f1a0c20f8b78908316cc259866d09a22abc3ee886310811c2634189bf13ce2c2430a870896cb24e45b288fa96fb076409f4b5d81b22d72504c0fd16e51c2634186850d12261c4df89e712aa27fc18b870901fa23ec50486b7074624e412083390f121c1c40d89cf083e24e41208b7896f7172c32984d08e131a0c344898712aa0c5c19d878b0e121f945bb89fe96f3172c2d98a0296ef273c5bac41f15752dce2928b71883e13525b7ca0907361ada5b6c1cd16d701840a24b6987321ada5b2c3a316c92d9e07b84d096cb02140c682c3029e09c41b34b638c361ada5b0c23504dd1f3e3fc86fb88aa1bec3e74b5f810a0b125aec1af02cd2d6e408873c96b30d641aa8123075604fc5abc3ef16ab28ac39c4b538f0e1e24382870710b2206c351864d0b912d4618b8a56969f0c841ac4b4d8b8e173c2d9824112692d2e2e4864d0d3d2d2637581d9152e1a7a5a3c0f706811fa643187e884a70ca41df8374849b09340068252968b035c5a1c50902c92d061be8b3f86460d2259ec097077a1c8c41c879a96770e5454c4b39872a1aca430c86110c61e0a59bc311061202aa3e4c0c505c602aa377c6ef0f92115259ac6710d3d2cce18b833f14be1a7a102c84d10b10806100809b0409178e2ee85e30b8d2cc625984e4965f111405a84428d9f03dc19d865709a11b3636786450d992cb633e83629657192c32886ca965319343288b278b962c9651983389647)) (q (ReplayFast.packedGroup 6 0x23ac47a88f700c2107c2d98237190a318640f85ca97170c8435b86b318be2e2c1a586850d0e1c0c11383b118c20be46214c6186420fc43d38b8704de09a4030825518c2225c0828a9e9887185c6214c8b8e6e287c5b84c8986420fe43d3870d170e31fc0308c6097bf32241cf83a1123e2f7c4704c898d6e321e359860f0c2a1a1c6394c858ede1c1c63f4ac3958624ea5c5c3211112307c62f8b8b0695320e33e83b1162130ee4a48c3a990308dc2e44c7f864209bc136822704aa0d341ac80df18fb048c0a04c6191d631840e580f116b131ee12a8c7986aa0d640da8c7781aa04d263ac1d9039623ca639c9630032003c00b883e96b309a412a8b5898e312cc5be8c6f89ca31b63f4873498d70bac634c21704bd319e082883898cb0bac12f4c638cfa2c42630c227128a2724190823715ce24a262fc3210691313e4608c4f062e12cc4698bf71192235420f866d0b66172c40a8b2914cd317607580ff1431316e3638c5994fe138a62bc5b31192315620f85ca98a7145429087d2981b076c11582391819313e45f8c4f11792e2e01d824f002a2e2a627c4b30642314446888c911aa234c3368437083e16cc62785cb102a20743f487c309c6110c2b0849f0b5d31462c084f0989f089c11b8ae711752c463358b108f771bf43dd8438989b16cc2ea4c4b883e2dea60ec00f183931262b2856b1541311e02d81d70289311617d806d0545309e4e9839917f7309c5fd4c43925a1854612c00f18492da630b8b689883005c4164c3f896e133a61ec9490d6e1acc30786150d0e30ee00c8017001e20d261cc019002e003c41c484f927e25241cc8b690d66309c309861b0d0e006400b883485630e7c35b86b30cbe213c20382b115cd213e35986870d6e186c3098991184e00644274c1f92f6307a61bcc230f4a283c52b4c3581ee0cea3b4c5b30ed130ce1928249069130ae615814498631d7439d4c1f984e307a617c3a3185130b61938105069530ae39d875d088930a630b86b6984f1acc35b86850d0e186c0074c25802e00644014aaf955e09ba611c2f907e1308600c80171085307e35986b70d0a1a1c30d8c1d8032005c4ba4c1b8032005c4174bfb8d661adc34286870c3621d600c887495872b0c4ac4bdf81e20be40e583f90f4e1c340a28b9d80c2257a599c3ab0dbd2c7e2b086de96371c345ce4ae396aa0512561c3950d6e18fc203471d80da128c38e4a43846e09ba4dfc395069526ee29581d302e11c9e1c58726936f1c0440249b38506302400c49af86622fec00b49ab86520f5457149a786620cbc23149a586320c6c37b49a1890e120c26f43d382ba0f4c1b8498b86520f544aec68f06e5250e3478ac2860b0dfc182830b11d1249e2da8a66921316dc53348e9878202ac0ae837082c714243498163118f0cbc1bc48a18cca137a449c8db047623d20b1c69308c6058c198837882c7058c231488f93a60a0c142800f10eb005c42348638826137a42bc6ed0dee1d7c3e68603048d214616082bb0c2200640078250909f005c41c484d8022290a425c38b163d212633b8b328037229400d484591622112421c871108520fe442883e9073223441c4835910220d2423c8a1135520c64568830905f21d4417482d915220b2413c8b5104d204643c8810900721f440147f7912e1fda234c89d08d11fc644d87f08f43010c3d04409912210223fac89d0fe910e6249840d087111a6449846880330064234400f801e11a200bc01708d1006e4d7801a908b26ec00d4843918e006a41fc95d003520e64c5801a906b250c00d4831936e006a417c8e9003520b64d9801a904f26fc00d48119212006a401c92700351fde4d0801a8feb269c00d47f1934a006a3d0c88f0035118e231801a8813102400d4415882a006a22cc4590035104e209801a882f105c00d46ff8f421bfa3cfc7a10f3d1e063d087808e8f1e843a3471b8f421c6a389c7a10e2511564018454812f200c04b40079006001a37cc8390df11d8e42587628e63212c39847bb90961eea3e8c85116351bc642886f08f6721443d9471790a21c5a385c84f0e151ee642788348f5f213c3dc42158f5e0852017c7af005d1dbe3d7876e8ef71ebc3bd4759909a1d623e0c84d0f811d5642b875481a72044069471d90221c723e2c8110fe11f0e40887c48e4b20fc39240bd907e02f23bec83f104d1d7641f87c28ea7218c3a9472b90c61caa16dc86305b51ca643187288cb3211c32c475b909219623acc8450cb11d5642186588bd720bc2f54753905a17aa396c8310bd514063fb85008e571fd428044558fa2115216dc77d05b508563ae82148e531d6410a47258eb608520d2c75303491c863aa81a481a71cb406940bd8e5202f238ec72b0179025e39280968e171c7404b46fd8e42025a017c70b005d001e37e80068df31be400346ff8dfe001a5e5cbcb17bd290e00b8a42963f0ca458f47cb892e1f2a5b7c41116dd29960228a6497c30ca41ab4bcb861a2f8253bc90f14ed2c5e1948b1695ef0c9457b425d8092097212dc04904b504b6023812c8c57125c31544a589221292215c40b085518a624b86288ae712542b9442d881610b2214c40b0851018e02280628873012c21c44a78922129a371c3d50dc51f2624e87c895e70c945794067809a019a257c499095d04d6027813484bf014412f457d8936) (ReplayFast.packedGroup 6 0xf2c1ab4d3587260e4446e4d3383320d92698c8f3020a045c00d4d2f864e20fa696c40f081613321b4c19f03320da2682c5b71a0933666528cd9154134ae495887b124a2a82694c9d91362229c5504d27872a2ce4664ccc90d6d32fe2038cbf0801349637b8b6180aa2d82691c1d50df9348609281429a3f015411e826e9a3b193c33f868108e61f4a104c26f041209b268dc08509190496092826c9a330c841e583549a2f12dc07284d09a2b278c00c800f002e2112689c68710eb274c43a4c218d0e1a14466800f18413446342868718810bee17d826e9a1f185461c4d0d895216ba685c123158d31064ed86150032003c6204d098d0a1a1c61d4d07934a1f32682c22d0b91340e0828d01822e25d267fc319063608e467d4cfd87562e9a67dc6f7109d33e602d81d50289308646686850d0e308267bc1d307e533d62398cdc99e7041408b884299e30ec46114cef8a2a1662676c047008a050a675c39507422392674c3210695339e237846d09a933961cf83a111b9338e3da842a99c3105420b866692131f4c37786ff0f620c74484842a99bf124424a859c88e7133c23984d099bb1bec3fc853699b712d40aa851d19a21caa66cc40f0816134266bc1c3075e0fca66ac2f7075a0fc2669c1c3034204fa668c4b509ea133a0efc75703bd333e24b84950d8d3336207841114cd332e18e8bde97f719f42b58bfa97bf08b42db84c914cd034e0698bdf1231332634286870c2a32ee4878cba97bf2f7c4804cc790d21df42e84cc5822e330e1258350998303dc64c4bdf922222e44818cc111fe0c846618bdf1216245448b841f0b66331c55d87e3198a28c41d885c70e1217ec3574cc58fce1f8c3d68a3107ea171c2e582991989331e0e588db07421adc2fd8b78998b23f41138ae697bf2f7c4824cc381be03c41a583a111b5330648888b901ee242c529878b14ba12cc268841f122932ee0078019002e2042069c0d312da27bc46b89851976254c4e6806113fa280420f85b30cda10dc22287bd0f8e1efc5228c85102e1754130c2610b9532fe1e48b36997b03dc11d8c4a997703dc659878b0f1227f452e8a310476312c4e64cb98696085c01d8105108932de09183ab150d32d6113823718be0e4449b4cb3862e30d2656c7a507e1309e25a8515099d2fee1dc86ca8563020452840d381a625f446789650562252c18b8bfb1326309c497823313d627144f6833900c216cc3c187890f1e2e3c518826f0b920bc42fd8295080a1abc1d5866f06c52fee4be894b062e233c4f58bfb047632ae559833897f7274c5fd892f05f2308c1fc83ab0762076438189f113d21abc36f860f0c2a15d443ac00f10e92fee4e98bfb0c2e0e8c35788f10e0632761d88b7e8563233c4be82b1125e27144f58061046e32744c98bdf872a2f7a64ec2b1125e0be41378b8f0f520fe41f881cb076223c43818c4f87421aca158c9d3073e2fea069cc4f056232746568cab17da03dc06989771302260c20f85b317b7172c40f881d0f1a297419e865716cd034e18b8c350f061e3c3c58b5b0f122e3c5188a5d01ee034c1788bdb00c22dac625826b028202dc4b488a713b226c412a82cb024606541ac835b0e0a101c60c89fb065a0cac1d5839b13fe095c4168cb311e92f6e1788317125227244af89cb080a30642d983ab139e172414a8b2c81a70c5c61a878914622e3c3c1878f0f1a1e2c07b826f17b6011402a806100b6095449489c912be27044cf89cb0b66172c2e484250bf61adc357839b0cbe19bc38188eb06aa19a41d5875b06c612d40694cb38cfa00741b281530de132ae07b897112462d44119878b0f122634655899680e708cc5a387890ef21e2c62282a3053e01cc03880d2995f0a8c14f807504ee1bbc38a4cad81ee2da44b88997062e08ec19e8cad1319328e203840107921cfa092c25502460d72069c0f7062e09d413982770f9a1f4c37b8701096e054c09280d29873264461c4c9d81ee32bc5f68b470f161e2452e8a31193a0be44998c4b1251327607b8bed168e283c3d28789171e328c137826907e2070c0ea81cb00c20b5464e83b112ed32765f68b470f122e3c13780610e121abc2fd8bed168e1e243bc878b14ba3272657c0f7195e185c35787031932260411d897719632d1c5398b6a9933294c1d88c98995f03dc0e586170d6e0e8c47a8893168e23ac656c78b0f1232ae20f8a5d14622dea60dc00f183532a65c7826e97db08cc5f64ca78f1629745b34ca5808e01140a04ca395f2260411d8aee99431dac1374c9f824e1bda64ec895138224a438284b304660a8c38b8c9b96ce009c23b807495f32be45294c9995660fca648c23315dd213e1d983b50df90ac662782b11922213c48e894f046e25144a88061083e325e2d98c958b9620743e18c93886e1112648c4b3128a253c4a88061083e16cc3368437088a1ef43e387bf0fd229143d68a1f102e139c2ea84d10b9604e4645c26107f12e2e2d985c897071bfc3ed4ac381e214946458b828563313c5c58ac305622f7c1ca8923132e26642d98237131a10dc0308c8f883e323622285cb1913205c3df4c2b8fc628c42e54bdf86420ac435b86b318be0d2c31f860f0c2a1a1c01d8407049e264400c4b8b989e2f7c5c5839f0742322417c89331252237449a841f00c2072c07884371855322664481cb11ba))) (q (q (ReplayFast.packedGroup 6 0x18417c8981046e3702703c3ab07dd36ee6e889771c26240c4c18e071b76261a709cdd312e237d4460813b12fe076438186e912062604030823b17120be449083a311c629ce0778a729c1f194c2e64e0b85a22cf26ddcdf5027613c433684371c1e187c3168dbb1c16260440a85b31c2329142e84e0f9ba625c409d897f1bea23040ec86dd0db60eac0dc857b0a7a1abc7058617103e24843d682f907dd32c607b8cb09c1b03bc5b64e079ba625c409d897f0dd21ae46fa88c103b22fa470383f90f4a1eac40b880f0b32144c705c6af130217ec704c23b1715381e6e98971027625fc6fa88c103b20be449086170d621abc1d1851311c6166407788130f1a1c1c1a0826502893816374829b0f461fa454484e50c9e2c42701ca891621317628a852118b937de2d98df69c0310dc2e84dff8ac21b6a6fec42b0dfe1eda6fdcab30675307e60f89209bf3287c2674dd39bf204ec6fa84f11ba325ec6e8860f0c2a36ec6e98c1c9bf337d4460813b12fe0e541cd8399127a238c49080ef12062f4c4bb8a73868229cc5b64df59302260c276897d12ee107c48184b30cda10dc2d98df509c637de3f587ef102e1d743be85cb088a098c2ea4df592ee10dc33684ed12fa12cc09d856117d21a0c36d861f0c6a174435788230a26287c5064df38ba220a441287c510ce138c3278d869baf25ec35b86b10a82154c6eb4df1872a33a26f7c6850d6137b62928deb8966133c6ecc4e3194f287c3f5413b930213ac4be8977194e04ec4c14ca789d625f44c08977083e13bc4608ca70bf637641ca893d17b6240a6f4c7c50f15379e30a86b69bcb107c5ed4de3959e1332653c983194e13ac4be85fb12ee260409dc4370cda12cc2d9841f16f2171c40a881d0fd21f0c2738445027613bc4604ca7994e3776275897c994f25c46538ddc97b703dc5ed4ddd930225ec25984ef118225dc20f8ddd0d5e197c34387090d0a30742358de309a22d9c06f834d1279378e20f84b3110e25cc4bc89830fc628c43ae87dd148a1fa433585b3086e171c27185d1165e17743138bf29bbb25dc289854b1bba238c3f387071aea240a6f0c1cb099e377e538813e9bb7299c3c14ca79bb2089c4c084ef096623044bb841f1bb6238c1d08ca69bb712cc6ed80f109a1377625984c51419376e4c187e3146216cc2e5841f12ed37664bd86b10d6e1a1c34285471839329e49e8ca7168d375e3428c1c9bab042408e89749ba71a1c3594dd18d621adc3428dba9b9f1394636813e9b7725ec29e8dba9b9b1a0c3334dcb839a04fa6e4c7c51051371e3d383ee9b8b150c3594dc380c22dde1378b7702853706137876d170e2d6c3d3814307de048c1d58a8712ad20363ae880c9b1f363c36d4dbf945609b26deca450ba92e265c483f89b7336e44bf4dbb8a9a30726dccbe90b3136de4ab867712d936d60e383f29b672c246d8ca6b0675352e0ec8baa8f0b03c429887851a9536be4728c6712452b8e17582ed0db9008e0798aef07f2008c5714da785ca369a6d6c0f31b46051439b8a0f143e0cf40168b669b57091419e4da3804600946d14c0b865e302a6d4c33102be0dd26d3c21f05190a6e374829a8d9f283c50f86ce9b4b00ec0904b0186522c0222ac23908a92f6e11d8bdb0caa194c6d1caff06791c5e0b88175033601dc38b8704996b280448c89cd13fa16cc4b6841f01e22f6c65a899b1aea29c455d4bdb84762f6a65ac953196a172c5678aba9b430c846b28a8706b2085c1e3825e9b3f015407681449aab17fc6aa4d9d897212ec50c436984ea0da26cdc4e709d212ec37b856f8f9a15bc37e4d998252049c51e4d9795421f342b486f702562cc25f2c30f09562f9254bca970d4936561cb84069b272efc2234d918e1a202a681c32118be0d2c1248d029b1f187c2e84d8d86420e741a58c5f049235426c5cd830c0a3626518885b0d3d361e33585670d8d35f61908143028a048c06f83591aca095411382669ae71354613841b15412f7e29186a110b220643f08853083e2dc46be8d73099a180c2fe86570c9212dc26487d317be08f437f4d85861a0e442034d838c0a32026c0c393069535fe2688a71028135f620f8d7b8b8e194c2664d7986ca03446bbc36306ca17840ac87470fa535d607881cb16d535ce25a851b1ab61a826a9c3911aa535c6498839711e535be46f8397123935b646e8c2d1005356647b81171ab135ae4708117107d35a608b87f69acf0e74082834e9acb0c841a647df881a103c20589410fbe2d9a6b1c75d0fc5319e1ce8c669ac31f0442c4c678642317c1a5803b0492319a6afc3cb080128de2918a369abb2a5c3504d5b90b21f842664d3d93aa34f26acc8f7020a20c26abc4b709a12dee69d8b7a9aab16d46404d538802101c1858b0283270ebc0c983f29aa3045c08288469a9f0c742db87549a9b0b5c16782689a9719dc534419383260d926a4c2cf0f95351e32985d49a8b18b434586da9a87041408b87f09a831f342db86f69a030c741b34b7b90662a840e183b507e520ce17b83b307e11e061a48351064e0c94680460b902e287c213823d16f51156382822b0de10c0e305809188aa20ca044c7d30f021bfc022804901120244181826c9a7f12d426646258c4a1b2269ec8a3135a2a8269dc2ff03aa0fe269cc8f3073a24c23e7c061088914d63e785349a6f) (ReplayFast.packedGroup 6 0x10dc3368df7179e138c0918be907962a1a044c58712e2260c4c0897712060184044897f09d625f421b841f1c7611146b18aba8113161c4b883a9127a26044c18903027626142c081370b6625dc19084370cda022427885d51046205c6c1858e8b0f0ea449e8981130616cc4bb8903064204ec4c2888712f2161c4be84ed09d623044bf8061086e19b437581d91b82248468188e30a5636e435c80890baa20ac41487ad1112203c69d83f305ee387c2cc408984aa02242e4c12306b1161e09d89851302260c2d989771206221c4b98979083e172446084ef12fe12cc21b866d0dd6148c2c38df717be38743ee84e30cde2914506c5611b1d17261d4893d130225dc20f89830b6617243f3881f1576172c06f8825844e35922e4c3a9127a240c4bb80610e0e32146ba82f91c51163e490839119d2317c1248dd48753240c506897d09da23044bb8061027626141d489710b92261c373888712e625e44c186691bba25fc0ec8db917d2145c293843716f638d470b8143028a163c251812701e620945b78e37177217526eeca0d1bb91726506897d09da2304275897f0b92240a5ccc0ef039620f65cc83408b9325dc1d489710276261437586b900c237d417b82ff1306260411d85b303b2221c4bc8e21086e19b40948b3d0e020fcc41e87a30f4a291440b85d11c461722721c341067238fe07989a49beb0ea44b8813b130a1bac0ec8df51711365e38286fd0de22694071833a91131eb43b78e3e875328344be813b130a25ec44484ed09d623044bf83a91c862484651839711c614ac0e68d9707960c342024e43875225ec4448e43130e0f2c2028e4b87962cdc31d8e4595aa1b841fec65f036e2ba21d4c3fd1242390c4c383cb0751390e506897d09d625fc09d89850ce21b94481898113061f262d98d8a875328344be84eb1112301c1d483ff0f922b5470cc6e10d1a15ea1d4cc0707fa28344be84eb066a04ec4bd8889075207bc0558e190cbe1a341aa857b05da1b8270cc4eb09da1b7c571857b1c8a0d6a1fec1bb141a25f4275897f09da04ec4c28e1907fa0e5c471852b1b2e301c0ff809d1c861b7c2bd8e451c930d5c723c35b0656097a722c467026a005419685bf14f5390e32f835706aa04d4720c01504bd38660dd8a0d12fa13ac4bf813b130a25ec4448cbd11c614ac6cb83cb07fe1cfc603c1a9035a301a6cbc4eb12fe04ec4c289870dca36e265ec1ef03c62f5470c4b1b96360512506c4c502762614443897312f232f446084ef12ee25fc2598523130228343ee87e30fd229143ae8a311306107c2d9866d086e2af42e58bc7165e17442ea86030bfa091411882d71b2d2ece07b8bb310be21643c687e114512ece07b8b210d4230d43278bb2997b240c65e89809c7f09b469d83f907e20b540e18b3c997b08ec5a3878b0f1229745188cbd12ed38f611d85cf1652362257fcaff068138ee06f80f701e224f44718d8186423602412c7d1104a1e9c1f98e3987660ed455048258cd629f441284e309d2194c09485d90c4e1c1271bc13b130a17f44c04b7b8ce2201c409880915121eb43878b7b1b0d30561a08c1506752c8e2598523164538d633887350e6e1c34544870f0f4e1b1c5bdcb350bba2dea548ca910d4138ce5448bc497af1eb438383f317ae050a718c78d067138be1f98b55028536e609d8985130e19c46dc885590aa1a82716c2c5057617c41484e2b839a296a714c8e31a062482713c0df1ac937e66fc880897732ee459a4e25819604b270ec4b312fe148c4c38be90ce219ac350885310b221743f487e11baf203c21d84cc9a070e7468147ed8fda138a3cdc731025916366b282270b92162e39c86a48b0f13b450643bb930213b46eb408980c210dc336813b130a022422387bd0f8e1efc3f487070e1e139c27481430c9e16342c386a0811304ec4c2895704b238844b88061086e19b44438979094626042d98089028607142c5870106ee13a441e879b0fd61fbc53e83bb102e1df44338e1d0ba22f14711c5dd0c5502264ab82591c4225c44c085b3094204ec4c2806104ae10dc336897312f21cd439b873b0fd2291440b8b8f0eba2f1c27385d11b06387422284bb0bba108c0444e2180c210dc336888712e625e40ec81430e6a1cdc39d87e9148a1c3c3ae8bc709ce13a4223864f0ca616242b485830942128c2e88aa10276177434e89848b1f048c4ab825904aa128c25084370cda2d3c1ad893d075637d4443897312f204ec4c28b4f06b21bac49e831506721e0c50987e90f4e21645e383f3038e163c55086730d41387e2b385691679387609d89851b0617244908227047624f41c88c5e980f301c1ab4e1b9b9213a26afcd5f0796078c70cc73f07fd37ee6fd829a95272a4c2ce4a8186aa0d641d5812315021b3270bc97f09da23045f481d90b393856385871500e9384e1d0834a958f0c545634ac38cf22b0a6fac23b1301375e20f897c9ba712cc2714dd18886174452287bc9b77108c4d24ac38cf62a82557c4e30f03194c2e8413b827625fc6fa88c11b7625f46e989711586240c471898112ee260c20f85b300c22f6c49e83a11ba2375c3c089210bf6089c17c8aaf0b91374630b8dbb12fa37d4460813b12fe0e7c6eb88e31587240c4c08ac312ed36ee6e989711bea230409d8dd11b7624f41cf89211b8325fc0ec890312ee)) (q (ReplayFast.packedGroup 6 0x274444f823b00f638fc44787a507660ed469d86fd1e16217c3c68e4280f708ec37581d9026e26a44e8889f0ca219bc33b86730cea0ce44be878b14261d3c3d388591b8234ec17882f705f224bc03d8aa116bf180c29386a480f70cd41d58191033625941948f0d11e20e2c5ff837306ea058443a807b0c322d7a03dc2831cd601ec4234f0d8a5639a40b8407b85022ab4142807b10e9223e4f8823b0dd60eac4d489d313a2227c71f87a51b8234ec17882f705f224bc7868a1310b2396c34f86a10bf6180c295851711e22a840c883af12fa2594194868f0716300c1ba884b1b520dcc0b087270506223c03d88469e1b27c411d83ab026e274c4e8889f068228b419c89651cd225f459e831511e21a3c0c88c0307160dd44258da906e60584141888f108e18645af807b895601ea785c6711cb62cd435086031e13145c5504e3f941e1c3c1a083391c7e3b1a783c56715493c1629884b318011a56670846508c61a52781c10d1d2d1d5e11c822b0ded07763ab81dc9e032e1c6e34eff8492092c4224efd996a23e277dc38b06e93be630c86111a293bb60b0818c9d8b149407e8a2e9d6f1c0c29e86ae9bc303c46f04e058cd6381273cc05d1dd92e36347868b0d1a307221dc5230dca19c435088531512361c3f484b30cd6159c42c87e1099a2174407843b16220b64598819f092e011c2cc8595017211b45c64909881624226b9ce791ae52a063358a80954f1ba45534e4f8972393a675cceb1d6d38162b38e049d87102c7624e4d8cd63b0a70fc4951c3d32f61cb8cbc875312541d44a378dd628da6ccc0471b31368e07f8da28adf12542b74bf3892a2fca66dc68119b5316e3358c5a9893125462447818cda1e026cec40b1c99357e1cb8d5e9adf103c6ce471d83a21c72474c38111d126ce19789b295933a945644d038dd6340a603c3dd180d0da618e8368909b002c4264d67864e359a641c6e9190534d669a8d6e9aa3046c6a84cf3821a33ca77bc617126530964968c24983b25ec60e4e658d22399277ac38b031e0624041815f104d3b7e4f3800f1dbd3bce10f825e9de30e7c5604de18a6237823b5c76b067104ee2d984b3086e107c2ea813b09a13bbe3b782689ddb128c0eb8447186330c40a14eeb850a0de2774c6130d613b9e39c86a29dcb2d5409f4ee394be1a92770c423048a172a76fc9e70032005c4134edd8dd63b6276dc707027d3b662918bb285531e9c1fb407b80f6002c01f803305520a941558375019212340bc81649daf01845b581430056032c37f47818fd229143c084e69dab0efc194835484a70efc3448252953f3a9454f425387060ca412981af06ad3b4e1cd85530d6d3b460788b729cf739ec4324ecf8fd2138a766c4a303b6167a765c4a30b393b261c5815f03193b1e72d89029d8b10742118a189d87159c73b864f09c53b0652385d09d7f1a3c1ea86dc9d4f0e1c7534ebd89ce19663e286589d77101c1ff83cd1be93ae6259853101e21e4275bc93f11ca0cfc12083a312453a6622e8e989d6b130c3334eb38f8a20726ffc4e90c3e37fa6bdc6a310b21f8440c8d7a9d6323841cb891e9d5f090419f4ead9a82299a755c1b90af53aa6291858b15792f4650f870f17a13a9e74d869e9d4b013c02883589d4706bc4d54ea18cda193432785d51b92139a74fc5f30ccd351e6a384e68ea709ec3a941af81b206ba74ec6690766189c364413382662ba26fcc1d30a4a37e274dc67701113a6623385569d2f0e1c1a547e581e214c43f284ce9d2b03c4749c53118012a9e1c4808919060ec45534e91905a041447a4e8f8d120c8c1c483749d1b14ac45b4e8b8c0a1e42744c7e916613a1e1df83fe9d0b0f34741c6310db92f662b08bd89bf337e42cc4e818a4a2a9273fc39d06a139f624e849b0db539ee3878ae09cf3103c20584d2947b076c1f3836304160b2451e4e778dd22c4273ac3770e8a2a840ac867f06c939ce0ec8b6a835f06bc09a4e7181e6015c0a24e6f8aea1a3436f4e6d8a62288a735c00b002a0942734c0fd01de233a733c52b1521306e3388bae96330c8c58c48ef91de306a6f9c4370cd6159c6f9864d0ca6316a732c6890d263452112c2e705d60892730c0191cc1398e48f82331201398600b800f08d20ccc6704e5f873a298a72ec23b0636038c19e4e5b8ce617f434f4e5989a2194c2e34e578a3215942cc4d418b6a350272acb8515c125ce28f89729ca7090430283390ca21a7a728c5130d6d393e2b1843a982330442e54e4d8dda1ec42144e3b8ec61bf271bc16f02ea13e40ad4e35859e0b2c2e94e2981ce0cea711c3390caa172a710c6170749387611d85ce9c2f154c30a86b49beb07bc0f180aa9bbb351c2714dd58ce6180434f4dc183b21bac1fc4db983e6101a4c0c9210c0a260256dc70f143e148c3758adb161131be0e2856918de050a6c7c5170a4e1f426b1c70d0f4e34ea681c1d91913148c2cc4aa58d962a942cc4be98bfa08b450c4bb982822dee07280f50de125e62e38c890885161e33a8bc70b0e1a824bbc51712e719d435049038d421a7c23c85170f9922264118a1f0999221e11d841f16522f7a3f6c2ff03b60fe2044c08912ad163e0dd814c8b0f1c3c3f543bb8fda16521d4c5690ac62a8209dc77d0fc502261d4893d120625dc4c089830b0e25c404488c109da13bc1dd897d0966) (q (ReplayFast.packedGroup 6 0x35942d784db0ab932b665689d713be270c5928949072226443738b3510b2206455e84eb13a52c9633884990936382411d881910b21a7c35186e70a2626442d784eb03762c944e98cb1119932b63728b3510a62164544881913be38244a48385072225ec64189909553117c230849b08ae127433b8671183a1b8c4f342ad87961b82153c2fd15410a3e3418e7c82f705ec1a5428d88be02a42308271054e185c6218c41051e0a346d38219121e1a242fd846113be270c55486b3055a382455e894913a6317c6bd42ad903e32b41568990995b1dec11b82f9053d2aa61c18389132225247048aa915a10a9e2308457054e1872568c2f904660a7a156ced512c50a9e4f182ad054e0aac56889df0bf6258c24d849d0dc6279c6568e87132132b633889db0dce243c62f89491b123822592c45f08c2115c0fc81ed13ae14ac4774ad181521184148828f04320ab44ed897b0bf6277c568894907a6243a568cc5f12c5231e4a483d3862e0db611d8b251c110c162a586b285870fc44108ae08573067c09f42258716004c1418225118e0ae41e9836c8573231c1c580130506089415c830505850db618382c285730a0c1c5801306da0ae4568837086db231c1c58283044a0b0e30c82c08573231c1c58283044a0ae430c82c28573004c56582f10756231c1f1838b044a092415c836d03160614289854901be259c4ac86eb127638646564ad182ba0c1a463c38b002600345688283044a0064463815d1e2a004c0068ad10c220062790c6e716693c7e4fd823b12a126ce3c48a13146221645a5485190ca1b221f1c2250506004c0068ad107160f8c16182c104920c1c15c83d30d1225b22fccd2d01d61bc21f1cf1f1df10896009800d15a20e2c042822513650ae6197828307160dcc1bc81b1044a004c0068ad1060e2142112c28300260034568838b065e021403e801907822c4c2de88c70d2206c442583e3044a0bbc15c85f89e3f186c309801890a30b0430c88509e3b092472f4f15860e0b02788c8331e153abe07781cb15dd3a2e34184878d62121c3594e3380be2e7a2afc45d0abd3866507870f16420cea701c323069535ee29e854d18e534be07c89a495a30e2c0b08693134e2b42643c0f7099d182e07a860a987f039461f495d878a2572562c54b0e121aca0bcc35106920c946b5408792c6021c0f78885158a0f044ab8b0312de19f46fa82ef05ce0eac0f9896703c62cdc0bc896b1a5e17ec643896d0dca1a7c70188529a5f19f44b386b70c8625b43728969095e38cc04282c097df18c470c8e84958b021c442896303c62cdc1ff40879e42021c18884068cc719c43728b108c5f08fc4d245458c2a31ca043c88512c6021c4ab83c10801021e043840688070c5c757408792c622142a2896f0cfa100c48f817905e22cdc4808401036206e40c5806b006a021c24584811da616bc4b689670dca25a430282371589100e0bc8189080606c42004403910a258c59b84068513183c35b4179910a258c1448403127605e42a481f30c5e2cdc186831117de1002317cdb902f322144b1817912de151675d85f703c62cda0bcc90112ce3ca433886e502f2259479489611106256c4b48bdf12bd0b761928d2e85171b2c16c86c6850f025c41d41798a8a259c792840312763ca434b8289110a258c14581e31bea07bc0bc8b370c5e0a1c16e8db707fe0d2c17386631af6197c2fc4d7b8c2225a4719896a8bef101c200831116050a2e792840312760a242fb8d85080e0d2c331865f06460c94145863f0c7617e25f7c1b106a2061401b80868bef0c2420344038bee3ca420189650a262fba5fcc65b0dbd2fbe34b888512c6257c4b4841f080e100459b830d0786247c6db86051af52f2e27788be944f289c5a348e98c0a107c6bd45f79e52144c2a28f2512ce23a45e586e50e4617dc42f82f1061a1dbc731890109da257c45f806104dd2f2e442896312de2c0c3458bf891d30c442fbc40708073ca444289631bea078c59b81f312ce0b740bc81ef0a26100c143895715ba214c54483ff07562c0c631896e850f0f04143837088073ca4792896503da22fc0f98967110a258c6fa81e3166e0b742898bb285bb1b944b783cd0c623a14283868b17ea31ca144c88512c605fc78f88e905122f2c16e85f10bee100c358896c880705fc78f828912c622145e584031e290a26201893b1e3e3c444b6896f01be3a2c233845d12da100c49d88e91e3e247c06f851317de155408c8107107e0a247934bef91d217d42f88bef08063c7c0bf888512c610041e08f159e46255a745c5131d16259c29d854918e53a2e372872310be1e34731834088073c7c48f817f01be144c74542dd851e0b74173840291d33c7c48f817f01be144c4748e8b82363c544b68965110a258c2038401166e0f0c6db896909663a2a78ac5410aa63c543428c7291d33c7c44289631e3a0c2418888e912ae3c8c794cf1112d93c8e49d891f01be144c7914f2792ae3c8e4b4860504823c8a463c691118d3c462a085531e2237bc6394f258a9e14fc6394f11890e3c42791c6771792297c3514f21861a101a78fc30d1e3b05fc2034f1b8d263c660b08374981317c46044f178a821aca78acb391e271ac470b8f118a82183c6394f0f8c1e1ac2786c23b10ad38ce2d989011b16247a447c29b1c661e8a03dc6eb1352) (ReplayFast.packedGroup 6 0x3cee2c08f39826e13c279bc9631d753cd6028835a97ab32b45ea4acf957a2b3c3714f338c6a2b52791c91b1e1327fc6f289f09d531c0c54d49638c92192c4b18e3b1cc23bdc4f1c9e31be938ee2758e3a975727a42a588f092c707643228f2d1d52258c76e86eb122227444d4889f13d601ec11d83f31c7e1e924b1c6490c963c8c4b1891513c624424b1c1d90c9601845d589631e1227bc49788f10d060e8c7984f238c92192c48589c51392272c4e680f7176a0db42898f229e631ac435986350c1e310c28186da9e5f273456089289d533cb40ec86470c8a192c7258e611bea018411d8b991cfa0ce43b58f090f161e2450982ff05ee36245ad880f14621e9c42c8d2f19da050c2e5840b083a354c37586a11cb6337c75483f29e5b19ac51a4f2b833e050a794c1231e4f09541d5835a9e4b0e8c5604f238bf62b9278ac6830db53c2611982f90ed53bde33689ec92c7192c4b14ebb8cda2662754c19f1e1139f633688f69cc319b44e54e4b8cda245a71dc66d13e937d633689fa9b732e2c48b4d898cda24d26afc66d12d5354e3368a009a5f1a0c1d18a9a975f2f4c5f688fc844b1bac5d7409f813e089265fc09f1d7517de04f85f687c7027c1f14cbd813e3982656c09f1979328e04f8e4a991f027c6af4bfd813e37d25eac09f19452eb604f8d52966f027c65f400f813e003a00bc09f002d1cfe04f873e8033027c00c4b13813e2f52565c09f15952b3604f8acc9607027c5894afb813e2c0a183c09f060d2b2604f8ac89553027c59b4a9d813e2bea425c09f10950f0604f83c08157027c05541f1813e07c251ac66d1405287651a833893cf19ac4b749af813e2ff44d7800f19c1278e4ed8c3493bf03dc5be49db94d61b8a4ebc38f1539274e3588617123d270e30b88fc9347256404388e0840b081419c499196b605024bdcb8f04d5258e0e58bac8ed7192c3b5826e88df1664237859c929327bc47c854f0a7e3452496cac1125d243e2a8853d0a9a23ba466c6890d65231e3448ef70d6922761d883f291330ca41ac46e3883e2d9a2aec41b099912761c186b086270e84189449b886e138a24cc11708c3020c0c6445f9a5e0d0222bce3b04b90c4e0868ce8855b144c391417b8966159c6fc40a984a6022204fc0a913ae231c24e849902f6027c4c889c313be02a44eb8437121e276c321830d125a08dc2d9806109d6323c4e940a9813e264424c817b093a190c186892d13be243c4ed8963055a279c18980a913c50c4e4b185b315521b946c540a9815205ec04f89910b02243c4e188cd12c613c403089db08be118422b825312f60c4c35886b70cbe154426d88ef137e07344a480ef066d0c4e22f846108ae0e541cd894911de0c5c147c1cd175902a64ef80a913c60a3c4f386691386243c24d89da83fb12cc18940a992c6276c24e849902f6027c4c889df0b66190c186892d121e0ab45548d8b0dca279a04fc3e513b6243c04f89e3051e279c4ef89c30cd2258c6c489490152275c0fe88cd093713b44e9848f883e12cc2b38437062737dc27141fd851e279c37489db0476127424c817b1386190c17881fc813f258c48789db02f6268c44c848f09321274554809f129208ec32182f1138602a44eb86eb17be274c27688cd03fb01840ec8b888153270c4ed84eb13a6379446340a7824613a204fc9c313b612640bd849d0c8607f44f386e7013e02a41f2831305e2243c1908cad119a018464287e7103e029c1c2889d18be0d2c4e9822701be312a053c9e707ca02a4053897b07c20ec41aa83f104aa36fa0fec09f01520f941898aa90d2e117c230849b08ae127437086e31cfa0eac2ae82af073a07f447789d70a56074c3758a1c9b1305ec054809f093212743218313073e15743584cad8dce243c55489db1346226424784ed09de274c5ef89d6992708cc1a04b7987120d2a56fc2f91b811aa626f803f08650ab624d849d05590ade08d8d80851b0e5462f8da519d107fe387869e82f7276c487828d0bf6117c05480a708c2115c0ff892d0c3a270c14789e712c60adc190817b15be0e5435483e106aa097c00a8221042e199c1a684d909852b7e19080a718be0d2c01d824f042e0d640a38c7682f71a241c486b302f60de215bc9df046e2524704881f0f5a1e343b78b5101120adc1d583bf13220be41f8826f0dd201844eb88c789de233215bc3290d12117c05480a706e60dec1c7816501b2005412f835c83ff243c22f86171df20adc4ef85fb03fd1fd62d9843715be2af20ffc9c30fea07fc4c886e7118e25243388b7913a6258c44ec89d08c2317c190855d043a092c1248a8d082a199a5bccabd083e32b440e89d70f8613bc4668b2580c2324a0ffc8c7129216cc3fa845f08c2115c1868d85138607fc4eb8db909de13ac47788cd13a603c45bc41ff8ce2029c04f85810dca32b44e984ed164a07fa656c5230e7b1cf455e4b25823633a44b148c78fea270c704881910b219c4592869f0dca275a3fac45713ce39f45c689df118e279c73e89630abb197c62f824b04920d2c42687f4856f117c77c85fb0152029c230849b08ae127415b8cad13ce1b8473e868f171a277c4e1855d13ae0f4c4a4839d072223bc4c883df0a561bac6b286a51d52037c42f89d30e0e13b473988cc8abb231c0fec0a9014e027c24c849b073a0e4427783df03fa))))) (q (q (q (ReplayFast.packedGroup 6 0x12842ca47318dd23e0202cc5670ce21ba417c823307a20ed402c84e309d2195c25d812d06721cc450988591205016611987f30fd61e343b7870f14ae09bc02c89029037206c1344a29898a3e6453f8a291f0529fe21d8a0094531ba421b8f8f1be61fac24b843b137222bc5f889fc819f033c45989bd13ca246c50184ed139e27c425984371452022453f89ff17e2107c3f587bf088616242714a7f886e29fc17c8b5104661e0c3c48a130fd22e3c3d38bcf04d23ca46114a7f862e3b1447d87091e4a24e2514ca03086e0ca451488fb0a4a03f476287af0caa208c3f585d51a162f3a514c709071e1ac435984870c1e33f2496c7a30f4e1fa45c38bcf04d2048c12a8898819f033c48b84ed121624442b384b3086e138c3f58a7d122a205c43385b3083e2af464185cb0bf6022458b8bae819f1ba4067892d1452074c27689d1113e26a44e28a7f125e185c5408b178d122c9a540c089190629e444e4a7f8ace3dd2514c4ed11e124b67bf84c50dd2159c2598df911ee10dc7c78fa30fd51ebe5078a1f145111b656088dc819f1ba4067846d0112320c43687ad0f1a1e542768f6288db159c3748689071e24b446383ab07a30be41f88b170f45033e37480cf01120ec423683d1008e29fa236c6e919e2272c49a856719060e8c30b8e511bad0f4618b83b10cfa1ba464184b310da21943aa87ad0f1a1e5420885b3113a0fc45298a2d13b21eba067c689071e231c1d580cf008e012c02488ab1f1629f44338ea11ced033e1948ea5071e1a2458e88c707a202ac05683ab0dd211b44da89dd1502159c74480cf162f1e945448a0f1656295a236c38f0d12231c1d586e908da0be41f887a30f4a2a245078a570ca239da463c32906e60d54172c2e51de511b61c788c7133e270423648c7871e1ba421b8df31f1e125c3f5846d143e102c6968df70a26231a496c4ed0d1224b2540c3290d122c7449a809f162e159c2598ea51396097c05583590246051c5988bc30fd6144c50f84cd083e27ea236c6891f6612cc2b383291d4a1ba404f8b171096097c056835506b22a041d58123028e189c5988bc30fd61fa453e8513143e201c43385950b32133473b846d038e2b0a7d9c929086e3e3c3f58bf112651e6e25d879b109d3ec6206840f0ace138a5dec38b17793ebe399812c9f5b07840c241dd8cfa0c5c44e8cd5032607741d880b707e13eae2a98ede9f5323dc21b88ea9f4f011c02584e89f4b00440af8be701553e8e46f88e710e623b447888eb17e223d27d0c03f09bd3e7e2b38e6783a6399a7cec2f907f13e6e1908ea507121a246748103022233827ccc7cb1231019e086832106ae019c0a64f978a4a03f45114ecb87463aa20e8c1d11d953e5617f884e9f2706fc0e786fc88bf1d5c22f4f91876a36d27c7c5671ba51eee24987ba9f1b2a243f4840d1c993e2e023804b179d117e22f83389f13320c4714f7b990626127b1cc5d12212ef604f8f7b177a063c041884698bb27444d4889f12fa0c5c33e83b1113a28b4529836507e208e47b14bf1883e205c50f823b17e130366068a5297e3172c5f88c4b0b6a16dc62e4bf1883e205c50f8bf116e13e1e0e3859880cf0434781834d07c200cc0334a7f8ace318c53f8b309f0b1ce42e740678136019a7c1c43b13992bfe11d841f15fd3e060e98f729eff1ba44758cfb8ace33ea3e5c43b12210a2e14587cb0d8d3df643688650f1a205c7114ab3956628b26ebc4b310ca21ac50f87c51bad1ebe07580ff0f5d3db60a48f6c9d130be42b386e907e20fe41d581db06ae033c0918e889ef704040858846977b0ca4097815f01ba3db45de4f7999ee3dde53c8c829eeb074c37482f904660fe457787a30f4a1eac07c8a89141e203c52b859d16562694251884e9ee719c47334cfb896637e2067c23305f21e0c3d18a5706820fc4067831901fe33ea7b8c2331b16181432a8e3a80b301644d24c9185f232427b7c0fd0ce22f3432b8c0099e308cc5168ab319e13db60f58ac89af3092412588269a6734cc6bc4f6b8cd6273a7b4c109023a33827b3c66b104d3d96147866b12a937e607e8df89ec703343d74f618a9a3d5600780191ea93d7e345868d0031115e0248456935f11a44d74b85970a1a7a7aec68f1b513d6e0fa81e701553d666518404960b144c5824f578cd628127aac01710853d4e0f580aa9def003c00b801910592c9e1c686b0947b24c43098f368c8f1a0c36e428f851e192c72584ed1dee39846fa823b083e191a325c66d11a9191e323864b164d1ebe0e38a3c887310ac21c87af0f6133f62a08ede84cf0fc467e82669ea3074c64c4f4f91b219a446a4f4d8386365a7a5c5410aa631ca7a4c54d1e6d3d1e1ea832906b93d16262890f12913d0e0c4818d035202fc1014f41871e0dd279fc53d1dbd3cde00b800f0032006a791c0170032003c4184b0d86522c3271dc9b3067128d63478a349aa700643fb4d0f8232137a51ac3290ccd278e3078d0e92c718c405546499e46273a147c28f1c763bdc73086490c96278a3b5c9fd1bca27ba147ce4b1abe19ac51a8f371aa6258c75d8e610c8e192c030828f1cfa1dac1cb8d8914ae1e245188d831be91dae1e583ff05e21dac1198d89191e3cd60278f349e6f160409b8f3709e13cf6571825e9e6f398479b866b1c9601841478e7d07363aa2147c64b051d) (ReplayFast.packedGroup 6 0x12cc5458df9101224ec50f838906460d2c79489688cf7074c374895b12ca257c29285670966166455288071026202433c867b0fd22a243d68a1f1f1e1b341fb84cd086e106c6a44851949a1c8a0bcc4ed02f11d8601c843282f301644b38059120201640bc895887a31ac42a089e282f325940bc843b12d905e64b284b312be05e47b7838f0d1225a41e8893b021a380a1e8c41f1f2905e6374816907a204341d08c2d069605e419182dd0112092c6418a79123d0f462b3896512c2256c44186e912761d841e88089123e21447cdc68915812de61918b789f33154c6844f958d621acc2fd85131bc638727c9cc5d12613e0611385ca9e271acc24386b10a82183c65d492b9e261aca428c38f0746022448e887b12561d8205bc0b710a129e653c8c229eff109c2e54c498bce31227bac933083e24a27b7c3b112ad363e6c787049edb0a047794f6384820d0222accd508a93d4e2c184429e53037c5ba4f27966213a421b89c49e0b013c02880a101463cd444c83e099fb0c5c67e4a1d8ca2193450e4f03976e175a750c321150e0d5409182551c3504b63f480a70259386e3b484371c353a261c6891c9d030fcc3d187a51512283c59583389ca310ec4fe4e4d833e1392288c511098533be3748c1b10be1eb43c68cee9c5308cc5768c229bdb320c49e4dbd82ba3eb2677cc0d08bf117c18d8e28981b20cc7c983f31f2a0fe25dec52b1c31281e2378a0715412afe2d98d8295670e241a44a4b8246206a431c4370949214605d859c8f370bfc37e47618dd2320c43687ad0f1a22744198f91181a28b2399c56519dd1cc6559889c8b1f12ec06584e68a5303f46f6425b8de21d8412d412d951204b20e8ca890fd22f142c789cc82e704441a6412d8fd22914271864f0ca61b2c79385d480df074c2b384370dd201bc436886b0f5a1f1440783f31f2213a427181d10f3501be0e98567086e1ba439884e9178e138c726864f09760ed41d98d87025a188439787330e821f441bb815b0a5201bc23781730ea2204a398c1d30ace1ba43f987e90f5a201c1f98f911cae074423783b315422b0c3108d868b1f10dc72642ad882a218a0f0c1e11ea5019e06f858e80b3016403389f9133a280c27689cf13e212cc21b82ad140a1bac291873101be051c6008b09169e19343ee82551b791cc65018d65044e1d544ff42ad9236273c27689f109660c8418988fb0a4a27fc3aa8227046e2b9c49c406780ce24144ca899909da26344c98567096610dc27180cf132d019e02c873109da27a452589f70dce19c40338d6501be043478288f280cf1cc452589f70dce016415689f5138e10dc27689e90642214429888f31a723db40338123179e1fac3878ae113e5214611384b310a227d2525c0590e620ab427689e9096627d44e3843712260e7c4988a4b13e616cc20f82371bee172c27188150d7e3842525c73112260164156839f12620be40ee8089062623cc4fa89c709da27a455f851d0a5e292c5de8d64949727d421b8227149621ac3e28bcf024631ae5438c6b169d292e1d8867d114626b44ea8e9d0d961b242b88621154227cc0e785b3083e0fd452585ca957f016439884ed13d212cc4fa89c7157e2ef606f8147169e095409d89f2957f271c6b2822710a327cc3aac5b3083e378c2e542ad98be33a40818111028e0ab400d473180b21cc448b84ed121624442b384b3086e138c53e8867190602240ee8f988e631ba402c84ed10a21cc44e289ed0ace37cc21b86210c4e2afc4f786710eaa399c47847559352227c4e886e906423c0c6c680890eaa24ba55fc313073e23c449781d305f22a9a428c6e910a2159c5de843b1402273447c843703a6149455f8f8e977b0c847818089190610ec4358a01139a1f1421b8f8e80cf2a1c5a782eb00cd2146374831303ba022433e83b10ace320c43587c51f1e3ea40e98e808eab0ec464182f910da219443587ad0e1e1f0c3e283f51c662f1c0e38aa10a4e1c8a398c32106960d240818111022a051c42382ad842e2d3a0eec32107120d2c1a48147169e085c7cd405980b224fc4c78989111626744828995133213b44c689930ace12cc21b84e30fd62fc44cb4059826e01644a689f913ea27544d688a3122613b44e389e9096610dc5de89f70dce19c474482ad01120ec418b8cf103ba3c8439184790a361cc472883028e6316e4310875510a10776429885f0f1e1eb40ee42ad92261b9c74488f30e620ab44984e898a623dba156c329013e0e2c7b6881b024604bc0a38bcf00361fac041870f055a063a5dec4ed13d212cc48989f5177a022433e831713e6394611d85b319fb376c5164c5d87462b0430b86850d0e1adc2a98f36977b244c4e384ed13d212cc58e88f301fa2bfc4f94b27871a2b0258ec689071e1ac435984870c1e150479b405980b225544a888ff09da25144a58567096610dc2718a299296253c067c41f1bed01660678059116626f44f2891b140a13b437589cf13e2221c4ff492d81fa3b143288b2290370ca444c8c6506ad1cc619482f9046624b461183ab06ae0d54091825510362f3a02cca290dd204dc276891113da27bc4e8889f135227142b384370e6237cc47886210c4e01644978a7f0a262c740448c8310da1eb43c6879518b92c761948f6d177929fe33885670dd21c8c548858710ba071c0ed880f1542)) (q (ReplayFast.packedGroup 6 0x8ec4cb40b589aa167c0a280b519ce110425280630e261f6a068c07b13260164461899501ee26244c782a7168e1e0c3c5878f15122d6c52e8c270426144c2c885250b0a04fc472823f12e219f418b8b2d06ca1b442f3819901a21d1a109c05911862d1c109878a85a703dc51142a780f60164461899513262d1c3c1878b0f1e2a244828b5b01ee222c4c48c470426144c292852111ca08fc4b8867d062e2cb436586c905a6312211fc689161d084e07b8a2480f701641098425119e27a44f7823f122227bc03d89ea817b375415340798ce207643748e4306821c6442780f31a760bfc02d87a30f4a1ea45a48a890e1e1c8c48185271baa177403c86c70b0602f211fc6710dd227444d4889f0536223c3d187a50aca2a24507870f0d923c8439185dd08f21f4c3e68e43158608bc11f89270dfd2b0e42887cd060608c41228857124f26940718dfa90a308ec1198302884b084c631842513ee249c561885112252e6e70c873695871b9c5a38a130f4e2b0c69d891295871b9c50988590e46146c790847907660ed469e8e5b13e5249e4938912950319c437387a30f4a2a243878e190d923c8428d852d0c420c0c1228a80924f228c4d689d5084e2d1c428c23b13e51c9e37388f318ea131e2988850861f212c1878726884f19c4373878314262a243d388590d920fcc4198d3b1e421c8c0e1870508f2177428d87d0884b084c6318edd1cee246476e80f70dd207641d983b513c222bc4dc8b9b05fe213c38087b5084e352c19d805500c21e0c3c58a5d101e33045ed8db1084a131c6298ac3124d33062b38abb08de10aa5cdcedd173608ec4fe4b9b81ee3304623805b1735330676e896d07561ba40ec8cc101122784457884f1a0e109e45789b9084e27f2683c32901ee0cf43c5878916b62e3c4ef812306ba09541344a7180aa0512213c0f70cae269402a8427028a29c45b34c6380b22344612c43b11ad2a065078e190676146c68346bb8efa1cea109c0590426233c4f481d90dd21aec5404b1d8f462a2463146bb93d21ba40ec8fb311e203bc58e838d0d752c767d988f101de1a2437481d915821aee4978c911221084e02c8c2511a22c7435d8c5d071a23cc63a897f196619f41d883170f06284c3c787a7165a0d941f7815102a6244c16488d119661e2c5ad80f7114626b44ea82ff0dfa1d5c09f8d9f096636641098cfc8d77234407b88a3135a27544988f5111e631d47c983b3122608cc6488cb106821aec3c1878b16b629746cf813f19f212cc5118abb1b32049c42784730a3a0c643da8ead9d5a10aa7cdc2f904662bb41f74f5191a203dc0b4838f12fe32cc33e83b1062e1e0c3c58a130f1e2d6c52e87a7165a0d941398697114627547a8891297d712d425b8158963b016461288d1163a24c462e8ac10c2e31d434486870d0a1adc4bf8f3719660ec418b878314261e3c3d38b2d07de09c41788c04963b234458e8c751f260eac1d8896701120ca434486b3090e2faa7c9c0f713e609041a08a130f4e0fbc17c8912963b05a458e897f07620c5c33e88d101ee27cc12083410f061e3c1b28b2d04e6244c07b82410682284c3d3878b14ba2d6c45189d50d2e3d4617c8cf907de070c38087fb0966288c70bc47309f214da67dcf9311e518be61a862f168d30963748f5101ee07646608089184a0e341c78cfb11ba324446d4c259ea21ba40ec8cc101121a2407b8ba30f5e202454149af8d1224ac3448329135e3d040b08e171e1e30925f5cbeb0aad26be3448ee3013e0ca45ff8f4102c226ba73bc1d901ee1ba41f98dfb0f46194473b4f5180b23d441d880890dd23e6c1c6838f1f8222ea7cdc3b101121a2456086e911763e6c7e0c8b71cd2074c64888b89f370ec47e080889ea33f0c02c8f9b07460e3445b8f5111813e6e7e180591f3623047a888b71582185c35b855318413d463748e691ea13f162a985411ea93e6e7cd8fc380b222ec7e288b71f860e3c7e34fc380b222ec7e18fc79182234c12088609f8b1ba47348e2911713f0e02c8fc119f622da7e0c6891e53385c35986b10a82183c7aa4ee38aa6186c35a4b2b8f462a245954e7f86363ca2207c40f081626a45b388c49b6307643748a8280b305e402c896e9af30e746d88ab71af136c60868e7e9aaf1bcc3028ee28f3703ac6d88d5688bf1eb43c683f908be1e6a7dfc32702060d327dec6f314be2b827ddc22f0de11d1e0ac874718a5383e42c88190fc2383c2664e77951239da7c3c56b1f0d3ca60758f289aaf03ac6ab4861945a218464146cd892e12543664cfb8dd233ea6eec8170b9521a643588690f8a1df421b8ddc83630dcc0d88378950b0cbc5424f798dd23de2048c471012119ee088867a9f7317ec1b64fb78fba13320d8c1b102c9330e0888cc29f6b1a245934fb3871e1a2435984870d62150430788749f5b3e7c48e8ac11f333e6461e4e13821a384a7d1cac112653e7e1d083a312393e5670b86b30d6215043078c3a9eff0cc40af8eeb002d3d2638787229d2f04341918e969e5312dc5da477f81760c0604b877f060137e611e8f7e9a93092c1a7446182161182306c0b50b3d0246048860c82f313b40bc4a798a7a3d220bcc05902f2259a0b6c16d099905e602c817912b119ee124883882f305e402c867b11c21ba44b686711f3d19ee37488e10cf63dbc4b2895f0ace) (ReplayFast.packedGroup 6 0x1c7e47e839d185a03441a48351064a1ea2263c71f027d090e0e584c680e3003c2a4818e805f01c41218057005e31820b6c5c71cb21954329816d06c92c3e2598b0e958f2b84302885910322af2397ca450b6631345638a668ae315c42b684b30fa22fcc3978b2f1c4a2c543df4b1b95c2181411b8f84961f14c46ad8a6895cf205c7c04ac38966126a559c51b0d412ac61ac82eb04aa097c09d82171c4d29c60918a259192234c21b8899819e2f3a393c6710d2e0c8435c82550e4e205442986a10a6222dc512860d11762afc4694727948a23243b488d28c4b10dc5e78dc90bad13fe1c388da898316cc640415b89fe12dc0ad415f91820e1445d40d191fa092c1248810804b034448980d107ca1ae402c88d1098a01ec4a68625004a057c49882f9098227dc1d088f318ea0fbc3d3870d1aea271a260c6b907ca131403d80d1129a01644688625004a057c49882f90dce1302389c1d50e09057e1cf839d0e4e27da012c6b907ca13140688625004a27dc373871301a21ae41f284c5004a27dc02c88d10c4a1c9c0b4807b129a057c06889310d720f94262807b129a092462f89668e270be4260c2c313e5057e6988ce912cd03760af8f431d920374042865d09823dfa312c3e50d72016406888d1098a01ec4a683b112fe18941c48385070e27dc49888f318ea1b9c33887128c4b1ae41f284c500f603444a683b112fe0c8c4b383ab0c491c4e17c85311ab9189662f8a8719d20d5401d80d5042e006a1f1c80f19bd0aae1918ab281a31ae41f284c5004a034448c86b907ca0164262802500f6189406888d707c6022415588f9113224dc1ce87130fb5226653886e918461e8c5448f7a8fb70e741a4834b185a00ec12488448e2730b41928cc5108918361ce8349069630b401d82490d290f8e35c83e5098a009403d862501a2016446b86e914e2076419187130a4a23e41c387db185a0d241a5803b01be21141f1893705f21834091889912d91c4e35c83e5098a01ec012862501a2016446b8a710e261ae41f284c5004a034402c8db111ad29c61d583b1130a25b4191835706aa048c3ed88f901e214945be8d911b611f6e191838719720d22068c6b907ca13143ed85230dd203447a48808944f03d45384a25870e33a462f821719e51f6e01280591849189602c88bd0c4a254c29186710dd22152312c95301a3159c68140b5883e383c34e402580b2034405a80250c4a1f6c1d583b112ce269e04483210d120e24747856b06e51f6e3ed8966891330142448bf505d229423edc91301e2072c0b487db05f20fbc3d3870d16d6271a3edc32112620e7c5738af319d200ec09080d50d932a1c63283588c4b009405a80590c4a259a33ccbcf18da0502312c8f307420c846748c5f185a1b34698460d9dca0fda2b2ccf515ad009605a80d1004a0e2404485650557149407883b1055515961d0838901120ec40ec86e907e61e8c5448f888557076437485648553379c00c402581a2076437480b505560aa41d583b101123a3c0a7860d01e21494312817105f21d343a5870d0fc220240a2802509a9183634483231d1e0dcc2a2856b99d2035c3ed42a983b21ba415480f10a4a159667b860d0ac90aa60ec86e90552022458e83f28a8b19e434386850a8a1b22154c6e90d12269c06f89270552076434486e905f20fdc5d185658f56203c0ec86e90ad615924d3cce90d1219e2493cf1311b519e649588e0855702d433c83ab0762022434483231d1e0dcc15580d70fb6274a155c3230d1233a41a7891f05561ac2409cc0b1ad51f6e62f8f050076086467042a983b2311c17f870d05511ede46d88fd013e04143d4c117102119e606880b50cf2144c35987478d0e1a1462186b68c1b1e9c3d5870d101e18340a24733822e1e8233cc67901121ba40ec867d1e0d1c6600a86cd842e2a7a364c8e11e961ada33cc1d90dd219e4364856b0d9a02ec0598b1a8ad71ba42b58f87154a202450f8ad68d9b1b34389c8130f5a0a6a366c6c903b21ba414d85658b3e1ccc3d187a50f4e2a2450f870d0ac91b2634480df19d2274a33cc1d90dd20fdc3d5880f1505159667686cd028a1354673840b0ac918ce00f8e148c4b0fe455881708bcf1acc3448c1e8acb11042b245d38822102c2e689b08acb12943eb87d50fa21c2c33c862482f70be452140b580f605ec47f4025804a02d2212c2e90c6505ee068807b129a10940bd86e9071e3e7c04483b118461e8c5448dec884b034403d894d084a05ee46f80f102f5109603d83d19f323e52068c05900f622f446883b9116e034406f817b8dd205ea1dcc3a10771034606888d107a20e841c488b71ef202221e8cce9117d0ee67948c210aa6379a19ec2f91175058e34480110d621acc24382ab0c26058c00b40d187560ec445f88c106521a241c48e8f0d621acc243850918123d5203dc05900f6230c4ca899301a2266c3728ed884271a4c0b089a706e9034603d821301a10b4e16a85d2854f186c61c40d180f6241403d80d10d2e01644ca8993118603dc4458989131e0f4447282a712e219f418b83b707720cf43c1878b16b629744078c47184e1c043db87db05a6144c29084250b222dac09f814500aa12cc55d81271d5910964618c4701a606ec5b584a50ace16721e8c0f70a4a289a153c68900f60e3c1e8823e81a301ec0688213920a))) (q (q (ReplayFast.packedGroup 6 0x24a2272c16d084e02444e4823b168e1e245c787830fd203dc17c8f9b19221b0c1d9823b133e27044e58d1f04de09a402d825709663664272416d804a0844048842701ee3794030816d01120c5c5d081cb11ea152c6178427004a084404880f700c23794262816d01120c5c5d081bb026e1a5c0e588f50a96034c5d78ac682db1a243d48a7111ea0e345d78b988123109c09b8025042213140488945161e02241d884c5139205b45ab88eb0a960c1435b82890d0e185459a4b57826e05a4305895e96ab1a5c79789290d0a1a1c5128b35802e003c6a9460b864233a462f8c790076085c1278121109a2b020b6c3a1073e23ac49481cb01e20be411b83ef0f4e2e1c4af832116b1024601282110c16253c0128b3501120ec433e894710fe250434b816d1f5a247446f809115822894684416d876219f420f8061004a160417c823714861d943b3876d170e287c40b87c30f4e312c2e7844907de332c5bd860703aa1f5c2534091883e01841f2816901e235d41d287350e6e1cec149878f143e205c3ae84d119b605b42248657012217841b14b35883e1a243d488df01e235d439b8a1f102e13545758e588c17131409b8b0f01120ec409b860b12d20c8459a8a7119d2317c4268c790076085c4164b3587420e7c47a8933039635d417c8b568c17018409b841f0c162cd42a2832119d2317c63c822704aa085c1358d590ece16cc6ee460b8b020e841cf8b3511c2239c439860b11b92cd60788d750e6e287c5ba4b0f8d120e2419187a915821acc35884870a72183c00b800f0032093c090834e95631a1434388ee944b151c5b145f196aa3272284c3ab1ede1a241918e8f06e61acc35884870a1217c4639460b883e018417c82371486307c64287670f4e1f1c3f3881f0c160fbc2248abb0b96173c0ea8471094e03942db8b82884f009427784271192009410884c511a62fdc20f8a250f1228c42e585b311a928961a08a2d1cd22c3c0444427884e2892538c6b10d66121c30785391ded289601288bf11a6232445e8a7106422354512812315612c3e45b87a98a9608fa108c7a90422109c46b8ae7923213143b589cc958f01845a38cb10f120fb465447a98422109c46b891912a627344b6875b93fa107c0308321140232d447c87db086e24dc22282f9190a1f1a213c4ef0049084610884270eb61b9c4858bb30a3603dc486890710ee24545ba86e70fce1f843c68859186a2d1c59a8ae11cb60c6418d824510ad1d6e2138571804a13bc45c44278422109c2b8426780c203dc5a38cb10f161e2450983e716b62e3c3d38266884f1d6c4e0899f112a27243738bb30a3614b407b823b168e1e2c21389b316b629741d983b50bfa33e466c475b9bca25a419a87df0ce21b9c3d4875a8fbf01843ef47a989661c7a3adcde501ee1b9c4fd88a70eb515c62b882108e4f19c410286a10caa216440c85ca8ae300942b884ef11911c7e2498497092a316a2b8c02509de235421b84b31196231443786710dce2fdc4698755083e033c2968e3d1efa2b0c27385fd1d3a15c2108c21111fe242c33886e7122e245420f8ac7161e1c7c46d42438ede0be45b087ad0e0e1dbc69d82090e0a36645dc42118e4e0844121893a8c1b092c5d4424392d2257c4b586e7083e2c6c03084b30ce210dc4b0895b123e033c2228243179e1ef43e387bf01122a243d6860b1a9e3a74306424392be107c2d98c49161e10dc04f84450f522b9c3df42118e4e314c121894512a2253c20f80610b66251c4a086710dce13142598437145211145e787bd0f8e1efc5228a8914ce1eb430587691d3a0844306cd3b1b31090e3738243184619c43068bca984727245ed806112660be46118a4b983e1e9a306c6b907ca3c1419086710dce292c4e585b31b1624a41ce860d013e33a46168d68949712cc35c83e51e0a0c8433886e700c2107c58d8a4b0c1a24d421b80cf088a31845e74a4b864204dc1c38ce918be037c63c8217149635fa5e5c4b311ee23ac47a8fa91796018420f844518c3048c39787bc98a7314c4a8894500c2253c20f85b3098a10dc514844515861ef43628e1098a70ec404483ab026e19c43738a87024606bc2638c53070e2f2c47a4c5386520d5446383710d223db46d34bcb896623dc4758fa9019e139a263c1cb01e2131c53447278e4e2f2c0124c4992d2257c62988e08e4f009462486e7004a1ae41f284ef064223545128f0502461c9c1ac4c53883e2c3a538ca71189313bc45e4a7189de2a1c53888d4984b070c69145378fe61f9c25984e308e615b429b4c1f8e1a2e1c63f47b791fa1edc5d44bdb91ea0e7462f8ce9049609247484ba3929e3a5c47a4b7d80c209b258ece651e32345229bc53714452bbe52f8340950300b44d2475b8eb6109c7148c35168e0c6411c8a8107e620cc69d8f4c8eb719c41d883b3076a02241948b1d0a5a146c3ad82ff07ce213c71c87b50b722df407b834119621e2c5ad8a5d1576289c215475b963a146c29683b5076619c457781d5109e38e42dc875b16fb08e41158757134a365c25b8dda8eb703dc33883410f161e24509878d16b62e3c3d384b30eb6269402a826798fa099a577c3b5076603dc1fc8aef0f4a1e9c11c822b141e1c3467c8d96963b03dc33886a11c32217c3d2878d1a7630d467f8b46962b3dfc34880168f5323846b38d6b1751) (ReplayFast.packedGroup 6 0x23ac4e38bb901111c9e0e586710dce38bc5d2814305fe1cdc38787270d3d1726037812d0a6a1b9c33887c90cd213ac5f1897319ce10dc2b3888f19ea33fc2e449738dce2f8c03786690ce2072c6458b83114626b421b822d047a072c645869f1cb625cc2e286030f9a35bc6fb86f7024e139a645c85310be29143d68c8b0ed114d637386710f9213ac29a89451252271c190856718b618cc475453580c21b9c33887c90cd22f8c29a843719ce07642b38df30b0e2e244478a910c42149c67a82ff1c7233fe2058cfd9bee3ec267ac04700923182673c94d11e634e466dc32116c9327e33485c9193b159c4474633873a2d9229ac6e717c619c429a840b135a14ac3194be3892e37cc4ea4535839616cc334853500961aec67647279cb625cc3018e388a6b10dc03085b30dce072c5c482f705fe14d428f85330e4e1cd43b28d9f028609ac39cc2571b311c9e33486e7148a2a242e8862117e638e45f145358396018433886e70c661c8c211885310be29143d687070ed230340a18257193d04b6096828f004a27bc29a828f004a244229ac28f004a01bc29a89ec8adb12a430c8d1a8a6b0a3c012889f13a226a44e289eb0d720f9403d858109e913de1478e43134a376a27ac6e704762f140308b9909ee1ce42fe828f086e15b429a84f509c61fcc53e87ad0f1a219c69d8e43109e2f8a2b6c23b0e4e0a3c102872306320c6c4298ec30fd215b427147399e421ce470444f78cae38ec10285fd09ee14d25e2c41d0c0638f25c0c35106920c946a84aa78ace316a40dc6051ca904b635c8f2d004a252c4e289ef13d625940378025122219c4373806113da1f2421b892f1b1a23c40e585f104960924423881b01120ec464e8e2f0f460844270812c90370e1440d80d519d117c603781cb18be35941c280df011217c40a241cf85fe073a37cc03f082505e637c8fae80df05e403786b907ca29fe2778f6500b101be0bc806f117117261d986e9086e37cc2e486210a4e29fa542c1070232210a2e4c6e9086e37cc2c386211c7238cc5c087ec80df01bc45e43b98eae0ce2037c28f004a233c46484eb11a2232c462886f17ee218446083b911ae306c46a806f116d0ee65fb828f004a233c27588d111a6218446085670dd2232c462886f07ca33bc33888b7117e3dc445d83b907562f14740886d10ca076c0e387ad0e1e3c421dcc38b06523c6c1ab8bff035e3d542a780851e86062c0d48c76867b185461040dd81ba153c29f8b1482f30cf4276817885870be4161417999b605e44b2433d917e05e666d833d02f213b4488433d917205e619e83e502f10cf666d85c9119e235c46a84eb11a21ba4462886f06421ae41f286690772232445b88d303a6159c21b8df31d4204b431086270f7a201c7198a0703222a141a5839f067a2a9a542c321023a042426c8c79108608841758a8507c117261f285c902f31ae4277866b02f1172646a86b907ca19a42e484ef00b118ce2d985cb0e721a822e4c6690ce21b9c1908cdb119e339c45b8b65070e23041d884eb1192234458884370ace21ac31987c504aa17242744ce78dce232427588d103a614ac33484370ace166409688068097012c02485d499b7009435c8f2c9997180c2e349a78d720f941d583b1134d33260dd80d28a23036c2884cc5801e00646704cc181a20d4265cc38f071a237205ec2f5017932a63728f0a81db1bac71f402f81da00ba2fcc0ff0bf132063728f7298ff1a0c79840af808a02ba294c28f0a511fd633687f498fb1a0c5834a7f8cd629fa503ccdf140d31be2058ed6805f108c017456b864215aa2c3c5170b0d31961478cfc935f04a463746258cda1892434c38f135d18ce3368868815f02bc3194c638cda3c9a208c4111a8131863368e1a98b71bac7334c5387163e92161c6e70585312604f8ef48f370c6c3cd4c238dd633da60dc9d71f652ee61d88f7897531ba47c84b838dca306a5b1c66b1f1d04ee336813a96c30e8c7714ac38cda2b0a3ddc04b0f751da63368768962b0e2c58a4b598d123d0224cc39d09312d5e1c9808694f3150c53c449d8d1212725aac6171df11d861928f1c890b12143b042dd86420b72587c3891d11134e28984d2958f03ac55ac31b067529c60a78374839f073c1fc4a6b839603c409f45658c9e15923fdca6b16e91cbe0e580f11bbe2dd2389c3a1060915c62f785be8a6f12cc20f85b3084e084406f88151f023592272c3170111109e2598b750fba084621b87e917821cba048c1c30e25009604880250422245421384e511fe03dc29b878b14ba2dd4485453799662d1c044825d175d13960488025042214dc46d84271216139448a45378a960e84664830489cb107c0e580f115761f9c383813f024624041908359122e095409d4427812215c212ec689071a2c5c51286130d6614e465d416d8b660972048c16d004a0844048842709ca022453888eb0a6e24a41d18b548a6f00944e4823b168e1e0c3c7867d07620c5c1b183650f1a22544e080f70d2e16047cd82730386075438083770ff61d145f58cfd0b661eec29b4a718122109c0b689c904762d1c3c1878f09ca022433e83b1062e0d8c1b2878b14ba2d6c44a899f138203dc0e5815302aa054455a82f705fe1c145118d9f0a5e1bc413d8cd889cb05b40128211084e1a5c34487a911d6072c2728f2f071a)) (q (ReplayFast.packedGroup 6 0x31e401d821719c2058c12740a780f201bc1d8808904a21ba435e8025014e293c4e240a784a2142435e802507d61ba434483ab060a029c12e886900c20ecc1da80ef107a08ec2208bec876727ac11d83b2814f094437486bd0a120c1401283eb0d862f4c1d989d708da018441e80ef11c20ca4053446d89d6244a053c06106de20f407788f511da029c47b43b38d720f94488807b00c21ea45cc88f0860b24ec47f894f128e21fc19480a712a1094634483ab0a120c141288b27125109461d9886904a111061c68fa284a31a241288b2711f909463448251197211b212ec91304ba23f2128c06104a10ed627588f284a32e6411d88a71362276412843b38d1224745878ac0860b142434483b312d224044af893b048201843738b9903b223844b3838f06090ece14986b90a123d9401283ab026e0ecc4858945138a0be45f686b51d5e23aa1d9c13707560a4c28486b91eca1f6c35a83b3076a202c0ec856706de20345e985c9122a243448388db01de3abc5cc834105fa015c3c5878916b6203c518813f08de167472b8a07024e104422085ff0b99172603085c8901b23fc4a780610dcd202e09b83ab0526142435c8f650fb61ad440589f31226018463a86e68d6b0ca43448551071e2d6435a8373035e30246d3835c9017142435c8f6509d61f6e01286b907ca24444a5889f13a226a4030825100f61ea44784509934e0e2428446c786461b1a072cb6b144e039437f47278c1218043e941258e0e1dbc09281408e3f090440d46e7846e1722363c38714c51b1620e8603088a358434f40a787660ed41d5843700c2029c39a87650f7a1114223841d094e0bfc0ea8d20894f1c2c3ea84a6814f0eac21b85b30fd229143b485d104aa1b14053835c8c670474084801a85373ddc14d4629839603bc64c44f5851e01ea1f1ce430eae038c60a4251839603bc5cc8ba1028a08e4393412d93ce00944b2407980f204b448c41d184aa3182096c1d100f227f44e6806f025a08ec27589f703b21ba4398808912da27dc2b389fd04761ba40ec8e8100c227f411d8b990dd2076419a83ab065223e445884c517120be449b809f07162ffc78d8949163a2d540428250812f04640c7407980f2025c48a428b999a1e0a04bc07903a218cc485806f012e0914118828b00de0a3c1f1890709e90f8e33886e7199e275443581d907c513d61d983b50ce21b9c147891303b2159c1b78a910a4e145c27a8e5b0bfa217c42e8b490f1a203c05b8d9689eb1f3471c89a50dee01740718ba0812f01bc04b828b8516244a04bc06f0dce19c427a8907012d13d61478ccf0e3e21b432b8e30812f0a3c27a891303b2159c1b7809703aa19c437380ed0ace128c56c44f589ea228c2b38cf489eb244c21b86710dce0a3c0ec80ed0ace37cc2c3880908de167431084a31c71025e1d983b50ce21b9c147884f012e390c41d878314262a2442c8f211cb6180c3148bf30d8d0a2e1478c9c80f3074433886e700de0a3c09684f5114e26c44ec89c909d627cc0ec8cef193e159c4478a91076a0ecc2938517051601e411c822b1b2e1fb42518a928517159c33886e7051e1e0c5098a8910b2361c14585dd1e411c9e38689a50f4e303227ac1d10ce21b9c037828f025a08ec31984f51382267c44a89c701da159c67787a5111e34ec4198ba90e4d13d611d86710dce01bc14780610fb613d40ec829b111e38bc3d187a5092a011c7c680ec89eb01bc26284f48fb701bc26287da86df33b46368fa684a30dbc128803f1016123432e84ab10950dbe30c808507160c3c1628b9106de0bc40c581bb1711202e128803f1a1d1f6e030823b173219c4373828f09ea07642b38a910a2e202c3ed8be313b9202e206840b19fa26d23edc6e7047601840ec8b8905fe0ecc1da8bc5051e1f6c4558aa100f217f44d947db8ace33d464f472780f2297c65444f5914626b44ea84f513e917c60e580ef15da0fca161ceff126d07461618919058625b416189fd12a604b431989f70dd201bc0ec8321139a018435c8f5703a223e408d87db1aca24dc11385c985f22e220e8c5670dd201bc0ec80610e4e0eac1f98e050f46048c0e885f10b911c9e2b386e900de07641908061150e3a841aa81230be209544b981428c6713ac09642c38586253c0968915139201bc030866b0dce13ac4f981d90ace223c4b483ab150e048c0a18ba50e1a0be4405893314b62f6a29ac59d101a111a161c5350586240229ac2c312160b0c096891700de13ac29a88ff0b6619a437386330ace3a841d5888e8c67339c479881b0236209229ac63312250b0e29a89cb0a6a0b0c4b546338ce22a9a161c5350dce04b439382c3081625044738b1b064218cc49242c392a20b0c1138d65023623da161c32100de13ac161887311da25ea161c66b00de2d941c3808907620b0c64e8d3892f719ac03086e718ea23cc5c485c90ace0bdc17f8123111e050c1da87370e1e32a2393c6710e4e13ac55389ac8e4f01bc0e580610ce21b9c4a885f117121c9c17b82ff092a024c225844f08a2316c2758d3c8be3089c11b85f112691c9e0e580610dce17240918727028601244b9c97b0e7517261908a8706b20eac12a83f3145609aa29ac12d0a6a257c037896112b6220c64f84eb12cd14d637386710f9201bc0968535044e17244a289290642317c72f84eb070a) (q (ReplayFast.packedGroup 6 0x3c6c6d4837506e6057417485f5015607c4605807d1a8601c43f8407580de01d406c868f08ee273c138806f00ea03641d58169058d03661f483ab00de131406c89cf1236018406d827191f6062e07885311aea053e52a873681b7246c19183871b520dd41b98271029e209c07280db1271053e11185110ccd036e08b834f13fe089c3028a43053e1dd43b340d987d60c8c1d584c50316036c1c286df0dba10ac00a8b4506f6053c06c8a8711c203c42988a5902e110ae191816506f62d1411183b38cce142c26141658a1e2a8a06dc32306ea0dcc36f86dd0a1e06cc2fa816501af035c06d834f043a199a0c5c323075604dc0b483871b52062c1498c0b0856039441f418b86460e1c262819081cb045c6a4407580ea07640e581bb06460eac037813701ca0ecc0c58375085621a448f80d7102510ae19183b306ea06bc543418b87661a3c348869313f224e447d8edf013e15240428c490316035c08b882681cb01d40e58323075601bc1f2813705260b1c215838711f623845438355035e1b74072837a885704dc1d582c705260c8c262837506e606bc2638a8703222382163c3230d1e25bc47d8355070e30b462f834b0076085c41341918d1e3c6c6d486dd06e6130c5a282230ccd03962fa8da680eb06441d5807501e214c42598a230fca300416387e70fc2182433a80470246067c3d6885901ca02f41fc408b82461b7c2b08b3080eb11ec0c884ff08560fe43d2870f1baa213c3d38b870e1a287c3ba806f01160e1c03a866f0d1e1a7c30289fe885714b43048a96811723846be806111d501d6191835f075604dc1ba8373035e09c407287d300ea1e7c046808b07790396543895a80eb33b43e987cd0f6a1c6c513807505420a74302822901ca1bdc2158d1688f7064414983ab00de0f9409b847a89ff064414983ab00de0f9409b82f908f713fc191847706ea0dcc0d784c708f6087c7a38900898f15ac4b7447b968a1b7223bc68f123506460c8847b0f4a11dc16683f888f714c40788a5488ef064429880f108ee0fe43d28a1f0e1e2b5c5344477858e011c29880f108f6217c42c87070ea21f840a2817509aa02cc00f84770e2d11ee16380470a6203c453486a515ae1f9c3838751028a05d4059801f08f61c5a163c4c70c9e37820c8c3b306460eac0378191058e0b341fc87a70e1a1edc43480df16d6257c62f8c6906a906461d5888f0e6606440cf81a310d204dc09f87350fd22cc463b866d150e25aa430cadb10123222399c06f07561edc44783b306be22744308b3d10f621cc04f81050e6522766b18cf8911f037c434c3b31c05218659e8ce911051bee387884f143e1a843528bd11a5a19cc23a86fa8f6f0ecc46d891b1eba03443db484f8cea2aca41dca81168d20ce20885ca863b0c7413a8b2c8e271c4c20885cb17d2171a412c6911dd5206e0598300901b3b240428b1490170c5c6ed8a528fb71bdc4d2822f06711cc63428ef68e27146c69f433d867a1ada373c0fd06811b0e008800910851af60598f9b05ea299235ac52d060518a61f983f10386075417a80bd0dfa217c3c6862e8be30c846168a9e8b9b08ec1a045c9926a027c58a88308a8b31e463482eb864231e405282eb18ee2a1a284cb8301de2bba237c8db073a23f2220c2370b9d0ece1c3838511b90ec60308250853701746cc420f8966276c659412d9b32366a053c9f313d237944a64079846620f2037c0a700f201bc35c812d01120ec47b28025041e242c4a289c9138a08ec4308a4e841f1ae41d88f65004a083c48884eb0535083e1d88061041e0ecc374894d13e608ec1648b9905f233ea1d9c3b303b231d44a68c5d19e224c21d9c3b3113a1e8c3d28a89141e292464189f2876725345dc880d07ed083e35c83b11eca009433e83b309d6083a164c23b19422922107c061129627ac4e889a9062e08ec52487830f161e243c78b5b171e0d8c137826b05920bfc1f6820f1ce236640a143b38b021ae41d88f65004a04b427583b287ef3eb446f43b38d2e04dc4a589eb0c5208ec5d58cc90e610ec61d883b309d6271c5dc895f11d60c841d08b6487670ec422083b305370a6c48943b380c211bc63a83f70dd227cc1288931073e0ecc560868514f111be0b483a1023633a42a243f780c20fdc4708bb912cd0fde63a83f705f211bc4988bb911b911be1cf83b309b633a21fbca4b07ed110627583b0876b25a4128891e87670e7c61443b1826e0ecc1d884f087671ae47b5802513890ec62c086b91e5a009448889eb00c20ec44978251039623c45d587130742058a1d8c39f144a2b043428d1284a30be47808a4282c71a1434386b70c2a21d2096c12d098a058c2758c1b04a2242c4a289c9138e23ac11d86e90be10946096816309d6131460d8c7504a21ba4489894d13e623cc030830584760976077883c84a304b40b184eb098a306c63a825104ba11b446d856701de33dc5958dfa84bb131460d868904ba1ac43598ac10c1e2fb42f8890e84bb01841c683f317da1e9c2f88b8711ea05ec65c42518d12094424386b10d66183c29e8c3a84a320345874163825a1a2409b86b907ca0e241918dc502c625a4480895f12ce01840ec86e90dce274a0b1cc5f19d23c1463c82171ed104b635c812d1eca0094488894b07662712096c1370d720f94096832307121a2462f8ce91e0a) (ReplayFast.packedGroup 6 0x2b122b6c3a1125515ae11080151d69142e00389530a16001c48c85118eb62732285c00712d913fe26281370895133e30a854715c9112e36e86df09e2168450542e5896a133a166c017198902ee35885ed18e501c6341868f1309001e037800700e2029e4aa84c50c9101d612a813a800f01c4262800700ea026e76e80a7122501d603880750d1e1a2c346866f000e251c43f8941129a24f461d81d90dd6148c1d683af08d62a44350885310be216442e878f0f5a1f844078c3f0b3e0fe405d84b31646158c1bb870507521e145bd87450895023e13d8c0e80eb001c1d584b3011e0a3c76e80f713aa228c0d180750cee0eb4659831710161e0c3c58bb50fd2297428d852d15761b7c2b08b311ba627d409384370b72242469e81d51b5901d6003808f1dba25fc03a80f7051e12cc1d586df0ac2026c1f58dcf02463d1c17289ab053b06cc287857a8137001c0478edd075601d4259897f12261b7c194828f01ee068c45189ad114a27540378bb3113a14c459e88f3059a0b4414e893110960e2c04d8f1b0af50a765d985310a3603dc44e823309fe1c9c5a3871b0f161e2452e877919360a72047c00700e20eac4a681d90dd6148c2858677011d142e03a8071127a0ca4003894d07561b7c2b08d0312a2201c33687e908222cc227fc0f700de324401e81c303aa382a21cc0db1679029e05389c6807b08cc5688777168d001e03a83ab09fe03dc01e83eb000e197c347808919661e2c5ad8435827e10460918356881b245c5b589ca800f01d41d5803d07d613fc07b828f0dbe15842598dcf0246001c1d680bd961a0222003c3ab09fe00f436f8561051e03dc1f584b31b9e049c09b84c5005a068c133806f017a090c3f987eb0f1a287c5a38c351966001c26840bd875601d427f803d0dbe158414780f707d612cc6e781270246068c133857700de02f433b8cb3062e202c3c1878b17422ed46d687e914ba146c29684111ba613445b7843d087102f61d58089167a0ca47a380ad18062b8c055403d89fe00f43478089075a0ebc337868f011232cc50988590d3e1a84296878b14ba0c5c1478783199a1fa407b84b304ce2aec40585df0b8202f415cc495048502f66598a1310b2213c3c58a5d16b603dc66c830303aa02f457c402d851e10346ec840e800f0c641de802d000e1e72133cf8b18da32920d1c1a30855036e0cb82b880ff2dd46538ac2807b13fc07b8075075639bc36f86dd0ac215dc318862d09662ecc298807f007a236c4758aff11e901fe09b800f002e006409a883104be1fdc5618f470fe602243c68cb2807b0eac03a84ff1766144c36e81370c621b7c2bb8e6f01ee131425482671216225c06d81f100fe00f44e4848d0b9a08ec2fd89b284cf0eac03a86df0ac213fc1338c03115a0c545618de91869099e25483ab00ea13fc5d985130dba04dc31886df0aee158473780f7098a036c0f8807f007a15b42468baf0bf62d1c424878301121fa41948ac304ce245a01ec4350016003401e813504be061c7a3816689ff01d403883ab04e322042628e6f09fe197c3458c3b128a23fc4a8866d086e142c5618bcf0ac2048c13886e106ba237c30f82551aea1aec2eb450b886e19b451444ff8dbe15844a8866d09fe237c07885311bd610dc4a244ff82d2251456187eb0fde205c3ae84ff0bf62af44a744ff8dba254421b888101b639bc3168c3b11be01fc2a484ad091a23fc20c87ce80eb01c403a893b19661e2c52e893b01ee257c263cb7512d101d6038807508f724ec76e896688a303dc42f88590f1a1f8461a883b157510ae0cb819f1b9d01d6038807505aa24ec07b896b12be04ec4b4407581121a3c03883ab0dbe15846af8075032e067c49d80f70966373a03ac0890d1e0eac03789611106221459e80ad01b501c603780750cde01c44b7806f01b101c603a80710756131409b84f10d161a34337865f08a2062c6018a8702462d7421584b31bc1062e639888512be25ac6af847b15861584138818b11c109c6254854904e111ee21b8477819e25a2228c2c71201113e55f82371dde207a225c15904f63402215c65f06aa2a1c345868d026e10ac2258f5f002e097c0528134889712a42a482710aee169c63b813503120d340058015073a093a215c66f1cfa2f2a163c90b1c96245c29b891484e31b842d7863103e1090e2498dd281b71b7c36e857712c501d6038806f011219dc03a896f01b33cb44ff89cf0a6e280a03ac07101120ebc1d683ab026e01d437586df01b20c8454381b706aa04d45718e4081b31b7c2b086dd12c2259c44288831cde15dc318862d1202257c4b580ab18e6018421b8ac3015a11ac3f784a7012b1d74223407580e202241d783ad0756022403a8093826e1314278408f963e2a4203ac1370dbe1b7473785610aee01d41908a87026a0d5400a82ed04bd01d6259878511c201d448f839d110a18c43168307015631cc03e861914a101d6480888312b625844af896b00c22b0c12187f280e30eac0378075092a279434780d900e227540ec808f11da03c4430408f80e2275403789e50d1e226c228844f08960254049808f06460e1c6d480db1a56302c0aec0e519c1036e0ec8cdf10121c3c29186a50c0a2762038c06f13ca125424984c5096601c447680f10a623a4c3228dea80e31a3c36e8323070e064444d8323070e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12cc07b87830f161fa45228b5b14ba2b0c5e78e71028a11cc668812700ba2dbc2b98e35136d00f6347803c80e301c4092851100e50496038896c812736fc1f74073923201c6092807100e623ac25988f71cfa3ea447a8bcb019e139c33b8123017901ce04983211d4a13140398089000e19dc09b818b029e0be415083ef0f4a1e9c40b8c1f00c2272c55f89c885430be42598677054239844cf89c1112a272c4e485b3157e113c40a881f04ae0964533876f184a0c7c69242a180c232143e387e70fe6207c14d89fb083e1814220429b837612cc33684371586139c22385610272127c51185130b5d062e1ce8c5f19d217c412480f585d6097a039c3d5070e01ca038c8e1024a01c4003895b11062584442896703b21bac2918a3707e61914337864d0ce619d46db87a30f4a1eac5228a1f0e1e2b6c5e8880f187e1a9407a84751a06167c50c86ef0ac21f5436d86df0c3e2c0c4b580ad04ae218c2ec4071824a001c442895f00c2068c14d868d0d1631cc0c5802d0daa06ec038861907690a6e44286db0c5a18c40f8802d18e614ec31c85ae834725ac21b8d5f0ac211dc6e9403d8db61b7c3188b0303e200f20c8cc310889049609288da82bb0f541aa4125826e24040928387011219dc163414f926a24a44998d890a6d049662f8ce9185a17c408b8217102102be526869e807b00f429d8a1a80e70c84347898b1b520644141815c80e300b42548acb0c8500f636d862d059a00b62a48d0c800f02bc0b4806f000e00b450283e5029e0a6c039803d06be388201ec07300de00b4057829b12aa03c42598f650346053c2fd8007140a261c1c6893905420fa448d81cb00de00b44de89e5116600f403882d10a3a39fc09242a18396324448d4073805a01bc14d8955015e03c42598007140a1c241d586b30a26321c5da87e7062a0c5c3a8898714e201ca14dc0af00de00b41d5896f150e048c4e7872f13fd053e05780f100de12cc003802d140a1c241d586af0a26053c4aa87af176a25bc39b8315082229aa0a7c0af01e201bc01683ab12de2a1c091814f14d502be016806f11f60ef42fd84b3000e281438489bd13ca22cc1d584c507ce25547b280f7034610ac1c783a30d5a261c49c83ad19660c5c3c5878916b629743bc8b6708e610d41f583e9174236b409f80af024e0a841518275053510d6037802d130e32cc50987a7000e131409b8cc900de3e7448d442b8e121acc24385130a822ed476f8315062e30244c343e78742313c24385411dbe17bc4b783210cce30b426143bd896601bc003802d140a1c2435886af07420e3c2898955130e03dc05dc317176901ce0e580f102e101c607b806f005a26f44f288b3046601cc01e8b4717320b443c5805b16b610e2016c3ab00de131409b84ff051e03dc03887090c8e1b7c30f85610966099c215802d077a07646388127017611a404483ad19660c5c3c1878b0f122ed46d68ba10fd229743bc85130a421454271824315761acc572843d0bf60a8c1f3805b13850f9e3808d9915421eec68e85bb0ea502ee27f806f075601c438486df0ac20a3c07b83bd18e2049c0ec8137098a12cc016842b04ce191c4b080bb07ce02241d68cb3062e1e0c3c58789176a36b45d08ec50fd229743bc85130a4223842718abb15ca0e8c21e85fb0546247a05dc6b30a0e02ea1f3c4ff00de0eac03887090dbe158414780f7077a31c409381d90c8e0f9c04685970bda10d44708ec51f2e0c543f384cf0f1a0e347318b468b2f01bc38486df0ac20a3c07b81d90b0204dc26284b3005a099c35886af162e0e3c28985070aae247c3d78a231bd611ac39b88090fce05142cb878d087e18bc3ec84a487cf0d7c4b08137098a0eac38486df0ac212cc01680f7051e10ac13383e70bda10d44708ec5024a0c5448f838d099d10d67a5823e87cf0d7c4b087090d622c5c1c7891f024a23821dec4b300de0eac038870909fe03dc00384c5026e10d40dd83eb077a11a4044831707ce2ed2234c6df0c8e0ca458684cf035e06dc1c689ab026a00545a24435826e131427f806f075601c438486df0ac212cc01680f7051e10ac1338dcf0246049c1de8b0d01120eb465983170f061e2c3c48bb51b5a2e843f48a5d0ef2144c2718243157611cc3598ae5087a17ec15184350c2e24c221ac6470bda39bc62142a3866a0f9414983a502d202bc21a82a1054609d41208dfc886b02cc17c8a64877b0eac038864712ce39bc234412581ee0ef459e87990f2e01b431787410f161d3c71b40db848227ca038c4ff01ee001c262813701b6197c3478071196625b43c58b5b14ba288c289812503760fac069412581ee0eac21a40db824a0c5427f80f7000e131409b8c3512da1e2c1948a5d01b606ec1f58a2307cf144c06940db896613fc0928315186a1e2c5ad800701ee04fc4b6832b065a211400e8329130a0eb406d8a5d0f0626e44f088af051e246467c8a010e02366468e85bb14cd049627f80f70756001c4b6871b07ce1b7c2b08a01139a24645618061024a1fca38dc4ff01ee0eac00384b312da0a3c36f85610822373a38bc5bf0ccd142e30a855315c913fe27f850a8d231b7c348835c899f1b743598507090e1ac42f682cc88d318b42678c72859b11a416640bb890e02ea27fc3ab00de1c2427f469195c6192612f85f5802a08841d945c18742) (ReplayFast.packedGroup 6 0x2374560861719721abc4718513062e28ba09ec541147902ce016806f0e1204f410681a300661a5c0448f25026e1314659878b14ba103c3c187e9051e0ae47c58a130f4e2d6c3c7831701ee001c0e181d913be352c61383ef016612cc093812908e639d417a82f711f9070e09b84c519661e2c52e840f16b61e0c3c780f7000e24c44898cf91f36070c0ea420d871e0f5419484ce83e327cc4e38de5122507961ea84688347068c01988db11d6379447a41d5862e07541b1836504e60ddc3a287f917d6385c5da41a3805a01bc56283a30066001c0d187830f161e2452e8a310f52022418b87e90f1e152c57285fb158a0e8c2c080f7051e1a5c5d784b31446174c23982b903aa299c1b183650bd213e466e41d58cfe1a042b241a3975e2d1a09ec8e100de00cc016870907ca04f40d185530a82049463941a387ca001c016806f0e1200cc09e80f7051e1acc11f83a30112062c65987830f16284c3f48b5b14ba1e9c15c896703b2352c4ef83ef09662aec0948da3123e25a420f86bc827b0cd42a58ae50f52142c307813d197a07942ba8e6f1e2a0bbc1ef418b862e255a09ec54b15ca1ea4285860f197a15d453a8f14812709cc16d4033827a00cc049894d03b2237c037802d0e12142c1fb818b0a8230ec3168d450dba0f742bd418b91fe001c17c83ef0f4a205c57285fb129e13044a8413d806624ea092c62d1a8a3aac36e4093806600b446f854b15ca2204285860f187615d478a86310c6e07c42d740338066024c0038c75005a236c47a88eb00c209446728c7e8137183c6204093805a024c19083a100de1c2462786b1090e150430782cc812700b403787090ad901c60d583de806700b403785c110e6001c262813711b623ac03088e111ee39f447a860b19ca094417c8092805b01c40168ae712a500b60388125005a131404d803281170224039c3d50d1e0ca4123403d8af21b7a019c007129a07643758a3707e619bc33b87ab0112203c1ea8b1f1a0500b60928071098a00cc147802d0f461e943f48a0f186a32cc18a80890d1e0f540458690805b062c01980f7005a23ac4e5890b00e6068c48589cb096603dc3f58737007a050409181390f161e2452e8a31190e1a6c70489c8827330d451c8138807b070c44b84b301ee0a3c2c0806f027a01545988561007a1e2c3c48a5d14622d9c643847319a21a6c2b98e0919c61ffa01ecc3519660c5401e808880e727044cf80f7000e0fbc03987370347283c2e689c880e70bdc17f828f01ee099c2598145027e289c13281291b321bf418c85bb176a1a6427b402d831600cc14780f704ce12cc151802d1bca01cc1f6809313f504e62628c3519660c54044868f0d21024e0ea8061086e04e42488d93057101ce03080f7051e001c1f78cb116d63e6c5d082f7041a08e439a873716b6194432a831706361bdc3f48a1f0f5e02243b982b908e6146c34d868f07aa09f43e686dd0c3e17aa016c4b301ee0a3c486891711b621e421b8073037600b42b08deb0d362b3c48a402d90f2236c0168d4514ee32ec50d8acd1cdd01ce14780f704ce1604003806f07de01cc5a38cb3044e022434783d5175e1b7431a830e8067160400388df1102251c43f894511fe25441388061096610dc33683db07aa2b340f880ad095a00cc09c83ef01261e8c3d382590fd21f042738129034504e621b80610b0201bc0e182a1143e04e412c826d0eca1db43f487c3053504e633684370966068c38087bd100a1fa456184e70ae604e466842a18ece1efc1368259034500ce056866d128a10dc25988ff1282251c262813705e20bdc17c891d00fa2f7406480690066003400e8291057e17ec4a78a290fea1ce4273418b898a0a8414784b303161e8c3d287e9141e30d4659831501121a3c1ea82478dbe2f64348418b976614b428d828f01ee099c2c0800707e60fc40e181d50316267c4e0890b05ee309455084511cb627220c5c28f0546062c2488493057224343f780610129062e00383f303aa070c1f88bb30a5a146c14780f704ce12cc314818b141e287c3678ac7168e30d43718421041a1bb46cb875f05ee091a151c7df120d062e39b800707e607540e183f1176614b428d828f01ee099c259806f0c52062c03082f7028230945508127182a114433987570f161a7c52e85df16ce108427b418b8fd6208c5d9851b051e03dc1338917060210dc56182cf059615cc2ec87ff08a2062a150c8ff12a212cc4a28061128e160403782a1086e19b43d187a50f4e1fa450f870f0e1a1f0456184e7109e0a6c222812916d615cc26586fb10010a864a2806110fe251c2c0800700de0fcc1f88d3b03860bdc3808805086e068c3de87bf0fd21c3c561884f0ae5068e22284470836129a0c5c84f0c9a16cc2dc86a10d6a1a7a092c07108f601bc2c08d5f024a070c49d895b11062584470895f12d603dc259843703161e0c3c587e914ba2b0c5e78abb08e633442b9812708422dbc3ff87fd134a1f443398a66831703dc4428c3519660c54044803d0ac2374c3f5814f943e131a092cd5f0b02001c037893b12b6220c470895f12d603dc09283ef0f461e943d387e9141e287c367870d158630d4668883b19a61ffc2b9412581ee2584441858100de0494039c7830f1601cc3f48b5b19a62b0a092c885186a32cc18a8089007a068c4804073886e)) (q (ReplayFast.packedGroup 6 0x266475d86770a6e25621dac4ef132a13b44c9898d0a46265c4cc8abd083e12cc6f1438786460e141a58349156e19ea19dc6730bfa1a7218fca1f0e1e305a175c56709d10b1e29e8f60816b181405a42a3862e1bca0f0c1d307f106be4b88999132e24fc18b8ceb0f1228c457285fb1c12241203dc28f0e061a0c03d41a180c220f207ac32101ea31e20c3c06f13e2001c46c41818c0a19dc351885f0ea21dec6228a3f04e60bcc14f41778c1e37ba0b3cdd51205037608380dc805b07640cb8143034200b201fc605169500de08d832105d60d3401f84df097e00dc10b84ed153d00de08d8321069a0bac01f84df097e0d2c1ce824f006e12f41c384eb09da06040c381af15d2059a01fc11b06420d3401f834b073a0e1c75282eb090a10cc22d82a302ee093c1638015053206a409a83db03c10bae26b82ea85fb0c847528ce085d7336c1ce854f0a7e0c8408d82eb05eb002c00a824f06990bae19082eb0d16199c2de82f5001213b413042f586423a9420b42eb801e00641278d6485b71a84352867713010b460d481348303060425f82b706422a7c168820303522b22168c09d04bd0606190811b06960d341ce81811f42093a167c57b0a1a119c38b42c79d4a2aac1ac821708b10a8e1908187031e2d741ce8359042e093a150c719049d0a6610b821b06a907de0fb8f5b00b10a1e190835484e308ec1374197832e3caa132c497050e18aa105c015044605941bd40d1800e008c03189110d061ae430b8ae5142e3adc2a68cbb0c5a3514755864680c72464068808900c623fc132891300460a4c48686eb10ee241c0ec827101e6038c10583ad075e242c18b828f0cee245c21b8915053216cc251805d1cf214d422384e114ce1ef2031c90112320344044867710ee2434031802305260a8427588db122631d4375852b17622a4442f885d0ad21eb440782971b82167c1d6877e854305a4190846f16c9034603180231202245406888ff051e0f5434786df0dba242c2b0861f0c62245c21b85b30ba220a43e284e909c6048c2588f47146a088412f40d186520a4c1c28349151a034214dc7f310562aba14cc1d90dfa0c0437b83f9046203b43d240dd87160cc406e427d8a7e3bb2138c27104170c5c33b83f30f461e943c78a0f0e1e0d8c1b28a53145a2b7434f820b0bc2033427c80f310ad09c61d783ad062e2be440d8ba080af108c02b8190845f1ed4216402380c6240411783e511b6072c011891904e223fc0778baf06821e0c3c58789148a2d6c51888ff122a2ebc46d80ef0d0636e448585fb0d6204fc48b8a21074a048c3b48329174d09c63418879026e09b613082678642005454f82170442359426c8dcc84c30c847b48d65049e002c79e8a9e80471ae4031822f11b623f443b8907121a245c48a85b304c223fc011846c84c323f4302822f11b6072c031890109d6244c375852b03fe16343528a8701be217c0918eda80c7001c488402381de072c375852b004638640318a8e84a32b7452f8a52845f001c480822f0d0608341308089122223fc2a883170d5e17ec48a8baf06721e245188db8845f08bc47e41ff87560f541f980890f4a19dc0ff422f92021ae448c890d120e21dc48a8605045e23fc1288265800e13ac488422f922a181400389110642046c5b2834d09d6089c48986eb1d4e216440c8db880c70764117806284a3244c011c265004508be3048601062e19dc37582fd05ea0a641d48a2d15221e0c50985170f1e1e9c0c98aa0833f1f3433a890280c7182430086eb03b20a3c17e82f505320ea403187830f16284c3f48b5b101e1e9c2ce859907e6145c59e87d1033e1f5c2748143087e1292031c6eb03b20ce472186510f9a145c54840238dd6076403180231b81018e37581d9051e0bf417a822f00c61e0c50987e90f4e21641f9869f1c3e2cf43278e4c845f1bac0ec828f0ca2195c34f885310be1fa43d683f31c3e393459e4063851e0cec19c80f301c608bc6cc8d970dda15a4388806304a21a7a031c85310be21743f48707101e13a40a1859d087e018a132c3170cee1bac34f8b4910a6217c17e82f50f1e1eb43c6819314a628b438280f301c63eea130cc4f0aa22442128c6751baa1a7c35286510a4e0942011c7a5152e2d240118a0f0a4e145c328867304a31f3419d80e30fb5091e302823984822e2a107ca5100fa02aa104c1171ad907562b08d448387148428a84cb106503660c680bf0311029e31a86da800f001c03781c3014e0364501864d139e246c4ff843700c2107c22287bd0f8e1efc5228c85102e09843b441c380de001c4b7414f841209b412c8d98827302ac5818e828117095c394402d952a0fca003c4b3029e00b4037800701e204dc045870903ca022409c89cb121627244a283d315d602ea09cc0f1027235d439b8a0f143e32cc5ba894e827323fc10789148117053c262808b123227343b58952811700b4259814f000e03c40e58de10346048c3f3878d0e0e1034336808b1aea04e44a241a381e239b2045c4b3098a23fc48c85310f5e02ec3f5808a829f00b4037800702d2131409b84b30066048c6f08cb50e12112c30583dd073e31dc09a80b394763592019c321150e0d641ed825f002a003410b81211ac900b600380f11202257c6ba814f0e6d001e019802d034602cc63a800701ee01bc38488db1f36) (ReplayFast.packedGroup 6 0x12cc5e886450cee1fac039898288570c844cc800711aa01bc50184b31c2623dc29289cb073e24d41c484c513f6107c26687e31462245c11b85cb0b6210ac51d8fbe885705a429283a7099a1a0c6e687e30986141451886af0bf6173a208c32106920d2c0a38c6a8793074c0378a0309da23541e489cb00c2307c3d383f8812f020c04b440d8dd6148c6ab43c981a223521a9c1cd04b90c760718ab4859312cc57f424d8a1e2e4a0b1c28f062e19f4533414d881a2afa073c40707fe07d41e040c385921b443298c58808313b44f589110082252c06189f113da053427789e902c627bc3318865102e039c4b2814b029236820b1c395080e052c6748964829b0c3449789110082252c06189f10b6605341ca89ef0ce2362c3728410829b0c441848aad03ce028459b89648187030c4b240e7880e36141ca892f157e27ba061c3cb150e3cd40a48f58808301044f8896507963cd42778ca31832079c5f78f5a8083259448889c5085613bc4f689e9086e159c061861f00822da41cc830d079207d4203404193da18844f485670b662714488823b051e227c4d489d1125e01040a68383073625f4478867d062e022c07c80e71f721abc343868510ea11ac0b1831d04ea095c392879282c728646b7851902aa1d64280414d82c61aca061c5b3051e060c16485fb0cfa12744be4041866a093449789e90ace27144f68437051e244444f89d10c3e18841e4809903ea0c44203840517ea0e0c356839b0d5610c44be864311e2155c06180c109e6022c06f80e7029a01040918353025e338417582071d8637da045c317086e16cc11d828f067e06d43c1827501150f2621683c906120f1c32186ad07fd0f26556813107923922216c47f095d10ae4f7842b125e10443728e7b0cc510ae4f7830d085607b46ca442b91e2102c208c4ef13d1103e6c1840d8c0a3b9a205c66310ca1c3c5c143e1897612e46b78ec319950b3e3b48a4717150b2666386d0854f0e6456041b584820fa419f841d08461e0c6b78ece834b1a2c74f86dc82af187c708409185f204ec00382a30f1228c45c78783148a284c1208317051e16cc1b685cb009609c46aa8d1f04d211d4205805b04b2095c6ce84290f621ecc3da87b90c561744249870b012236642b783af02ae069209dc061059104d632e86870d0a137c4d0800f086501fe71d8a1d0caa2e12006c66509622f041ac400b931a0a9c4cb8999120a003475d843712b235946358123001613ac44c899280172634153899900fe25640068d6518d633a41908ebb132e2654278800b05323a841aa825f0ac2159c17686e11339002e4ca807f131a25641908ebb132e06d409a800b002a28ec25f806918ce0e7c15782b5070a0b3c100899b07c20f6c4ce86e502750f8644680ab07c203242558d450c7230e434686da87ef15a40a884e914fa0692153c99713322414445898f131224fc11d82a7118637944c9895909d6265409683f70cae0ce21fbc23b00c20f9c12b8259025a397421b828f0b6626bc1fb85d1081a205440e87e904221f0c5e385e51d861112206c43704760a3c2d98e091dc2172c2ee86f71d861bf45e38bbf1c650fde14788231052205c3e187c51dc238cc6cc84e687cf1da45db826a854f10dc11d828f1116263c4c484ed09de264c4ca84b3083e033c5f8875509c61efc7a941d78c260a9a096c5b300c210dc14787830f161e243f48a450f8628c462685d11c66111c5c58ee104ae09642ee84a10259068658181390dbe06cc1ba4183851e16cc7608e08801b00344c6416d98562dd2006c9970306037c0068993083e2dd43f387e30f1a28c41f3893f120a08ec608400d89da230c48280610306265400680df1116263c4c483f7127e08ec0d08341038a07340eb878b0f1223945ad8b8f1462041c0a0827104d620e416582070dfa36643b1816d1dc10fde4ac890509da230c0c1899501be0c8408d8c7911ca266412a8b6d07db1aec3b4418389de13ac4c9899701be060c1fb834307da25621fbc18312b2317c1908544830713ac4c988c3132e060c49f43ed98f201d44cc43eb886e018411d828f0b6620f41a087830f161e245228b5b0f862e3c2e88141088a111c094841d0172353425341839bca2412089c7fb067d00360898995132e00340c1893e87d32b4c19f418389de230c482898d1bca13ac4c9400d801a01fc07a895882271604089811d07cd044e4cb893f0306044c085899311ca14944828999131a08ec0d7c4b30ea9060e1f4899b127e265c2c080df07da05a408c818307d6278c2a08b0b047e06ba1f6c8e5127e037c46181cd0341060e08c807b0d62060c35743e981be0fa44c9811d0232044c49f88e5118607344cb81a1920a263411d81a087d713d44ce43e9932e0fa449f80df120a08ec2598b090fce1e3449f80df06810fa6262858107cf01fc27843bd864a2bd21c3c1cd190104ee09d8b8315c236ba09dc56710a62a2433183ab1d42266203fc07f09da264a03fc997131a01fc277898d132a04ec4cd89990a4612cc3aa82271aca256209dc959096626344ca83131aca239411385250eaa266203fc99701be0434081811111ca20e4277899516e61f743f18a450eba28c41c3899b15e6248c20f888b1312266475d85b302762af421b807f0bfe181c2e88b2f076b0b5c1d44387876a1814491838712e2))) (q (q (ReplayFast.packedGroup 6 0x225c01f88810122018411d8803173234bc41740438026221427686c3009a07bc02888911136010c027827d11020d6418b865f112e0a9c01f887d10f222a45d7812d0de5013644280a301420264458804d111a09f4440830b06020cc4556805100260024027801109d60d6c00d83cb0dca22d2180c051009e0d6c1e588b50dca0c02198c0130d86225c43c832f9bca22a2185c1ef11620134446827d11020a3c33b888500a2004c004804f00220d6c1e588b50616211c21d88a509de1b0c07b8897007e109c454430b911a2214027805106b60f2c45a83ab03de0c5c14786771122226c0098009002213ac00d840b1622159c436886510d61e5438787c506ca1a7c35084f908f234cc2748897086e22b2180c4ef114909f6442800905ba3a92033c5dd0ba1013604c80a30142004c02686c3000e2ab445880670dd609b627588a484bb095c6b741ff87560d92033c0130012004403788270132028c050804d0d86001c55688b103de19dc44280511122226c021804f153e0d6c275831506420eac00d8881052e076403187a30f4a07fc3c78a0f0e1e0d8c1f185e11205013645881ef110a01440098009009e00445a7888106b60eac277801b0dd6019c026885e80cf028c050809902fa13b4556404d809a013c3d6878d07e6019c52941ef910a028c050809900a2004c004804f00221e1c1948f47116a0d741df806f107101ce34786dd0dbe01cc5a2837306e20cc40b24073802a0cbc0b28374807f00fc4fa84ef007e27d413688d5139601cc4a889171bca27ea0d0c68314dd02c6058844683270e64774417d8a462b7208ac3af075a363c56e40b7880e100418583c080fb1a241c186b2807f272c039895113f6245c11d817d13060c5c01f88f706721e2c52e8b5b1c1a282446a84ed13d900fe03e8999007e28041cd819307920454359403f807e27b4039895102fa260c18b89fb122e08ec03e8999115a19dc29183391426216456e86a30dca181450181a1126900fe03e8999016e00fc50040b7873615442088a9a807f272c039895113f6245c11d817d13060c5c19c8a1310b21e24518878b16b619dc03e8999007e24d41868397016e070e0f68406816f01cc4a8867713f6245c11d831706721e2c5ad87891462284c42c803f126a2e3c407878315120a3c4ee89b511562354030827104d60b2c0e18a030dca2fec6548567016d070e03e8999115a0686647896a807f27ec48b807312a208ec4ee89b5115618146aa803f1c3a34143518591083a145c3e984ed18de23520bec8ad00fa26640be812f870206040f78bfd078204ba0c0c4010302101a0c9c6151da5060618883c082fb01f44cc88f702fa0e0c1bf8a01126a27ec302852b00e6254448b823b172e2d4c52b417d82fa01f44cc88ad15520f0c20081a917c225aa0bec07d13323a1c4b541158d62150408a416784ee0a7a06ec31706cd01f64fd80dd13da245c4e5807d11ee074c039895104760604092c06104b9037603e88f700e6254407e89fb122e12cc57f89ca818f1fb422a407d80e6031c4f6807d130625444ee88ab13f6245c4e5841f04761e6c516878b0f1229745188c4b01fe13240e184cc818f13b448b80c7126a0be40398951139601f44c188d5027627ea063c07312a201bc48b89cb00fa260c18b816913ba26d44558ecb140213b446a8061011e3c7c19c408f862e07645d080e301e61bac33b87830f16284c3c78b5b0f4e21640a187ed0326335456e87051b32149c28b8741011e1f4203ec17d09da16040378a0302fa245c039895113ae280437583e513ba26d445588d500fa24d456f87a5141e1c3c52b83e30ca2059a03ec68f115a0a4c04f838b01ba01f4418811904fa031c0928f22818f04641c5868f0a9e1864217818f1142123406381a082fb245c4f689cb02fa08fc50086eb00e625444ee89b51156221c4fd417d886a0e2c0be858100de280c34783011402157c4f6843100de280c206868f062a0dec4b58da702b9103649a807312a210344fd443580de280c21a896a887316042bd44358d1e10ce1ea88c688630f544b54301871e15042a981150d61084e18083e30df901f649a838b115a020c03e80850b922c0c109442d82220d3a215c32312b910466f383c98d0e1a14791412f86120ffa08ac60f1e4501ce039896a81c3208416d40d58642005409786c880e701cc07089ed01aa2664003841111a90356070832100e60d241a5803b082204540b4812101aa31aa08ac07306420d2c1a488ad11ee356414c8b1303de2cda070c32100e60d241a5803b151a0454366883080e701cc4fa80e104db13ac4f640e180e627d427788d501c2001c47b83931331038603989f509de2354003899906fa0e541c88983140224d433b853104d901ce07089ed00e60df41c983950722260c47b8a01126a19dc292826d93f623a44e540e1915a03841cf8395133201bc501868309da09b2070ca01122e0f244cc837d07260e444c188f7126a03840c0c4ed11a903860e6852b0cee27744da88ab139627ec3028237081e1a8c32985b70b6a214c42c8181103203842e78ec30ac6055439543c9922e280403786eb140600dc47b81d309da23541e489cb05f2018449a838513062ec442f87ad0e0e2dfc65b814280e726640378a0313ba26d445584c508562804375852313f6245c4e5841f17be) (ReplayFast.packedGroup 6 0x27a44b3826704c104f61d08ea8822700fc4fb8023129a05dc4f9891303e2144c09e84ed13d2044c4e384b3126208dc3aa420d8bf6089c358865f069105de27881f1004625344fb839502ee29e20f8c023129a27dc1ca838c837f0e541a489bf00760a8209ec023129a27dc1ca813d189e1a1c3428de71e6d04f6011894d13ee0e542a9854102ee3cda012c02503ce0262089ce99072a185c1868b3b0d621a1c2ab8c05084a2fd203dc24b085900f6055803d00c501ce1d781bf07e5009619783ff078e0f32011c02313d227dc147807307ca009403d89f9022604f4479891313e603f4147802513f208ec373878b0f12297451889c7083e173c2e585fb0ca6134c572413d92620e8c5b08b0b027a1ac2089c02313d201cc4fb83e500f627cc120828f004a27e40f8811312cd07c6120828f0f06259c4e384b3083e2ca4108803e82271b9c51688f3041a0222039c02313d227dc4ca811313f21c0c15389f31262271c20f824100e6144c03e8b0b15ca02241cd85fb062e23cc5a680fd1465044e4f48995022607c4468411393e60cdc03e8089062e271c1c68399073624c4479824101fa044a1c6c6b70d661a1c34286151e6d0cde4e389f30a2601cc4988399070e0224259841f099a1f740b1808b8b6600fa039c4b30482271c3aa803e804727dc01189f3122601bc4ca808b14f201f40448317007e0db42fd86b7073623cc27689c700e62342045c9c700de26543428b0711e613b4468803f00e703bc4f98913114627541f5402393ee27e438184ed11a201cc04480231a5e23cc0778337132a022c06843378732064c53c8b0a811731d44f989c700c20cda011c9f913ee13b4468870300e60224498808b132a008c17c89c7027627ca045c08b071a1b7a045c56111a231f447980ef062e228c4ea89f30de61e2451889c712263554045803e871b0f2c4b3407393f2275c1c683b7078a0e0c03943b7876e26521c6c38d162e2c2c3098a78876f27e427688d101a2275c47980ef1f6a24c44e389f305f2324c0308789171e09c2061c67d076e189c061405d80ba2e7a20ac321150e0d54091825502861cd4209c7e9148a351a208c3bf1d0e100416f81a9018a018a1c3c00901ce079c18e41b1802a0a0c04f81b0816f159c1c34009801202da206c00917a904be004812e830300240c041f7801207da205c0090df1039e00480e684c300241304139801204e2107c009041d0c3e004830e855b002415643cd80123d6a1e4c0091ed10f060048cbe8703002434a437b801217da1b3c00919590d760048ca2868700245fe433380122eb2198c00919c10cbe0048b36863b002439f43078012104a180c00908c50bf6004846485cb002420a427d80121162136c009162507be0048aca825b0024566411f80122c0a055c00915f5028e004830681330024554408f80122a7203cc0090781018e00480aa805b0e6c2a88b071a221ada00dc0ef1b9500460048007108e00444228415082e1194037882701a2006c41a8099107e28d44ba807914f207643fb8061066e20b200dc00900de209c20b84150022211416e8dcc8023004400388470dd613ac00d40118d2e01bc4138063107e00240378827000e211c00888350d2e116423182fd006e2e34275882f0036156c5d882ad10be037c3838e730fed00460048697000e211c20a841708b2118c232806f104e018c275801b0fee076403080110a260ab406f8ba1107e0c5c0514011800e211c275801b0dd61fdc34b806f104e018c3f887a1081200b4507870f002220b2016c11f01de01840ec86eb0f4a1cdc4048d3b1b820a5c56f802d0b320bdc109808f1c3d047e3758b9b1ce5028e51a8c1c8023396c18e8e5316421a843528339002219d41188f0c81430e24466407980121a0c20a841700f22ce441c8007108e0ab46e68343161501e600481370d2e105420b88351b9a0ccc0508839000e03444238099055a13ac08f87f7003634bc03081d900f2200a050cae50d063cca04cc00908ca037c0778f450559014631883cd0dc1013e29880fd009e0cfc3c58a1314ba216456b86a2809f194432b8790809b0f1434786dc80870c8c1be89428027146c172401181e636aa004c8850026002400880990602013405081ef0cfa026413e8881062e010c442805100260024027801109d6006c1ad83ab162221b43c68051009e0d6432f82a711521bcc43e40a180a222140278043013209f444081ef062e004c0088009108e0d6432f867d009a0284438804f00a20d6c1d5828f0026002400884ef0036225c2b38ec5162220bc5828dd6814322140278051008609f444081ef00260044004884706b60eac1ac865f0cfa0a3c659878315121b2c2b3826d114902660098009002220e403780130012004441388850146028404c832f114a04b42758aac865f0024009801110722214027805106b60eac0f7804d0d060024009801105fa220418b804310f200fc454836d149217ec61b8a130d62200c3d383a319ee20ba021c1ef110a01440098009009e00440218847169e21e401f8881112e22a4185c4b3083e08ec2d98b2918c90c0641383cb1e6909b600980110012211c27782fd0d86225c43c832f110104b60288013009e13bc3618007111a0f2c1ad404384da004c44284ed0d8601340f780090022010c41c86e9104e1c0c17e88791152)) (q (ReplayFast.packedGroup 6 0x227c4d4894b007e19a448889c513d616cc0c0897d0cfa06a41c88395072624bc4f788f1046e362c6c18605081e205440f8a310a3e14cc522877b188a10dc3b485d104b21b0431086bf008211cc4678151025206f439041a983520ffc20383ab008225940f3c26d18a207ea0d4c94b013206a41978964835307bc0d48a8712c906064a5837d167e0c8c0978181069600ec275830d013228ec0f3812089d70df47438964882f1e3414d43c5882e0f141e68041075610141ae8964878b31441e244d786ba306220bc3c5014a014474283fb8d1a10e21e2c3fb0d1a1a2c43a83b7082e0f14497830d09ae190c0fd86d50809105e1fd868d09c20f1449743fb9d0a0fec36f83cb12c90fee1f6809900c607ec60c8964878b0f144f7868307f618d430a860f0db60fac43a43c593d62714488803f157e181440a83c5148a252c3b482551a3225921fdc6830d622b941c6843d10ea18b46a286dd082e0fec32143c5846e2e2c40f878d078a2d444be43c58d1e0f1436e861f086e060a273c67714c1135e055830d09ae1012270c6190c2221d226bc30d03d2018c318805107d610945ee86430c3221d2115c6e1025a1b6c6a28be50d1a21d2066c2e700c500a6014822b094e178406e83630336033437a407986fe00241ff81fb00f1134e4c984119daa1044580408f813e0e2c1918d51011e20340728846811f1a4c0b0808e899f10f443a44cb872607cc19744c989923c244e744c9846613144ff89cf00c2132417c813b130e306c5cc88fa8993273c03087030466267458382a506a623ea263c3931859130e3418b38896309641d442438dee10520cfc243033d084e1218212822b090c08a40c78486031a1f0c24307c1115e1218456829f090c0a744af84861c4a256c2430e4d12a61218a18894f090c428445f8486117a076c24301d912961218ec68937090c76144978486385224ac2431add124e1218d9a8923090c6bb447b848635ca23cc2431b3111de1218bde83bf090c0ef447384862a82181c243060511be1218cae88db090c3e9446984861c021bbc24306ed1196121870488c7090c385442784861f3220ac2430df90ae61218b6e851b090c59e4199848628fa0bcc39518bd011e023819902f1045e674884d05190096012832e820b002c086829d022e04140868007108609241ce8c5f0543001c45f429d9176001c4914243807e19b44ec85b3053a20a43e282b9054227420dac24303690fde3368414842319b410842678cda109a0e0c1c107ed030e33680c284b713b413340498092096a14dc66d05351166336849a85d719ac17541f7813a07da101c581040511562c0855a88a316042ab444f8b021552225c581095d08062c08200888316042be443f8b021562011c5af004507ee0fd802283d307a4011443d8a72008a21ac5ab004507e60fc80228867169c01144318b4a008a216c5ad004510ae2568022884b16a401144178b46008a1f6c57700450fae2ba8022876f12a4011438d8a8e008a1c3c54b00450cde2d080228617150c01142c989de008a152c4eb004507ce0f98022848700fc15289d1121a125424b849309220a3c12187f30fde1e343ae877d1382111c2eb829d04c6195419c42a5851e0a8627688cb1382243424a84930922018422387bd0fd2291414e865309c50a7624984970ba109764fe8985149224620e1c2410c0a01fa06dc23b00fd036625085270b3d025624386b30c263cfa02cc37f070d008e01f8967012a253402c89c713e6244c4ea88a309da234403080db004625fc06c88f301de0faa011c913012a253411d828f0b66008c4ea88a30cee0c5c516836d0f061e2430185fd14ce2e3c518826b1dc2097206dc9c7122601844f98095129a08ec14785b30046275445189f90ce201bc4ca843707ce323406d8257083a108c4bf8317145a0db43c185fd1ade08420c4c11d0c19036e12a8ed512cd03661ea868f0652036c77d829d0dbd01660c480d911e627a406d8095129a0a3c0e18059054225fc1c5868f0866259a150c03f012a253448989c7061627ca0e1c8f301b60a4c1868d710385062606d829301b227a44688007132a35c4479840d12cd036615089e901fa244c4e382c913e500f6346803c811f0364047818881b7036c150c0951299098612f835483eb0e4c5b241f186f60ffc0fa80aa82ef0ca40ae40db9262259c06d8023051e00fc4f98913157e271c3028815143a0db432b8210828b03f42988bb4817b107c4204095807e244c04a88d10046271c336843709da27a44b389f3019e14dc5e786710cee048c05e89f8812b025479c41138cde19dc044837d167e0f1421583ff0dba08641528b44814f14c44744095922600fc4e3843713e619b409b80230d2e259c0308321022605dc4ca806f13f200dc1008c75082a0eac09683d5014e0e9c1788095069a037c63c814504aa0fb204ac13718d60ad4125812300d2050c064873b093e02520bbc113064210dc33685b300460df41c88089126219dc3028237157e05341678c8d102a144c12a84190fd2003463c84de82270c84546834b06922a7c10b8632814f307c6e340238226265403789f70e0627e4011894d13e63bc44898931046e05dc46884ed007e27a44e3866d086e12cc3aa80cf1ba6144c2b080a715c905de089899500de27dc3818023129a3bc44fc8137000e) (q (ReplayFast.packedGroup 6 0x22ea1b9c36b125e24dc45d88fd0592148c49484b312663dd426687dd0fc629143ae803f086e1da43aa826384c6304a1b8c8fd007e24cc2fd8e09103e1e341b88cb907a624821b8cbed0dce0d0449780ef06d713b445d42778c4209dc396879516590d8e7518b0c867f0f2c56a83fb0dc10c7e0fb8404863b09041f44309883e0fa2177c43508090b963028eb885bf3e5c07e8afc84731da441487c51046205c415878d086e16cc120831704723b8419f86070bfe163c23686ff04ea0852167cae318d10ac61cf8efe80eb27fc27689f1139e01d41138c6b024600fc79682b080eb0c841a680df028e0d6403a803e858b187c31242c18dd6356c0be42bd883a181c4bc42b1886e2f3c75982958b663152142c50308710a0e298831e850311d4238844284e312fc172411f8db61b7c096811f05de01c2080c68f071604046d4811f07ae0f640f58c528457116c1db8023037215fa0fdc1f90809017e02f82ff04e107be1868e2d05760b9c1ff41ed92762d5c470419f80fe17f450788170e1e0ce47118dbb033d078e11d807f0bfa0a3c21b83e703ab161c12b84a883970dcc1bc83c31685025638180950d6106ae0d581cb054a061a0e5c1ab059106ce55b8cc31866209a0d5c1d903a623646bc88fa82df06ac0b787030d5e1ac42a8839b133a29fc0c341ab8c1e06aa0b7c703189e0e84787816e8357246c0b78703189e2554617893909921acc46c839b14fd05be2a08faa82cf0c2c35741658dbe01c4011415787960b7c1768c1908661b820aaca2b16f900ce1be8410801b09dc132400992ca06044c9806f13e200cc4e289eb007e16cc1648009125e244411b8321001a27bc30286eb1b160b3c33b825502ba25f2006c3210302264c03789f10066271401f866d001224bc48882f913d6227c38181dd062625f4478800d15c6097c2fa856b04421b6c6e686350a0a1aba006c321007e10dc2d982c9046e0d641aa8123028e0eac09681c11aca02b400687f30fde1dec3be87690ba2096413285ff02cd00361ac8123001a373463181d50439054613480e5976e1da2019c009125e06044c9806f12220be44f58237119e00fc4e2806102f61d9c3b6881716b62afc4f7870312ca2444467806f13e203940f183a111e200cc0e581231b8503960ec8b6b1b86037c0918033074233a206bc393078103362d983e107521162039c15302aa12a202bc63100c5010e1d78db4801325940c08993001225f402185fb00de27c405f89ef0cee244444f8d8d11e200fc4e289eb0bfa16cc03988cf0066072c030812302861cd439b8a45102e10dc108876900ae095c1f0407393de19dc0c0899300de27c4164866d0dd6316c21b8bb10ac2214c0ab822a80870cd4039804280f707a40fd831d01560ffa039c06f00e601ec4f880bf13de244437582c9007e233c4e2896500c210dc6c688f10066072c09183f7028604b41ee87350856091c30f878080e70cd403989f100de010a039c33500e6010a03bc3cb180e0c741ff407392ca00244be807b017e27bc33b8293113e26a46c688f1007e24444e289eb0b661a7c42f88590f5a1d4440c8073039e33546828b8b0b8e118c2328227047a107438a8d650de201dc06f8153137605bc16481cb119d02fe1cf8a98811f0b1415e80bf011d030622e83ff078e0ac4136408f8356033203dc07b0c2e27ba03dc00912fa19dc2708965030236344c988f10c6a01bc4f8822b0ac2316c1f54009866a0024021c151132500260b280090d1e1b7c1ea896480130c8c1c280c1104a010c004868f01ae0fac58c887517ca047a004c0090365010e00480c101ca06cc347838506460de4141804303da023c100807b156e211a0f6c009018203940d980d700861a3c58c81ef0d2e140c5fa844e81cb0e141af829313de039428185e68087030400480431326158419183850dd606cc34780d706f22c6414183ab023e07b44788c2303a614ac3d287ab0e1e203c352859b0bf6127c123c0a30c8507b66a88be6836705944c9404393260c8c1c281b906ea1a3c0b2400981820c8c1c2804303660dd434981ed088206b400441ed81820e140d98371050207b40fbc1e903f6018a0f6c385001106ce1df89648183143c0d980c1088205944c9831d00f1059603789f081cb0e144f7868901c9035e36c83850d1e0c8c1ba80c1870a1a3c2878323036206cc06b811f0db20dac27080a30c86030416040e593de1ac4243861310e9035e1c2868f06460dcc1ba828501ae03947ae884681af1b7c06b816483c71ac435984870c1e133a0d4ca0f16a1060601f8965030201041d581a901320c240988e48835305440c0891113d608ec4e2804107560a3c1e289f1080a06ec0fc81f7079a07b42b388f1190227bc0a4835706b6197c12a82ed059e17ec32186af17ea112a0c0c965035224441d5815113d60604478812f12fa0c5c0de892f06da18144f7839b07fe10040f18098830324440c089c4835306a448841bd872e10320d4c8cf02a20f144f883e5138a06a44f5896509a625f433e81bd030223c20dec31700c22594206892f16a20db43c187890f1e2e3c1b18295148506a60a8818111e204bc1cd839712fa27bc4978b510f1228c412389ea8303233c0a88e6900c205444d4843713d608ec2d98c8d06820f9c41e84230f16096412b81c908f226420a8c3c513e2) (ReplayFast.packedGroup 6 0x19f421b801d00c21d742238a7d10ce1fcc383814304db06ec2c9840507562c42056c8ff001a2554334894f128a0b24276848f12950076091894104aa095c12c835906b60cb4195826d106a02b400e8478878f06f403e43c390aa16521d0c66d086e1fa45228a0d15850dfe1e580a5036e0de67238d3686871b841fd86dc835b0f3c37081ad080909e637581d90cee2a44350856110be1b7c3d683ab052d098e131847282ab0bdc12c815519a9098e37581d900c217f472d885f10b21c1c40c814301ca2e2a006c94f06f224fc4a2826312a60f0c34188bd1d0a00340fb84d71275098e1bc893f007e253c4a285b3128221fc1d08263117a0f1c4a582a511fe0184336843712760d7420283ff180e0cfc30f86310ba20d0c031882b104620a446f80ad102e1c3c3e187c50a562afc222844701c2108c20e837f127a19dc5d886a30b1217f42e2845905a6195c1f0825904f208521e3c8ff098a098c628894506f224fc01f84370cda253c20f8df712762b0c26b856100a207da131c945007e253c27682c91296148c20f84b30cda10dc3aa84cd0fba1f8c47f8a450eba098c62643a186f224fc1e5893a86f300fc4a288ff129e10dc1d088bd000e252c152800d045e076403084370b66250443f83dd12820f1c375893b00c210dc2d9866d10fe197c337868f0d161a3449e8c3b0b0e1b141e88a450ba2313430f825517ca0de21e8c7a310a6335466b8e5b08e50e864a7894110fe0f0c27682c907421bac4a5866f08ed08be375805d0f8e1eb469d414f8b7212c206cc0610cda10dc0ec86eb000e0f442dd82570ba220ac414876f0f86203c135814f088a0364116822e87a319b423c83d104b23c0a1eec3d701ca0f9c646825704b20f66211847881cb0184116823d08f20f4412c80e487af19b40a187350fd237fc3c043d1824e1bdc0a7c129082a0bdc0a743c780c210dc0ec86eb01c22b7c17c87a7174a2e245c387c1046a01740a743c5861a03821e1c8ff12a61a0c4a783a1859213b44a2894b007e0a7e259841f0b6610dc33683a0801b254c34188ff001a252c003893f054e038411b803f052a207452e8ed111be0e6c1e8400d92a61a0c006893f053e0f0c1e0c54d17750a7e34186b91d6e3ccc49d400d807e16cc03089530d061ae443f81d907820f0c75b85fb0c2e0384336843705f205ec11b87650ece1db45c38b7707ce29143ba87c30f4e04a412c85d1053e01741f7800d05190f0e0838c3a878301bc4aa854d0c2a2b921dac37f01c1039e31f80e686f304b41aa40b58dca19c4291823701690dd61cc80e086d7265c4f589fd005a23d216cc7e90972299c27d845885a710dc22c84e9097204a423942cb838e076c23241c5896e12d4254411985b20b4a025c5b3009631341da85d0820f18b41b58d4480fb071403e81070015043e485836d1391041e1cd810f0232041c16587f680fb01f40e2c181132501f603e839b001501f6005807d026b154461e811b021d01f6005807d021f154435b8135160d01f600582a50aa201f404486b7160e1a1434381c5021d0b2e2a88b070d6e1a1434381c58c2a0062087c5fb062e03840838119021e037c542827d105a0904379878b0f1232ec5ad8b8f146213040308b6b188e09ac5218d05038a0b2c22b43738db61b741e7843886e31b6c1b5c6dd037306e421c429d8ce619d4213429983e6101a0f4c40107fe07a404c428788ea11c4224421780a207dc01142098da60fb404c864283cf089c5c440e186d604dc07084c518a20dca0f1c1e70531038647e892f03c624741b9836b053a24dc104892300de07643758939125200fc0308437123e00dc1fb88dd07560f5429580e11845082649481e3123a00fc6c4837306d60a7449b8061086e247c0198209124214ac0e689330cee085c54382870246095463084130f7a214c22385890d41085e1b9829d126e0eac1e589390dca3c1a0f1c36b124a23f44948061042e048c48f81e3007e24cc5d7843707ce16cc646825504ae0964211835b08f202b413641e391fa24a401f81e31265085e47e8933125200fc11d836b00c20a7449b828f10f610dc2d983e7191a247c12a8257084610740f18ed5124219dc18b836d1d7a17f424a41e386e60dac030823b053a24dc2d98437191a1074211892510f6248c0ec86eb107a038c0f14209923a34d446e836b026e317c10482170be1086e08d84c716ca2e0410d840b11410a764948379123a0dac1ba892311fa01bc49c8137053a24bc0308baf17322374754855106e22b921bcc03f06d60dcc4948375124623f4030806f026e0a7449787031272076448f832104b610dc1e483f7069a0f6c6348a3b153d08361ca8ed10fc628c414a820d15790dd61ba891d06d604dc1bc437592520f041cd88fd12660dac6f2837487830dac47e8baf06e623740e6812512510dd64978b070aa21d1a1b9c2a5125e0dcc49b837511fa0dac49481371266379448e8379923e06fe19081be8413247446e8d35041236021b9c8fd12660dd41b58373123a00fc494891f099600cc15288dd124224bc33b80f104cd0dce1b589291bca0dca1bac36b026e0a741b9c2a5125d0dae1ba837306d624bc47e803f096624a46c4843706f224e438489331eea16cc1d0c0cf1586158436d861f1ba217442c1888886f324a421b8d8916c6033c49943758592))))) (q (q (q (ReplayFast.packedGroup 6 0x3821bfcac101c10d9e76580e0813f027c070436389320382199c33301c10d6e6c280e086b32da407040a3814603821aacbc301c10cf657b80e085670acc070433b8c260382186c2930c39020e04180e086170e8c070424f8526093a15fc2bf01c1021604280e081030204070430985260e9a17dc61901c10bd630b80e085e70e14070424984920382125c24b01c10ad615a80e0855f0abc07042ed872e0382163c38b01c10af61ce80e085770e440704285886e1fa45228ac30d7e175a122c05b05f5024e5228d4d05e6096408c8092809710dc2598523083e13343ee87e30fc21fa4522875d146221645618b2f08862af419d84710095071633b853109aa1f9c3f0878d10b207145e442318d0e3c5a0e2c1c50b862ae20e2c7e110b21f741188245051e19dc18b8ab914ce17f430181c484ef0aec0704097812e046c3b08d670559075e1cf80bf0d6610f40eb425f8012252a12dc3cd080908260fb8e8500a2109410441b598a202f208bc001117d007e30d8399061a12245b44001807e007c46188d305ea23242d981b50d12308446086151da622dc08b88bd062e00044678e69061100060da86891182007c4618c210c2a3b4c45b8117117a0c5c469846b0d0a19bc32f80bd03423d3c46c85b3119222e443788c5058e2da421b856701c2079425c823904aa095c1aa8001075617fc13b41179842185476983951be20c2c26d8116836b007c46182a701c202f40d08f4f11b2234c2d988c9117221bc4628c5104a610dc2b38b07118222dc0df867d117a0c5c0f284b90472095c07c80010bfe18840c140018002125207cc4a10579000600080f90369079632c84e2836f12e424a82570471068634181a115aa0dfc1428a0a803f02f403788d90e06007c45e80b39de2059c1ed832118a2096c12f80f501662a7a0b3c6470dbe2a1c31a81b7050a1aba00fc01f00de1c0c0f288d8803f234c19a88b900de1c0c46c83e5017a23041e985fb0d621abc00f83a50a82041c7e2401f80de23640b386470c5a0b1c00f88ce82ef05dc75f836305da3bca18ec3490a8a0d2a00fc0bd073e0e8c00f88bc86370e7c07042f5844e2fdc0bc88bc83fb16cc18d40bd83fa236403788c305ea0c74464830b117a0e0c46083170cfa0e6c45b803f054a233c73480bd11a50c7617a86b70c2a3084359430b96720e5419e42f585ea183c18588cf070e22dc1c68c2103fa236403788c30d62127415383951182038445e8e69007e22e41198bc90f1228c462b88d286372af41d0881483fb07f43418ae50c2a183c31a8f5507d61b6a0fec30b05ea233c464803f1a8a234c45c864b086e158420f81fc82fb1bac0be41678d06185c18d8167119e00fc05f831c85eb10f417a431d87aa230446988bd11722fdc52487891462315a18dc8d30c2e1a0c1ea88c10d723bc4560801d15ca0e8c45c88b714921e2c52e88c91412233c1638eb7020d0c6618b831c85eb0e347aa42d597ca0382146cb0b1e1e3f12145caf301c10786375852b03a6078213fc5b30dd614ac0e9886f118a15a4336843704fe1754025825504b222fc2fe8e5b10be117c00e832118f2163213fc5610dd621bc462882b10461eb4387833b0d420ea433782f704d32ccc1fa414f8bae053c2e841e198b6166432788070fd21162022c54d15c900864ff806f132d007e19588b6800b001c46940038dd61fb411982f9000a000c5168cf114be007a002c04505f21bac6e083f104660b54002885b0f123754649833900420c6c18c8b210a2e149c29184a9135213b4462400584662e3c1344003808a0be437583f9038e1fb41f881e1046609fc23284150ef21dc40018005134a0ce4509885900de007a13fc6eb0fda0be41fc81c7008a08cc1f88789145a01bc146401f8dd60fc41fc81c7008a375400f828c800b11943b88005089a125c13f401f8dd60a3c5168677062e0a2c08a4003808a1bac00180010042007c1a0878914261de442c827f1baa0452151c96d052604dc48c806f13360a944e6806113fa0a8c11b88f9039a00fc1f38255024a00741908a9f18f20bd2151c0e109da235c4e68061115e27f411b896d056e007401f812f086e16cc1f38089191a095c33e82a3062e108c20e878306da08442ff849486570c5c762427b938a148c4e641ab80de246c27688d90dd606ac1138bb110be25bc4e7876f00c209ac12a8bd6842b01bc48d86770d42217c4b787071aca037c5b689ce82ff034445c4143973a240205ccd850172050c21f843482870e4461981f3098e05fc1a8824b016102e66c280b906ce2d5a05cc4db07222a346198351049609f41808455054902c613e8301089d02b605c80b0803b00fc00e80ad054a252a056c8ff129e02b411b8142815b25144a7841f015a22f447f8061192d050e006895500de24fc070830d015a22f44a2801d129e050c0788079127a19f4133893a828700344aa806f127e038446f81bd1275007605688bd128a23fc030894f0b6600344aa866900de24fc4a0887f0ace10dc49d814308b22f1c17586570976048c094801d16021da449e882b1052030c3e1805d088a11a42328423083a11b4378827b045a08520a1c0ad128a00344aa806f127e22f447f8061129e1fcc3b7814305e20c3452180e0828700344aa806f127e251405688bd11fe24ec4a787ef0efa1da412a8ed5127a) (ReplayFast.packedGroup 6 0x2adc1ce883e802f00e400b80230dd61a5c035895b11060bcc6db847712bd005e01c806b12da0c6c00b406b804633a46b282f304960924044806b01aa0a4a035cd65044e05f442c8819007e0a5406a87f68073001c011886f118a22fc0008ce911ae057c375867708ee2322018c00b000e00c417980890636008c48c85231216107c25982c0806322e455b8cc0802f0e4455b839d0696211432f837e801f003c00b82bb0015005e018801700d602e2018c03900622a3407083508063228401884de8073003c0058109023a00e4199839900ee20fa01cc00f001600e4035c31b06fe0d6432f84db069500e601180390496092400b82bb017213b4546808d0586209c180827d05fa210c5b286710dca23bc7b381cd0a56159c55283ab078a0ffa01cc017057600441a8811d05b9005e007800a80230aec1a4400f804601bc0078017140a004417982bd011223ec4b7807511b200e4124852b0dd6085201cc00f00de005c502801105e6022415e88fb12de0c8401180390356359201cc11d02120e02008c06f001e25bc037800f09da236462f8399151a092c0084017863601bc04a800f802e0c9419384ed011e00e418d80bf16163a2c29e833b001d00e600b8325064e13b404783230642197c01f80230072027429f854f020e003a01cc017064a0c9c276808f0496047419083230cbe00fc1f28023114200e4040816500d6025c1b18071049a1b7a040c01706420c8c01f8023057a069202bce8d11ad005e07281b9023e00fc276801700ae0204042809d80d6008a042c2bd023600c2040c4bf0cba13b454f84d915c631a41a640578cba0bcc0c481b104e1005e0fc84ed01ca047c01f80230cce1a3c0448085057a005c08e8109011e3d7c26d84dd00ae01ae093808880af0d1c06f82bd18f2087c02b82b30c82123202bc46b00460afc0358081090204b432183570c3e048c02b89191216236c37584370f02214c5d8405780ae074c04e88d7139a018421b83f6813b074c375852b02ea1d343a5870d0f4a202409f81cf14b6234c13f88c880af23ac45b8061086e07641fb40178046047c0728085057a199c347803f034a008c1f284ed010a0af410080e50cce1a2c0fc81b91aca092c12482af056a023c0348133002e015c23f847d09bd015e12380c900ad021607286670d1e1a2c0fc84ed0372047c01f83e50046088c1c88ce9069e092c0478017034a153c042818f031a069c101809d018a083a111c68f011213b401f8023023a042408d808f0492317c09341f989da03940dc802305f607e2018c39100620d3a0fcc1f90d163d7c110c017001e023a0fcc2cd0bda0dc20dcc68d14f5047e18d8683017e2c2c745853d06760b32072c0e5023e02fc19e8570823f03943308023023e0af40dc8d65043a117423384550d5106e601f8023023e0af417981a5811213b4093c17f11c2049c0d286eb12d90696470866d12da073c0218cd50cee220c4ad88bf12d2257c0a184370d8a161c13141278f4a1c3c4b68db70449047e07286610cb6008c1a7821d08ce06942f981b90db5039632d83c90442088c124811b01be13b4011839905160bcc63c808901ca15844b6867718b62382072c65b00462fe436d83ab0c7618d415f806b11c225b40e9852b15e2308a047c01110850236193824b068a0ab2011c2a5004501ee21b85b30cda11140c88c8d0f7a1efc093822d047a039452288170de202342e888370bc618aa011c07b0016023c00482c900460af418d8007023e235c45b866f0a62232401f88d303af12cc20f84cd0fba084445f411f8012001c46b88b70a62232401f88d300c712cc2d9841f07423eda018c24b04e1008e03d82a5073200241648023044e092c00281f910860c9c1a580df0669008e04782c9054a002403d83490cbe008c05e800703ad008e04783490cbe0d4416482a500f600240828327024200d40b280310646317c08f839900c61b6c0118a15052218ec13b406388620fb41ef806314821b720b2c1650dba0b8c174827682cb0b9c170827680471b6c31c8022823f023c16482a500f610d4219842d02ca0e7c62f83490cbe0c8c08f4165885a10cc21a8ce90696380c32f811f823e02740b2439f80f60024002822701be07e419ac8c9011605b20fcc00700150016002899680f7023c15d807b0665023e1d382a500120e8c19a803f06b607e41cf88bf03da03c4047895e873f0e9c15d839f19d10e9e158800a87470ac400582bb07320e8c1a58351064e092c41643a393920e9c15283a2874f07e41ad43a58d0a064a047c00916ea1f8c51882bb157a0a542fd8227078a0d6c04781e887470e7c15d839907460c8c1a282dd006a07ba1d1c2bb0692089c00480df007e25a42d9816d883e05b21cfc2bb073203d2158c2a50592061a070c2490815025e04b80e083af075c070401f803e03820d5c1ab01c102e605c80e085270ac4070407d852601f203dc07b01c101de03b80e0848f091c07040bf817e0382080c10101c1030606080e080f301e407041b38366038204ac09501c106f60de80e083df07bc070408f811e038202cc05901c10e7666180e08313062407041b1836203820dfc293037d0e6661980e08327064c0704397852628ea16dc29305b50e461de80e0854f0a9c070420f841e03821c6cfb501c10e2e61780e0861f0c3c070438588c2)) (q (ReplayFast.packedGroup 6 0x17ec17a810f00c2019a035c0350022002c035803100ee003401f86b912be22fc4b48d7b03b2034411d80910716049447040778d7201ac01a80110016003c01f813d02fe0be447081d312be22fc4b4895b00c208dc0bd8dc3076205443b683ad04ae2d6c38e8d9f08f101d6628803480e303bc5de406b802201aa033c23305f2014613781a90ecd013646480071389010610585be807b08ec04a4035806a0a94006828f0022002c1648005007e16cc01e800701a2271444f89a90476018421b806b191a0f9c0bb841d0846095c12c808914920f4c09d878305fe1fa4522847900ce124a01ec03f054a00441648005006a003446488cf1172107c259823b052a2ca40358211102900d6008800f059200f401a803f054a00140048605157a205425981fd00ee01aa01ac04105920044005803511ad01061648011001600d405e403d8592004400588c9006b001c15280088023004401a865f0cde1a0c020800f007e272448589cd029a00f44e6827b0a5607d44754041806a1a0c00883e50d72003401e8023139900f601a868d0d16004459a895f076e0f2c1ae82ef017100d601a863b002200f44af83cb009a01c201ec0111d0a07dc26b895e806b004456a895e802300d43468e85007a0c4402086db07d602940084041806a1a3431a808c80230104008800d006a1a34742803d0622035c03a803f00e2314404e853d09850106020807112010106008800d006a1a34742803d0622035c03a82a503ee0604042837a806b0044006800f010219bc3418041006a0a94104818106f6135c1c9896911c2029c4b64035806a004400680810d06197c01f807118a207d4480809d12d100d6040868300a20044006803f09da0604047803480a30044006803f001e27f448c8237012e01c44b6404180220034040863f0c7a18d400786830d160c345fa80b900ea06b406b843900a201041e680ac8083004400686350c7e06b431e800f0d061a2c1868bf501720d0c05583ab0906122c06b80750cba00fc1bd80c9008213140428c5100d308dc04a40418302010426f811d00d102e610b86d708661012040c011001a003c05c86350c7e2b5436d807501ae0dcc16482a5066e060459c80808173023436e83cf01560264321837308550236742863b014a004400680d700ea2cec00780ad054a0c7c0c083cb0103023477e808111c102b6008800d007e01c404e8900814b004400680d700ea00fc27682c903e2060414f8084813b003c4b688e1022614ac0a64011802200d603a835d12d1004601a823b007e004404bc4ed0302025614a881d0f8620543f4841f086e12cc56182c90886160c3aa4011802200d401f85b3047622fc03884d7054a07cc0c088b701fa05b2008c035007e0f9435c81371bca06041528071004625b404a801101de238204ac437047616cc0308c8d08460f9c12c825712b60d0441e878b16b61f0c0a080ad08f100d601f8901006a22e403882a509ae060410484b30bf62b3a01ac90106ba00fc276818103e20b2401a89190d060e6c031852511b5023e00781130a460534474890a811b003c45b88c9036a020446b4085872a003c48c890b11b6020608980a680eb020403a8085001a25a468c807102ae0c7a042c075010a27f44b486831d0a068418f408587ca1ae4011896909ae02142198050810b01d41f286b900460c7a040c04d00eb0f2c4b4404d84b607ec0528631068500d635c83e5004500c62338030802b00547358291057d008e0058035009a008c0388631079a135a038c3cb004618c4038807505a2135a03ac3cb06f101c600a832d04c1013648d89ff007e273c11d804d11b213b40c08523035d013611d806106a623ec0de812f0c0a0f4c4c3403592d225bc005804d006a0602026c9010476148c01f895f052a1d5440e864f14ba23a45048070806b240411d888312b6002c276803f117e257c0a185b3086e0f9c646825704b2107421180350c3e01340c5836d06a61814038ceb1134500d621b85b3051e17440c18823105217f440b87c30f8a38cc06640318d16041a011c3cb1c8a0cfa00cc317051e1e3c53385e901b9005e00c82208023131403e8366801f005c007814b06b600c2007c075002e00c415d839900e233cc007800901be008c45b803510860c9c008822711922dcc3f18a31052a00fa01ac01700620aec1cc824b006a2d040f7407580e2234c018801702960d6a038c00f1e76008a025c4c71ad100c6005806f00620c6c381837e8063003c0048007002e04140258023116e149446b86eb11722314437800f0012008c01f88d3119211dc32786770eaa02241138030809701bc0078009002e037c0118111020601d401f80810dd601c414188091516158402589cf00a619bc591404b801e00240118085081220b4336804a810b003c0048023002e037c1248031011219dc591408180de003c004801701be008c47c8a05139a27f429284b316e6018c3ee896d00ef19bc1084075863606cc00b81030222003c011831b05163a2c585830108a101c600780090046148c003801701be22dc0888103105e092425980311d363002035c9590542259201cc06f00ea25ba018c32305e60d2200bc01705760d4412582dd0695005e018801712d23594125824901aa20b2018c017001e001600289ea802f003c004800b006200e403580170722) (q (ReplayFast.packedGroup 6 0xc0458015139a001401f803d1231005618b828f0dd619dc2918a6c8007245400a89c9000e000c18a8969007e2c340ae8ebf024609541624003805200543478007000a00d4008800b000627f401b801711e900de008800b006a001c00a80050052000c4fe838d05f2295c50987a7006e144c3c5874f0f0629141af88a7051e074c07e817107de05d4020819b00da194c0ad803f0e8a04641bb4037847e3b1447a40038d1e13143758bcd000623d408082c7013e20b40858083006e36f41aa81388053001c01a86510c9e00a46d98041802a001c01a89fd176a144c292823f11e9005e1c78f0f002d00de347869700060b1c04f80b1010636f409c80a303d601940c280c902c212ac2274029800e03f447a80eb0ca2004400580150d1e272400280350062005c4fe80370052000c0b08101058e027c1c28300806f00c432686511362229c01f8ef708d60e8414e8783077100a628383d512d1005e285823f0a823bda00ac007006a272445380110016022418b8031002a27f448a832b11ea142c77b80170462150433f830b15ca295c17c85fb0f161e245098a5d0ef21e9c568827504e60d8461b83ef038e076c2c882cb0bf211ea00bc089006a001c008800b122a0cac47a801513fa12cc4e489b1002e02ec52985130a4214543c5878915ca0e2c3e18a5d0ef217ec5e982f909a200fc21084371c6611ba00bc915002a27f400384b3006a00c40448317139226c445380fd01fe03ac47a850b1dee13cc118830b17a6295c63287830f161fa452e8017007e2b0c2c2855d0571005e341803f086e12cc18b828f057216ec250841b0a421bdc1dd84cd0e8615842b487dd02b21b7c3c781fe802b001c25980110016022418b80351392229c14786eb0cee148c0be8a6d16460b04429885d01fe03ac20d87e9101e00fc72782b8800f0014276825f051e26a444f89c50022002c35c8911000e022418b89eb047629243c1878b0f121fa452287c3171e28c402f803f0b660f4c3b4843705b238042e58ee10502177412b82590936124c0958264800f27ac4b2868f138a00fc1ea8329161a057436f812304aa15846304005806a314401f8005002a010445f4005802a001c0448005006a0044005800f007e05fc4b682f90dd6257c45f895b0286076456f8155086e2e945c487a7045208d43e08e3308f10056003800500220054007803706420c2418e4015807e001c04480110016001401a800d02fe005443788c9118a235c00b8bf71459005e375828f0f06284c52287a710b2010c66a87ed15ba284423485270a2e11b42ee85b91c01000e11982f906721e245098b8f0f4e000c13740158022002c006817f000e022418b8005006a0054119801719562b7a00bc01100160be411989cd00c2014200ac0350022002c0ec800d02fe001c0448317007e00140228561009a187c31880670dd601ac0308ba101c6005439a87830f4633b45168a49008626c4063401583b201ac18b80611742038c07980ef01be19dc37585611a8a0a3c3c78ccd00ee0eac1d786df0cba1a3400b846b05f600543d2870f0d3e2b7428b8028802b01ac375815503b234ec6e082f100f6216456e851309be1064242842f00e2005418388a7040e090a03dc70d142633b4109402981de0c5c3d287a7141e1c345168ced005101de33b86eb03b20a5c05783650f4e13f40ce87c1050e1242033c28f139a27f412e85b30f062914700404d9a8a1b6c370868d025a0b5400b4045800a003401a8011001607640bf800701120c5c147803f0d72013403389cd115e26e44fe825d008a01841b6807b0f060bfc17b85dd083a01d63f482d280cf187c01a80110016001c044817f03b21bac33b8a910a4e145c03383ab0dc21b741fe834280cf19dc37581d9062e0a3c14b80af0f461e942ee8ccd141e129c516404d801a07640448317009a1bac33b806b00c2019c5488ba10cba144c06f80f309be106403888a7136210dc11780d9032101c62d9823b15a62922035c6770dd6076418b8895133e2724087823b149217f40768a130f4a216469d811507e5019e37581d9001a0c5c030815504f22e84293851701e601840ec828f086e0dbc117829b07ae1e3409480d91492114c694404d939a097421b8416808b273409d89fc800f05dc45f8007000a00d4008800b007e05fc4b686eb0082003c363895f05f2076403081e6808300440058035000a05fc4b686eb0cda0764006895f00c225a45e280db047617f441e80f301c6018421b83e712b6220c0ea4007800a00d4008800b117e00fc0bf88e112da1bac003800f001a01c439b8e0d12bd001e4af86eb0a562b7c3d2870f0d4a182430088830f56203c3d38b8705f207645be8ecd14b609644ad83a8800b045c008800b00ce02240038005008a12f4233804d071200341c68683006a07645e980d100d60f541948a3500821b7a035c8e1024a257a022c0110016019c0448007000a01ac0228615002d01ae341810700690136008800b00ce022400380050d062c2c3588e8b0a7a183c00b40078d060e3c60d8007051900160088005001601340338089071a00d4035800d048205fc03a88cf11e207640924075800e045a035c2ab16f20e5c6d2406780ea01ac3418035016601ac008800b000205fc006803500620114008800b00ce00fa022c6b91d6e011400b4067862e) (ReplayFast.packedGroup 6 0x159c43b8907007e19a42d98005121610dc4808253078e022446d867d018600a4015853d09b632ec6f885db0d0a064c00e80ef048203e45e487830f161fa43e1805d05a500ae21b8567018619f443b89070cd216cc1ac8d27003a03bc120831701f207940178bc9097612e43c1878b0f1a08e43c787e90f860a6c02482eb00ba18841b484728053001c005800504a6022401f843710ee241c2d9845d0a9a0f0400f8d270cbe197400e80ef062e079418c84b9083208e463d84de804f003448c4021801a2464003800b001a006c010801d072a13140028d27004e249c0088900804f0e54007865f0d0a1a1c35389bf069232ec1cb803b1da60482010c007001600841c682a7074a1a1c00f8cba804303dc01f85b3000e002c120890b083e0a5418c881d011229740978ed111b5006e006800511710036002800d022e235a00bc007001623ac1cd8005003a07b40bc8df1065e078c025400d800e002c01f8003002e3d9400e800d000a2734010801b11d601f4012c4c518a100861c682a7074a1a1c00f8b34803703bc44a85b304763d8c3c1878b0f120d4c4af8b5b14ba2e3c518805500b6094c00d8f971c12172c04481290c0e10a404987b50829005e00680070016001400789cd037e257a008c00f000a06fc65a400d800e002c002800d003a003c0088017072a008409a81bf11c100860028c50802f25b447c82b718a100460b480070016003401f801d001e002400280110112005c0df83211372159c21b80c3004235946d083970246074454f4021886e0c8403080f518f2081c12a876918c220a43e184451c660f6200bc0070016003401f801d001e25b41ca820d0302005c32f86850d0e26fc1a4811d09b60aa412740178d621acc3078d7a802300cc1be83231682380c4b6839700760284344824f0432072a006c009000e002c002823b1bca060401f800d002e29cc0084017800e002c00ac1bd05da021a008c00700160f1447c88e1071a0a9c1ba82f501822ac2006c5b31bca08ec03082a300fa29cc470887311ce159c21b80f9191a108c05484370b660a3c18b867d06da07942ff81b68013001c005800500062364502870302de27fc48d82a711f6273c030823700120d4c00e400980061c0c1538005037e25ba003c00500060f9403788d9139e008400a8009000e018400b8a0500221e9c0068b87003a05ec007401780de26f445986eb002e217c3d687071b820a5c69d819705ee1052003c003000d005e2528b5f05390026001806f12360024001806f000a273c46c801507ca00844de88b300c200443758adf001e007411d83e3178a01fc3c58a131b820a5c69d85fd16b6216417b819712ee11ca00ac00305610046001806f000a061c4e783e5004223640308a05054a00fc0ec896f086e003400e800f07ee0be4703400d800601bc0b788fb000a236411d83528013000c1f2802100de00144e788d9137a22cc3d287a7141e2e1c48d806102f6003c1f1801c800b0b2401f8005001a2404001802509da002448d891512161f2c48c8095072a0dd45e9801c801b0014001800b000f01bc48d4005800a0224003806f0016003424e838301cd0036003806f00160024002808900b200341df8010801b00344b44011960204c404c8149080900364af80b512d9001e006800700390036001800d0022273a002c007003a0014006c0030012002c0378b94801313b40c0400580120a3c001843700222d8c00680cf0009004601e89fe801b10dc147806f0ace2d8c0058529019e23d44b4839b0049002618b8003139e27244af806f0476002c012800907360b7c47540099f06273a003c00309da00e4004800b000e273c4af8025072a3e0a003c0030072002c007806912d200941ca80059ca227fa001c011001600d4002800700060034007803f006200546fa89c9114e26c448a8437002e1a0c01587490f7a1f747198969062607740b388f501120eac1ed81d30a4a10dc013825504ae09645a78199024603ec07481c10485009e06a8321098a009c0148c690db62d3c30f81230c49009e19081371aca05cc06f833109aa05c40ba8207004e106c0a9804700e606643118624805712cc3f48a4509c62f3c2b081230db6187c2eb8255169e25a200bc00d086e12cc00782f91362229c6fa89fd0dd6148c2c3801710a621643f48a450f821f842718e33144613342b4858f0056106c15c814f0baa0b5c12b8242802f148c375800d001e0b6c350868f174619340e981e1074215843d18268802b000c0068005006a00fc0078007098a00440058015002e00dc13d89cd0dd62afc302858a806f00c43418053006e0c844af403780523efc0b9834d0662051c2fa8b4f12bd00a61cb821d0765005e034800e802b000c0068005007e003c00380350022242c04a8227002a197c341868f06920d340868308802b018c0fe85130a4617ec57289188007001c01a8015002e242c001803f0d06001403180950a261494120838b1125005e00a8683000600fc0038035053e0054485868300a600fc0018007098a00d401880290112005c4af402986560f4c47585fb0a162b942a08b34802f3afc194815d0c62192200ac03f000e00d400a80890d1e000c008800b002e1bac29180631216036c4af81c3125a17ec194815d11d60b3c1874017939a0a7c48c40158022002c01a80070966)))) (q (q (ReplayFast.packedGroup 5 0x7e07b85b3083e090430283e90cae2b3a00dc00d083e00fc00080190ce2001c005801d001e181455e881d0f86029c59288db09962d5a00cc00d000e002c002800311b227fc00c82a50302107c01f891b0b6601846f2801d001e08dc64a40198006001c00589ff000200640c0803f0b66246c4b78023003a003c15b803311f602242958677081d00660028024801b272400189cf0002003437280051192001c00580b711d604bc0448019003a0c5c7de81bd12bd00660008003139e0034372800f007e2b8442c8819157e242a006c9c9000e002c00684b3002d0036003800b001a005e1528180801b00fc2d9800d0022001c005812f0112000c7b58001139e19c400288c90032005c00e4019800e002c00681690726132c4d1401781ee0c5c6ed84028023001c00583c505da0a62006c8eb00063dac00089cf0ce200144648007001600fc1528181139200040d187dd096616cc53382e50013001c005800f078a01e4272801c800300044af800d001200044e6803f0b66000c4e780051192001c00582a51216060412984b30112005c00c88eb0022007411d81630f062f2200cc1f307360e1c11881e9051208ac59a4017800e002c00482a5030200044e68005119203c407b80168003000448080011232000400c8007001600241528181001a001400180bd007e094c078891b011219f413340018032001c0058009054a060400680050036007c00088d6803f3794008801c8037003400c8007001600241528181000a25b405e803f1bca03c42d9801d001e08dc0b64019800e002c00482a50302003400c801b12da001c0058009001a006c00280bd1bca07b200dc005003602f46f2801d037e003a00dc00511ae23e46f284cb0039006601f89191202001c0058009054a06040068005000602f4129891b11b60224265867d003a03dc133400d80122724003800b007e27f401488f5122a00144698061000627fc33482a5030225a407884b3086e0044129801d01120c5c33e8679017632cc5d081290a2614bc28e816b0f0606ec0e4801901a634a412c82848013002448a80090036009c003800b005223d400288d30302272400f82f5001a00740088968803f00144698061005223d424e80210d0a1a1c77b801f12d2004400e823306a500a61cd823101361ac47698730804f00244fe401b801227f40048915000e002c01684c5000a009c1ac8029013623d446989c90d0e2ce400d402980161adc1ca8117003a0dac00689c8804f002448a800700161314002854d0a7a026c469836b13923bdc3428021854e1ac41ca801b803a00361198a7280130024006801b0042009c003800b0302) (ReplayFast.packedGroup 4 0x16cc00486e5001e007438f8014801f001c00580170302006c289800f0726086a007c0010012006c2958011007e0064372867111b61f24007401b800200440078605000e002c00b8181007e006400486e50ce21a7442c885d1032203c55f801b039a236c15b8b568037006400080090dca2a0a00bc03f0002004400c80090dca19c40068523002e007400786050e79005e29186e501ee2dc43f088590e45004601f800d12d224540308007001626c445380190cd2000400486e50ace37cc3138621002223d409781bd0112005c15b843b0301005e3728df30c42189c21b85670cd20074119831714ae08143c1878b0a4e1fa43e18012802310dc0e68e2b002214d2009ce3305a5004625084a300ea201a004c0070016005c0068001003219c4003800b007e19a400d8915114e26c40308009002200744b484cb064212cc21b88f51d2a14c407881a31bd61f7435f82851a161e02008c0f717a620f45a3878b0f122d6c52e8b8f0282004c1358245032a096423481df095a013a004c00d0036245403089b100020064003800b001e0f140048011003a01e447a80f7011214c40a287af186a2e8427384b50f7e1e0c0dd828706061e3c20285e107562cb200dc03f001a0004003800b083e006c6f280f7120e21dc00f83c5002201e446d81c50111)) (q (ReplayFast.packedGroup 3 0x64338800d007e234c21b84b3118a21bc20f85b3019e22fc5e782670422075c06587dd102a14b46fc84ae801300640008007001600243728011007e16cc007801d0e3e005c1da8089002614ac07782508027000400680190012004401f80070016003c00e8015002e16cc372871f076a022446d83170cd208ec1b68509145a17f4301887311ce1e0c3c58567086e1fa43e180c30025005e00a8007001600fc0068001003200442d980090dca003c00e871f078a19a4338840707fe06ec1d5801700c208ec182887311ce159c3318aa510ca149c0cf4017802a002400c8001016e236a00ac007001600fc00080190022) (q (ReplayFast.packedGroup 1 0x2c01f88bf11a616cc00683c5037a22dc02b8b831902214c1e18a8904d900363388d8a800700240028003054a233a001c009000a22e40018f4f0002) (ReplayFast.packedGroup 0 0x28009000600642b380010dca22e43388697000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717801 : (runProg 6 (evenMask 217) (s1717801,get4 s1717801 0) p1717801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h28 h30 h43 h44 h58 h92 h120 h122 h123 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have good : Claims4 f s1717801 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z807,(R Z4160 u115 115),Z807,Z807⟩,(R (R Z1655 u92 92) u128 128),Z2762⟩,⟨⟨Z289,Z3904,Z289,Z289⟩,Z1051,(R u101 Z1935 101),(R u57 Z3124 57)⟩,⟨⟨Z467,(R (R Z3982 u27 27) u84 84),Z467,Z467⟩,(R Z1205 u56 56),Z2299,Z3328⟩,⟨⟨Z694,(R Z4059 u114 114),Z694,Z694⟩,Z1529,Z2435,Z3551⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z853 65),Z1727,Z2817⟩,⟨⟨(R u71 Z327 71),Z3922,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1100 u30 30),Z2022,(R (R Z3181 u30 30) u58 58)⟩,⟨⟨Z488,Z4001,Z488,Z488⟩,(R u121 Z1265 121),Z2340,Z3385⟩,⟨⟨(R u7 Z723 7),(R Z4080 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1545,(R u108 Z2462 108),Z3613⟩⟩,⟨⟨⟨Z87,Z3833,Z87,Z87⟩,Z882,Z1831,(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨(R u71 Z364 71),Z3944,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1126,(R u121 Z2109 121),Z3220⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4020,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2365,Z3443⟩,⟨⟨Z762,(R Z4103 u100 100),Z762,Z762⟩,Z1581,Z2547,Z3654⟩⟩,⟨⟨⟨Z161,Z3880,Z161,Z161⟩,Z971,(R u101 Z1896 101),(R u121 Z2942 121)⟩,⟨⟨Z441,(R Z3963 u27 27),Z441,Z441⟩,(R u71 Z1163 71),(R u43 Z2183 43),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z635,(R Z4039 u27 27),Z635,Z635⟩,Z1462,Z2382,Z3500⟩,⟨⟨Z785,Z4128,Z785,Z785⟩,Z1603,(R u37 Z2710 37),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z814 1),Z1659,Z2773⟩,⟨⟨(R u7 Z303 7),Z3908,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1067,(R u101 Z1940 101),(R u121 Z3138 121)⟩,⟨⟨Z476,(R Z3986 u84 84),Z476,Z476⟩,(R u120 Z1217 120),(R u101 Z2311 101),Z3337⟩,⟨⟨Z701,Z4065,Z701,Z701⟩,Z1533,Z2443,Z3568⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3791,(R u1 Z43 1),(R u1 Z43 1)⟩,Z865,Z1734,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z332 71),(R Z3928 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1107,(R u120 Z2051 120),Z3193⟩,⟨⟨(R u43 Z500 43),(R Z4005 u100 100),(R u43 Z500 43),(R u43 Z500 43)⟩,(R u121 Z1274 121),Z2344,Z3395⟩,⟨⟨(R u71 Z736 71),Z4085,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1551,Z2470,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3841,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z895,(R (R Z1844 u44 44) u52 52),(R u57 Z2921 57)⟩,⟨⟨Z386,(R Z3948 u100 100),Z386,Z386⟩,(R u7 Z1132 7),Z2126,Z3233⟩,⟨⟨(R u108 Z579 108),Z4024,(R u108 Z579 108),(R u108 Z579 108)⟩,(R (R Z1336 u92 92) u122 122),Z2370,Z3451⟩,⟨⟨Z769,(R (R Z4108 u100 100) u114 114),Z769,Z769⟩,Z1585,(R (R Z2563 u52 52) u58 58),Z3661⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3884,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R (R Z992 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R u57 Z3010 57)⟩,⟨⟨Z447,Z3967,Z447,Z447⟩,(R u71 Z1171 71),(R (R u43 Z2195 43) u44 44),Z3274⟩,⟨⟨Z652,(R (R Z4044 u27 27) u114 114),Z652,Z652⟩,Z1473,(R u43 Z2389 43),Z3510⟩,⟨⟨Z794,Z4133,Z794,Z794⟩,Z1615,(R u37 Z2719 37),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z825 1),(R u37 (R u1 Z1678 1) 37),(R u120 Z2783 120)⟩,⟨⟨(R u7 Z312 7),Z3913,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1962 7) 37),(R u121 Z3149 121)⟩,⟨⟨Z480,(R Z3990 u84 84),Z480,Z480⟩,(R u120 Z1228 120),(R u101 Z2320 101),Z3351⟩,⟨⟨Z705,Z4069,Z705,Z705⟩,Z1537,Z2451,Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3809,(R u65 Z63 65),(R u65 Z63 65)⟩,Z873,(R (R Z1759 u100 100) u114 114),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z339 7),Z3936,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1115,Z2064,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z525,Z4010,Z525,Z525⟩,(R u121 Z1280 121),Z2348,Z3425⟩,⟨⟨(R u71 Z745 71),(R Z4091 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1557,Z2488,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z914 u84 84) u114 114),(R u37 Z1880 37),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z398 1),Z3953,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1143 7),(R (R Z2141 u44 44) u58 58),Z3237⟩,⟨⟨Z602,(R Z4029 u115 115),Z602,Z602⟩,(R (R Z1340 u92 92) u122 122),Z2374,Z3458⟩,⟨⟨Z773,Z4114,Z773,Z773⟩,Z1590,(R Z2615 u52 52),Z3668⟩⟩,⟨⟨⟨Z264,Z3896,Z264,Z264⟩,Z1023,(R u37 Z1908 37),(R u57 Z3106 57)⟩,⟨⟨Z453,Z3971,Z453,Z453⟩,Z1182,(R u108 (R (R Z2271 u100 100) u107 107) 108),Z3319⟩,⟨⟨(R Z675 u30 30),Z4050,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1494,(R u43 Z2401 43),Z3519⟩,⟨⟨Z799,Z4139,Z799,Z799⟩,(R (R Z1628 u28 28) u30 30),(R u101 Z2736 101),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z843 65),Z1712,(R u120 Z2795 120)⟩,⟨⟨(R u71 Z319 71),Z3918,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1089,(R u101 (R u71 Z1988 71) 101),Z3161⟩,⟨⟨Z484,(R Z3997 u84 84),Z484,Z484⟩,(R u57 Z1244 57),Z2333,Z3375⟩,⟨⟨(R u7 Z716 7),(R Z4074 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1541,(R Z2458 u44 44),Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,Z878,Z1788,(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨(R u7 Z343 7),(R Z3940 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1121,(R u57 (R u43 Z2076 43) 57),Z3211⟩,⟨⟨Z547,Z4016,Z547,Z547⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2358,Z3434⟩,⟨⟨(R u71 Z751 71),Z4099,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1569,(R u57 Z2499 57),Z3642⟩⟩,⟨⟨⟨Z157,Z3876,Z157,Z157⟩,Z924,(R u101 Z1890 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z424 65),Z3959,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1149 7),(R u108 Z2147 108),Z3257⟩,⟨⟨(R Z621 u5 5),(R Z4035 u27 27),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1391 u92 92) u123 123),Z2378,Z3477⟩,⟨⟨Z777,(R Z4120 u114 114),Z777,Z777⟩,Z1595,Z2620,Z3691⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z3900 u84 84),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1034,(R u37 Z1913 37),(R u57 Z3116 57)⟩,⟨⟨Z457,Z3978,Z457,Z457⟩,Z1193,(R u37 Z2285 37),Z3323⟩,⟨⟨Z682,Z4054,Z682,Z682⟩,Z1498,Z2424,Z3531⟩,⟨⟨Z803,Z4152,Z803,Z803⟩,(R (R Z1632 u28 28) u30 30),Z2748,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z809,(R Z4161 u115 115),Z809,Z809⟩,(R Z1656 u128 128),Z2770⟩,⟨⟨Z290,(R Z3905 u27 27),Z290,Z290⟩,Z1054,(R u101 Z1937 101),(R u121 Z3132 121)⟩,⟨⟨Z469,(R Z3983 u84 84),Z469,Z469⟩,(R Z1206 u56 56),(R u101 Z2304 101),Z3331⟩,⟨⟨Z697,(R Z4060 u115 115),Z697,Z697⟩,Z1530,Z2437,Z3563⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z856 65),Z1728,Z2819⟩,⟨⟨(R u71 Z328 71),Z3925,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1102 u30 30),Z2029,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z493,Z4002,Z493,Z493⟩,(R u121 Z1268 121),Z2341,Z3386⟩,⟨⟨(R u7 Z725 7),Z4082,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1546,Z2463,Z3614⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,Z883,(R (R Z1839 u44 44) u52 52),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u71 Z367 71),Z3945,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1127,(R Z2112 u107 107),Z3221⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4021,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1320,Z2367,Z3445⟩,⟨⟨Z764,(R Z4104 u100 100),Z764,Z764⟩,Z1582,Z2548,Z3656⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,Z973,(R u101 Z1898 101),(R u121 Z2943 121)⟩,⟨⟨Z443,Z3964,Z443,Z443⟩,(R u71 Z1165 71),(R (R u43 Z2191 43) u44 44),(R Z3263 u123 123)⟩,⟨⟨Z644,(R Z4040 u27 27),Z644,Z644⟩,(R Z1469 u30 30),(R u43 Z2383 43),Z3501⟩,⟨⟨Z787,Z4129,Z787,Z787⟩,Z1604,(R u37 Z2712 37),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z817 1),(R u37 (R u1 Z1666 1) 37),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z304 7),Z3909,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1070 u69 69),(R u101 Z1941 101),(R u121 Z3142 121)⟩,⟨⟨Z477,(R (R Z3987 u84 84) u100 100),Z477,Z477⟩,Z1222,(R u101 Z2313 101),Z3338⟩,⟨⟨Z702,Z4066,Z702,Z702⟩,Z1534,Z2444,Z3569⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R u1 Z44 1),(R u1 Z44 1)⟩,Z866,Z1735,(R Z2830 u56 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3929 u115 115),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1109,(R u120 Z2053 120),Z3194⟩,⟨⟨(R u43 Z506 43),Z4006,(R u43 Z506 43),(R u43 Z506 43)⟩,(R u121 Z1276 121),Z2345,Z3397⟩,⟨⟨(R u71 Z739 71),Z4086,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1553,(R u108 Z2474 108),Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z907,(R u37 Z1873 37),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z389 1),Z3949,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1135 7),Z2135,Z3234⟩,⟨⟨(R u108 Z585 108),Z4025,(R u108 Z585 108),(R u108 Z585 108)⟩,(R (R Z1337 u92 92) u122 122),Z2371,Z3452⟩,⟨⟨Z770,(R (R Z4109 u100 100) u115 115),Z770,Z770⟩,Z1586,(R (R Z2565 u52 52) u58 58),Z3663⟩⟩,⟨⟨⟨Z247,Z3885,Z247,Z247⟩,(R (R Z994 u28 28) u52 52),Z1905,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z450,(R Z3968 u100 100),Z450,Z450⟩,(R u71 Z1172 71),(R u124 (R u108 Z2261 108) 124),Z3280⟩,⟨⟨Z656,(R (R Z4045 u27 27) u115 115),Z656,Z656⟩,Z1487,Z2392,Z3512⟩,⟨⟨Z795,(R Z4134 u114 114),Z795,Z795⟩,Z1616,Z2722,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z830 1),(R u101 (R u65 Z1692 65) 101),Z2788⟩,⟨⟨(R u7 Z315 7),Z3914,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1076,(R u37 (R u7 Z1971 7) 37),(R u121 Z3150 121)⟩,⟨⟨Z481,(R Z3992 u84 84),Z481,Z481⟩,(R Z1229 u84 84),Z2329,Z3359⟩,⟨⟨(R u7 Z707 7),Z4070,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1538,Z2455,Z3594⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,Z875,(R (R Z1761 u100 100) u114 114),(R Z2858 u115 115)⟩,⟨⟨(R u7 Z340 7),Z3937,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1116,(R u57 (R u43 Z2067 43) 57),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z531,(R Z4011 u114 114),Z531,Z531⟩,Z1282,Z2349,Z3427⟩,⟨⟨(R u71 Z746 71),(R Z4092 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1562,(R u57 Z2490 57),Z3633⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,(R (R Z916 u84 84) u114 114),(R u37 Z1883 37),(R u57 Z2926 57)⟩,⟨⟨Z410,(R Z3954 u114 114),Z410,Z410⟩,(R u7 Z1145 7),(R Z2142 u58 58),Z3251⟩,⟨⟨Z605,Z4032,Z605,Z605⟩,Z1379,Z2375,Z3463⟩,⟨⟨Z774,Z4115,Z774,Z774⟩,Z1591,(R Z2616 u52 52),Z3670⟩⟩,⟨⟨⟨Z267,Z3897,Z267,Z267⟩,Z1025,(R u37 Z1910 37),(R u57 Z3110 57)⟩,⟨⟨Z454,Z3973,Z454,Z454⟩,Z1183,Z2276,Z3320⟩,⟨⟨(R Z676 u30 30),Z4051,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1495,Z2406,Z3521⟩,⟨⟨Z800,(R Z4147 u114 114),Z800,Z800⟩,(R (R Z1629 u28 28) u30 30),(R u101 Z2738 101),Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3780,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z845 65),Z1723,Z2799⟩,⟨⟨(R u71 Z320 71),Z3919,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1092,(R u101 (R u71 Z1999 71) 101),Z3172⟩,⟨⟨Z485,(R Z3998 u84 84),Z485,Z485⟩,(R u57 Z1245 57),Z2335,Z3380⟩,⟨⟨(R u7 Z719 7),Z4077,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1542,Z2459,Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,Z879,Z1819,(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R u7 Z344 7),Z3941,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1123,(R u57 (R u43 Z2080 43) 57),Z3215⟩,⟨⟨Z548,(R Z4017 u27 27),Z548,Z548⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2359,Z3436⟩,⟨⟨Z758,Z4100,Z758,Z758⟩,(R Z1574 u27 27),(R u57 Z2503 57),Z3645⟩⟩,⟨⟨⟨Z158,Z3877,Z158,Z158⟩,(R Z938 u27 27),(R u101 Z1891 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z431 65),(R Z3960 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1151,(R u108 Z2156 108),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z625 u5 5),(R Z4036 u27 27),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1392 u92 92) u123 123),Z2379,Z3483⟩,⟨⟨Z778,(R Z4121 u114 114),Z778,Z778⟩,Z1597,Z2700,Z3696⟩⟩,⟨⟨⟨Z285,Z3901,Z285,Z285⟩,Z1041,(R u37 Z1915 37),(R u57 Z3117 57)⟩,⟨⟨Z458,Z3979,Z458,Z458⟩,Z1194,(R u37 Z2290 37),Z3324⟩,⟨⟨Z685,Z4055,Z685,Z685⟩,Z1499,(R Z2430 u107 107),Z3534⟩,⟨⟨Z804,(R (R Z4153 u114 114) u115 115),Z804,Z804⟩,Z1634,Z2753,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z810,Z4167,Z810,Z810⟩,(R (R Z1657 u92 92) u128 128),Z2771⟩,⟨⟨Z293,(R Z3906 u27 27),Z293,Z293⟩,Z1058,(R u101 Z1938 101),(R u121 Z3136 121)⟩,⟨⟨Z472,(R Z3984 u84 84),Z472,Z472⟩,Z1210,(R u101 Z2307 101),Z3333⟩,⟨⟨Z699,Z4063,Z699,Z699⟩,Z1531,Z2438,Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3787,(R u1 Z39 1),(R u1 Z39 1)⟩,Z859,Z1729,Z2821⟩,⟨⟨(R u71 Z330 71),Z3926,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1103,(R Z2034 u56 56),(R (R Z3184 u30 30) u58 58)⟩,⟨⟨Z494,Z4003,Z494,Z494⟩,(R u121 Z1270 121),Z2342,Z3388⟩,⟨⟨Z728,Z4083,Z728,Z728⟩,Z1547,(R u108 Z2466 108),Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z884,(R (R Z1842 u44 44) u52 52),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z368 71),Z3946,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1128,Z2117,Z3231⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4022 u100 100),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1322,Z2368,Z3446⟩,⟨⟨Z765,(R Z4105 u100 100),Z765,Z765⟩,Z1583,Z2560,Z3658⟩⟩,⟨⟨⟨Z178,Z3882,Z178,Z178⟩,Z982,(R u101 Z1899 101),(R u121 Z2944 121)⟩,⟨⟨Z444,Z3965,Z444,Z444⟩,(R u71 Z1167 71),(R (R u43 Z2193 43) u44 44),Z3267⟩,⟨⟨(R Z647 u69 69),(R Z4041 u27 27),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1470 u30 30),Z2385,Z3508⟩,⟨⟨Z788,Z4130,Z788,Z788⟩,Z1606,(R u37 Z2714 37),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z819 1),(R u37 (R u1 Z1672 1) 37),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z305 7),Z3910,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1072 u69 69),Z1957,(R u121 Z3143 121)⟩,⟨⟨Z478,(R Z3988 u84 84),Z478,Z478⟩,(R u120 Z1223 120),(R u101 Z2316 101),Z3339⟩,⟨⟨Z703,(R Z4067 u100 100),Z703,Z703⟩,Z1535,Z2445,Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R u1 Z45 1),(R u1 Z45 1)⟩,Z868,Z1737,(R u120 Z2834 120)⟩,⟨⟨Z334,(R Z3930 u115 115),Z334,Z334⟩,Z1111,(R u120 Z2057 120),Z3204⟩,⟨⟨(R Z514 u27 27),Z4007,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u121 Z1277 121),Z2346,Z3408⟩,⟨⟨(R u71 Z740 71),Z4089,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1555,(R u108 Z2479 108),Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z912 u84 84) u114 114),(R u37 Z1874 37),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z392 1),Z3950,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1137 7),(R (R Z2138 u44 44) u58 58),Z3235⟩,⟨⟨(R Z593 u92 92),Z4027,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1338 u92 92) u122 122),Z2372,Z3454⟩,⟨⟨Z771,(R Z4112 u100 100),Z771,Z771⟩,Z1588,(R Z2566 u58 58),Z3665⟩⟩,⟨⟨⟨Z261,Z3886,Z261,Z261⟩,(R (R Z995 u28 28) u52 52),(R u37 Z1906 37),(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨Z451,Z3969,Z451,Z451⟩,(R u71 Z1174 71),(R u124 (R u108 Z2265 108) 124),Z3317⟩,⟨⟨Z659,(R Z4048 u27 27),Z659,Z659⟩,Z1489,(R u43 Z2394 43),Z3514⟩,⟨⟨Z796,(R Z4135 u115 115),Z796,Z796⟩,Z1626,(R u101 Z2729 101),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,Z833,(R u101 (R u65 Z1703 65) 101),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z316 7),(R Z3915 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1080,(R u37 (R u7 Z1973 7) 37),Z3155⟩,⟨⟨Z482,(R (R Z3993 u84 84) u114 114),Z482,Z482⟩,Z1235,Z2330,Z3372⟩,⟨⟨(R u7 Z710 7),Z4072,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1539,(R Z2456 u44 44),Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,Z876,(R (R Z1762 u100 100) u114 114),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R u7 Z341 7),Z3938,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1119,(R u57 Z2070 57),(R Z3209 u122 122)⟩,⟨⟨(R Z541 u107 107),(R Z4012 u115 115),(R Z541 u107 107),(R Z541 u107 107)⟩,Z1288,Z2351,Z3432⟩,⟨⟨(R u71 Z748 71),(R Z4093 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1563,(R u57 Z2493 57),Z3635⟩⟩,⟨⟨⟨Z155,Z3874,Z155,Z155⟩,Z917,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z415 65),(R Z3955 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1146 7),(R (R Z2143 u44 44) u58 58),Z3252⟩,⟨⟨Z609,Z4033,Z609,Z609⟩,(R (R Z1389 u92 92) u123 123),Z2376,Z3464⟩,⟨⟨Z775,Z4118,Z775,Z775⟩,Z1592,(R Z2618 u52 52),Z3689⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3898,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1028,(R u37 Z1911 37),(R u57 Z3111 57)⟩,⟨⟨Z455,(R Z3974 u114 114),Z455,Z455⟩,Z1184,(R u37 Z2278 37),Z3321⟩,⟨⟨(R Z678 u30 30),Z4052,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1496,Z2411,Z3528⟩,⟨⟨Z801,(R Z4148 u115 115),Z801,Z801⟩,(R Z1630 u30 30),(R u101 Z2742 101),Z3733⟩⟩⟩,⟨⟨⟨⟨Z35,Z3782,Z35,Z35⟩,(R u65 Z847 65),Z1724,(R Z2804 u114 114)⟩,⟨⟨(R u71 Z321 71),Z3920,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1097 u30 30),(R u101 (R u71 Z2000 71) 101),(R Z3179 u58 58)⟩,⟨⟨Z486,Z3999,Z486,Z486⟩,(R u57 Z1253 57),Z2336,Z3382⟩,⟨⟨(R u7 Z720 7),Z4078,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1543,(R Z2460 u44 44),Z3611⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,Z880,Z1822,(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨Z360,Z3942,Z360,Z360⟩,Z1124,(R u121 Z2096 121),Z3218⟩,⟨⟨Z551,Z4018,Z551,Z551⟩,(R (R Z1312 u28 28) u58 58),Z2361,Z3437⟩,⟨⟨Z759,Z4101,Z759,Z759⟩,(R Z1579 u27 27),(R u121 Z2532 121),Z3652⟩⟩,⟨⟨⟨Z159,Z3878,Z159,Z159⟩,(R Z943 u27 27),(R u101 Z1892 101),(R u121 Z2940 121)⟩,⟨⟨Z436,Z3961,Z436,Z436⟩,(R u71 Z1158 71),(R u108 Z2158 108),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z628,(R Z4037 u27 27),Z628,Z628⟩,(R Z1393 u123 123),Z2380,Z3486⟩,⟨⟨Z780,(R Z4122 u115 115),Z780,Z780⟩,Z1598,(R u37 Z2703 37),Z3707⟩⟩,⟨⟨⟨Z287,Z3902,Z287,Z287⟩,(R Z1044 u5 5),(R u101 Z1932 101),(R u57 Z3118 57)⟩,⟨⟨Z459,(R Z3980 u84 84),Z459,Z459⟩,Z1196,(R u37 Z2291 37),Z3325⟩,⟨⟨Z688,Z4056,Z688,Z688⟩,Z1527,Z2432,Z3536⟩,⟨⟨Z805,(R Z4156 u114 114),Z805,Z805⟩,Z1635,Z2758,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z811,(R (R Z1658 u92 92) u128 128),Z2772⟩,⟨⟨(R Z296 u69 69),Z3907,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1064,(R u101 Z1939 101),(R u121 Z3137 121)⟩,⟨⟨Z473,(R Z3985 u84 84),Z473,Z473⟩,(R u120 Z1212 120),(R u101 Z2310 101),Z3335⟩,⟨⟨Z700,Z4064,Z700,Z700⟩,Z1532,Z2439,Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R u1 Z42 1),(R u1 Z42 1)⟩,Z864,Z1732,Z2824⟩,⟨⟨(R u71 Z331 71),(R Z3927 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1106,(R Z2035 u56 56),Z3192⟩,⟨⟨(R u43 Z497 43),Z4004,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u121 Z1271 121),Z2343,Z3390⟩,⟨⟨(R u71 Z733 71),Z4084,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1550,(R u108 Z2468 108),Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z887,(R (R Z1843 u44 44) u52 52),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z369 71),Z3947,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1129,Z2122,Z3232⟩,⟨⟨(R u108 Z576 108),Z4023,(R u108 Z576 108),(R u108 Z576 108)⟩,Z1331,Z2369,Z3449⟩,⟨⟨Z768,(R Z4107 u100 100),Z768,Z768⟩,Z1584,(R (R Z2562 u52 52) u58 58),Z3660⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3883,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R Z991 u28 28),(R u101 Z1901 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z446,Z3966,Z446,Z446⟩,(R u71 Z1169 71),(R (R u43 Z2194 43) u44 44),Z3268⟩,⟨⟨(R Z651 u69 69),(R Z4043 u27 27),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1472 u30 30),(R u43 Z2388 43),Z3509⟩,⟨⟨Z790,Z4131,Z790,Z790⟩,Z1614,(R u37 Z2716 37),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z823 1),(R u37 (R u1 Z1677 1) 37),(R u120 Z2781 120)⟩,⟨⟨(R u7 Z306 7),Z3912,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1073 u69 69),Z1958,(R u121 Z3144 121)⟩,⟨⟨Z479,(R Z3989 u84 84),Z479,Z479⟩,(R u120 Z1224 120),(R u101 Z2317 101),Z3341⟩,⟨⟨Z704,Z4068,Z704,Z704⟩,Z1536,Z2450,Z3589⟩⟩,⟨⟨⟨Z61,Z3808,Z61,Z61⟩,Z869,Z1756,(R u120 Z2836 120)⟩,⟨⟨(R u7 Z335 7),Z3935,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1113,(R Z2059 u100 100),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z522,Z4008,Z522,Z522⟩,(R u121 Z1279 121),Z2347,Z3424⟩,⟨⟨(R u71 Z742 71),Z4090,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1556,(R Z2485 u128 128),Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z913 u84 84) u114 114),(R u37 Z1879 37),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z395 1),Z3951,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1139 7),(R (R Z2140 u44 44) u58 58),Z3236⟩,⟨⟨Z599,(R Z4028 u114 114),Z599,Z599⟩,(R Z1339 u122 122),Z2373,Z3456⟩,⟨⟨Z772,(R Z4113 u100 100),Z772,Z772⟩,Z1589,(R (R Z2567 u52 52) u58 58),Z3666⟩⟩,⟨⟨⟨Z262,Z3895,Z262,Z262⟩,(R (R Z996 u28 28) u52 52),(R u37 Z1907 37),Z3105⟩,⟨⟨Z452,Z3970,Z452,Z452⟩,(R u71 Z1175 71),(R u124 (R u108 Z2268 108) 124),Z3318⟩,⟨⟨(R Z673 u30 30),(R Z4049 u27 27),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1493,(R u43 Z2395 43),Z3515⟩,⟨⟨Z798,Z4138,Z798,Z798⟩,(R (R Z1627 u28 28) u30 30),(R u101 Z2732 101),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z840 65),(R u101 (R u65 Z1704 65) 101),(R u120 Z2794 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3916 u100 100),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1086,(R u37 (R u7 Z1974 7) 37),Z3158⟩,⟨⟨Z483,(R (R Z3994 u84 84) u115 115),Z483,Z483⟩,(R u57 Z1242 57),Z2332,Z3373⟩,⟨⟨(R u7 Z713 7),(R Z4073 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1540,(R Z2457 u44 44),Z3608⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,Z877,(R u43 Z1773 43),(R u120 Z2888 120)⟩,⟨⟨(R u7 Z342 7),Z3939,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1120,(R u57 Z2074 57),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z546,Z4015,Z546,Z546⟩,(R (R Z1309 u28 28) u30 30),Z2353,Z3433⟩,⟨⟨(R u71 Z749 71),(R Z4094 u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1568,(R u57 Z2497 57),Z3641⟩⟩,⟨⟨⟨Z156,Z3875,Z156,Z156⟩,Z921,(R u101 Z1889 101),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z418 65),Z3958,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1148 7),(R u108 Z2144 108),Z3253⟩,⟨⟨Z611,(R Z4034 u27 27),Z611,Z611⟩,(R (R Z1390 u92 92) u123 123),Z2377,Z3469⟩,⟨⟨Z776,Z4119,Z776,Z776⟩,Z1594,(R Z2619 u52 52),Z3690⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3899 u84 84),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1032,(R u37 Z1912 37),(R u57 Z3112 57)⟩,⟨⟨Z456,(R Z3975 u115 115),Z456,Z456⟩,Z1187,(R u37 Z2281 37),Z3322⟩,⟨⟨Z681,(R Z4053 u100 100),Z681,Z681⟩,Z1497,Z2418,Z3530⟩,⟨⟨Z802,Z4151,Z802,Z802⟩,(R Z1631 u28 28),(R u101 Z2746 101),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3783,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z849 65),Z1726,Z2806⟩,⟨⟨(R u71 Z322 71),Z3921,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1098 u30 30),Z2011,(R (R Z3180 u30 30) u58 58)⟩,⟨⟨Z487,(R Z4000 u27 27),Z487,Z487⟩,(R u57 Z1254 57),Z2339,Z3384⟩,⟨⟨(R u7 Z722 7),(R Z4079 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1544,(R Z2461 u44 44),Z3612⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,Z881,Z1825,(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R u71 Z362 71),(R Z3943 u27 27),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1125,(R u121 Z2100 121),Z3219⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4019,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R Z1313 u30 30) u58 58),Z2362,Z3439⟩,⟨⟨Z761,Z4102,Z761,Z761⟩,Z1580,(R (R Z2537 u114 114) u115 115),Z3653⟩⟩,⟨⟨⟨Z160,Z3879,Z160,Z160⟩,(R (R Z966 u84 84) u115 115),(R u101 Z1895 101),(R u121 Z2941 121)⟩,⟨⟨Z440,Z3962,Z440,Z440⟩,(R u71 Z1161 71),(R Z2168 u122 122),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z631,(R (R Z4038 u27 27) u100 100),Z631,Z631⟩,Z1447,Z2381,Z3488⟩,⟨⟨Z782,(R Z4123 u115 115),Z782,Z782⟩,Z1600,(R u37 Z2706 37),Z3708⟩⟩,⟨⟨⟨Z288,Z3903,Z288,Z288⟩,(R Z1049 u5 5),(R u101 Z1933 101),(R u57 Z3123 57)⟩,⟨⟨Z460,(R Z3981 u84 84),Z460,Z460⟩,Z1199,(R u37 Z2294 37),Z3327⟩,⟨⟨Z691,Z4058,Z691,Z691⟩,Z1528,(R Z2434 u107 107),Z3550⟩,⟨⟨Z806,(R Z4157 u114 114),Z806,Z806⟩,(R (R Z1654 u92 92) u128 128),Z2760,Z3753⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717801 ok1717801)
