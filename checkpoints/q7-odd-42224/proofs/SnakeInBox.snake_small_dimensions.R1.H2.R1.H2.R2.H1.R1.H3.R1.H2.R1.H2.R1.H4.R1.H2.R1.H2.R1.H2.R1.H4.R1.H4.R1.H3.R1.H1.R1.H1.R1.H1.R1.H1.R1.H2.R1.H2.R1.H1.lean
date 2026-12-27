import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (lf 11208532131) (lf 35738356244535) (lf 61029808365607)) (node (node (lf 2214731789) (lf 3293521) (lf 2214731789) (lf 2214731789)) (lf 819750800968704162) (lf 127556637982856) (lf 110016824881924623630434348)) (node (node (lf 7822122132367603810436) (lf 3375485) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228243495) (lf 120960574963860) (lf 13651140118577370775602)) (node (lf 14832345237) (lf 12282388643) (lf 9298154428528259072156) (lf 3195139))) (node (node (node (lf 4630814725) (lf 3440941) (lf 4630814725) (lf 4630814725)) (lf 29139809902597) (lf 96111964126363120197550110) (lf 62129454243941)) (node (node (lf 1543675923) (lf 3342685) (lf 1543675923) (lf 1543675923)) (lf 97318121824421) (lf 6241755205) (lf 9298226494919463764140)) (node (node (lf 12282175639) (lf 116558433779736) (lf 12282175639) (lf 12282175639)) (lf 26941189365801) (lf 6241869907) (lf 2023655)) (node (lf 10671579287) (lf 30239992635415) (lf 12986944728738600517664) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3473719) (lf 22541666230281) (lf 22541666230281)) (lf 125905692598437) (lf 175926222913568) (lf 7449976939)) (node (node (lf 46730922074131) (lf 3457381) (lf 46730922074131) (lf 46730922074131)) (lf 32438747488291) (lf 53331750395921) (lf 131407344877742)) (node (node (lf 84122774184073) (lf 105564659515436) (lf 84122774184073) (lf 84122774184073)) (lf 91882494649641645491191848) (lf 68725987057755) (lf 16846250171)) (node (lf 35736342732817) (lf 1531963) (lf 13060772241828668530722) (lf 3457297))) (node (node (node (lf 42333143965709) (lf 3227973) (lf 42333143965709) (lf 42333143965709)) (lf 30239724199971) (lf 13758931077) (lf 68727060930667)) (node (node (lf 99516071190675) (lf 3309935) (lf 99516071190675) (lf 99516071190675)) (lf 90673421184014633310388236) (lf 1745107) (lf 9445818464107210014928)) (node (node (lf 87421711769747) (lf 131954281152576) (lf 87421711769747) (lf 87421711769747)) (lf 8855301943827497320592) (lf 123709890978005) (lf 7986733119)) (node (lf 106113677893777) (lf 12550774941) (lf 59930162274341) (lf 3244315)))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1204357) (lf 1204357)) (lf 15235080355) (lf 35738356211759) (lf 108203214782563847118569510)) (node (node (lf 3288473609) (lf 3277139) (lf 3288473609) (lf 3288473609)) (lf 26940786663461) (lf 876621) (lf 139104127639781)) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (lf 11879702699) (lf 14161600663) (lf 2023603)) (node (lf 6375612447) (lf 1482805) (lf 6510338079) (lf 3260675))) (node (node (node (lf 11074084997) (lf 3178801) (lf 11074084997) (lf 11074084997)) (lf 55528894341157) (lf 106115691372719) (lf 1621357445551800420)) (node (node (lf 1812127763) (lf 3293535) (lf 1812127763) (lf 1812127763)) (lf 792726454291169416) (lf 7315496973) (lf 7584211047)) (node (node (lf 12282224791) (lf 123155772080156) (lf 12282224791) (lf 12282224791)) (lf 62126769446959) (lf 14967087323) (lf 1024123)) (node (lf 14966579351) (lf 11437512784544503578662) (lf 141302345474209) (lf 3227913))) (node (node (node (lf 92918464454789) (lf 3440955) (lf 92918464454789) (lf 92918464454789)) (lf 99517413499013) (lf 12953460897) (lf 109412288176133265261609002)) (node (node (lf 15944596496389) (lf 3408231) (lf 15944596496389) (lf 15944596496389)) (lf 129205167038635) (lf 1513271052884082704) (lf 62129856716849)) (node (node (lf 87971199107220) (lf 100067638165556) (lf 87971199107220) (lf 87971199107220)) (lf 106114751783081) (lf 68725718605853) (lf 208915598884972)) (node (lf 53330676293657) (lf 11585104751532957909018) (lf 15772475619) (lf 3195157))) (node (node (node (lf 9887797121270329483268) (lf 3260743) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10847144907794660253730) (lf 125908377247941) (lf 68726792478765)) (node (node (lf 117110136283283) (lf 3441009) (lf 117110136283283) (lf 117110136283283)) (lf 11611234469) (lf 1728659) (lf 9445818464106941382832)) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (lf 3557187619) (lf 121510733455517) (lf 1720442135784439870)) (node (lf 123705863905425) (lf 12953493661) (lf 13134550210374361710628) (lf 3391773)))) (node (node (node (node (lf 1089541) (lf 3457321) (lf 1089541) (lf 1089541)) (lf 29139809902627) (lf 4362592287) (lf 131407143297191)) (node (node (lf 5436219409) (lf 3424597) (lf 5436219409) (lf 5436219409)) (lf 57727112241161) (lf 1925325) (lf 132507057823917)) (node (node (lf 30238650327059) (lf 3383707) (lf 30238650327059) (lf 30238650327059)) (lf 11745452199) (lf 135254024700054) (lf 1859795)) (node (lf 4228112407) (lf 1387137825643986964) (lf 15101321375) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3391797) (lf 11074183301) (lf 11074183301)) (lf 95119098552483) (lf 864796144299262110) (lf 16175145191)) (node (node (lf 10403094675) (lf 3408225) (lf 10403094675) (lf 10403094675)) (lf 1044931881915957384) (lf 14832738501) (lf 7449960495)) (node (node (lf 48930482233367) (lf 105564391079976) (lf 48930482233367) (lf 48930482233367)) (lf 35737416605713) (lf 14967070931) (lf 1007723)) (node (lf 18144022470681) (lf 93696104730988573316399126) (lf 9445746397716005126304) (lf 3326221))) (node (node (node (lf 11342520453) (lf 3375425) (lf 11342520453) (lf 11342520453)) (lf 6641602578041397330052) (lf 55531042086981) (lf 15906726059)) (node (node (lf 46730922074117) (lf 3211625) (lf 46730922074117) (lf 46730922074117)) (lf 1053944578930204834) (lf 16175079633) (lf 13577312605488510795824)) (node (node (lf 1269787) (lf 125356405981236) (lf 1269787) (lf 1269787)) (lf 97318390276241) (lf 68725987057741) (lf 208915598770268)) (node (lf 106113677910173) (lf 9224227823600260169882) (lf 1876069) (lf 3277079))) (node (node (node (lf 385055) (lf 3244363) (lf 385055) (lf 385055)) (lf 127004935774371) (lf 2670663) (lf 68727060930637)) (node (node (lf 99516071190661) (lf 3391859) (lf 99516071190661) (lf 99516071190661)) (lf 15906250925) (lf 51132995624981) (lf 974931)) (node (node (lf 15944730714125) (lf 126459138850916) (lf 15944730714125) (lf 15944730714125)) (lf 3691405331) (lf 139103322218701) (lf 141304224686305)) (node (lf 8264866511433774596240) (lf 16980123805) (lf 125909316706469) (lf 3522845)))) (node (node (node (node (lf 4630585349) (lf 3309867) (lf 4630585349) (lf 4630585349)) (lf 55528894275619) (lf 4228341807) (lf 9076843046387410583718)) (node (node (lf 11879587985) (lf 3211609) (lf 11879587985) (lf 11879587985)) (lf 89464347790445215167578120) (lf 5436448837) (lf 139104127590605)) (node (node (lf 100615582834835) (lf 3539327) (lf 100615582834835) (lf 100615582834835)) (lf 16040452263) (lf 189121973354520) (lf 2023543)) (node (lf 10805829787) (lf 99517816152213) (lf 53332690051161) (lf 3457285))) (node (node (node (lf 1122313) (lf 3522869) (lf 1122313) (lf 1122313)) (lf 125905692565667) (lf 175926223028272) (lf 132506789388457)) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32438747504683) (lf 15906480269) (lf 132507192090799)) (node (node (lf 10330320810210796666888) (lf 1376296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 62126769446953) (lf 16846119067) (lf 8255135803)) (node (lf 53330676293663) (lf 1107989974220161174) (lf 7181475939) (lf 3260687))) (node (node (node (lf 11342651529) (lf 3506497) (lf 11342651529) (lf 11342651529)) (lf 56627600613411) (lf 1459212463857246212) (lf 15772442795)) (node (node (lf 46732801187861) (lf 3211631) (lf 46732801187861) (lf 46732801187861)) (lf 59926403964965) (lf 1728595) (lf 141303419363565)) (node (node (lf 50029859659795) (lf 138550679928886) (lf 50029859659795) (lf 50029859659795)) (lf 132504104607913) (lf 51132995575837) (lf 17249050861)) (node (lf 123708011454623) (lf 16980123835) (lf 55531981545509) (lf 3490073))) (node (node (node (lf 1433759) (lf 3490125) (lf 1433759) (lf 1433759)) (lf 100617059360931) (lf 15637995657) (lf 68726792429613)) (node (node (lf 117108525670533) (lf 3252619) (lf 117108525670533) (lf 117108525670533)) (lf 4228259887) (lf 12544182333624451366932) (lf 1007667)) (node (node (lf 10478164980977407000588) (lf 1884262) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12550840499) (lf 139103053717661) (lf 141304157569216)) (node (lf 2885984291) (lf 16979959965) (lf 1062975421309026468) (lf 3244321))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 286725) (lf 286725)) (lf 11476967587) (lf 35738356244527) (lf 108203214782563847118798918)) (node (node (lf 3288473613) (lf 3342673) (lf 3288473613) (lf 3288473613)) (lf 1035923583082487970) (lf 127557309087880) (lf 132507057873125)) (node (node (lf 7822230220957885309074) (lf 3391869) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 7449468967) (lf 117112082825364) (lf 2056439)) (node (lf 2214846491) (lf 12282388627) (lf 9298167940976408625308) (lf 3219847))) (node (node (node (lf 78582687194285503361908741) (lf 3457325) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894308389) (lf 106115691405495) (lf 57731273498665)) (node (node (lf 1812111379) (lf 3211615) (lf 1812111379) (lf 1812111379)) (lf 92919941079177) (lf 7315497029) (lf 1957999)) (node (node (lf 100615985488019) (lf 125354526933016) (lf 100615985488019) (lf 100615985488019)) (lf 35737416622125) (lf 6241869851) (lf 16577781943)) (node (lf 12819095707) (lf 34638307581975) (lf 12986944728738332016672) (lf 3383707))) (node (node (node (lf 1188963496839159812) (lf 3522871) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 99517145063557) (lf 12953575601) (lf 7315742819)) (node (node (lf 29139004465171) (lf 3506533) (lf 29139004465171) (lf 29139004465171)) (lf 10994520702001000833058) (lf 62127843418129) (lf 1974385)) (node (node (lf 88520954912905) (lf 125355869110316) (lf 88520954912905) (lf 88520954912905)) (lf 91882494582086001678942224) (lf 53332555816989) (lf 16846119099)) (node (lf 53330676293661) (lf 34638576050203) (lf 15504023779) (lf 3490065))) (node (node (node (lf 24740957888517) (lf 3342661) (lf 24740957888517) (lf 24740957888517)) (lf 56628540137507) (lf 15369674949) (lf 62129722712109)) (node (node (lf 117108257235091) (lf 3342703) (lf 117108257235091) (lf 117108257235091)) (lf 11068532857727317475340) (lf 14698586323) (lf 9445818464107210014896)) (node (node (lf 837756402579759250) (lf 1572928) (lf 837756402579759250) (lf 837756402579759250)) (lf 1466419) (lf 139103322218715) (lf 7449862207)) (node (lf 123705863938193) (lf 16980074669) (lf 13134568226422340206660) (lf 3277083)))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 1335429) (lf 1335429)) (lf 8338730055520019054755) (lf 35738356211743) (lf 108203214782563297027211302)) (node (node (lf 5435957257) (lf 3342675) (lf 5435957257) (lf 5435957257)) (lf 57727112241189) (lf 876635) (lf 130307900350637)) (node (node (lf 17044108140563) (lf 3506557) (lf 17044108140563) (lf 17044108140563)) (lf 11879702695) (lf 135254830104774) (lf 2056419)) (node (lf 2080595991) (lf 1387137825643986964) (lf 1576312652513886238) (lf 3285391))) (node (node (node (lf 13221568645) (lf 3211569) (lf 13221568645) (lf 13221568645)) (lf 55528357404677) (lf 106115691372703) (lf 132506789404901)) (node (node (lf 5570224147) (lf 3318163) (lf 5570224147) (lf 5570224147)) (lf 1044931881915957412) (lf 100344827939109294114897932) (lf 62129856897071)) (node (node (lf 819742003801809042) (lf 1277980) (lf 819742003801809042) (lf 819742003801809042)) (lf 35737416605737) (lf 14832853203) (lf 8389615723)) (node (lf 14966841503) (lf 11437512784544503578646) (lf 1153045214564942032) (lf 3326217))) (node (node (node (lf 9731907717) (lf 3522875) (lf 9731907717) (lf 9731907717)) (lf 125906229502117) (lf 17248559265) (lf 16040960235)) (node (node (lf 29139004497941) (lf 3424615) (lf 29139004497941) (lf 29139004497941)) (lf 837765199746654370) (lf 15101206733) (lf 62129722499121)) (node (node (lf 84122707067016) (lf 105565196386356) (lf 84122707067016) (lf 84122707067016)) (lf 132503030849705) (lf 53332555767885) (lf 208915598884956)) (node (lf 53330676293649) (lf 11585104749883086422042) (lf 15504007331) (lf 3162391))) (node (node (node (lf 918828892453707908) (lf 3342663) (lf 918828892453707908) (lf 918828892453707908)) (lf 10847144912193109418018) (lf 125908377182341) (lf 68727060930661)) (node (node (lf 86321931657349) (lf 3457393) (lf 86321931657349) (lf 86321931657349)) (lf 15906218155) (lf 14698569875) (lf 9445818463007429755056)) (node (node (lf 18143888236565) (lf 1736788) (lf 18143888236565) (lf 18143888236565)) (lf 3557187603) (lf 123709890928845) (lf 1720442135247568958)) (node (lf 123708011454617) (lf 16980123829) (lf 13134568224772871192612) (lf 3440925)))) (node (node (node (node (lf 872488965) (lf 3522857) (lf 872488965) (lf 872488965)) (lf 55528088969251) (lf 34638576148527) (lf 9076870068535266394310)) (node (node (lf 82209907429036952849055752) (lf 3490133) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26940786647049) (lf 1925339) (lf 139104396091597)) (node (node (lf 10256632915856673923090) (lf 3408255) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12819226795) (lf 135254830006422) (lf 1859763)) (node (lf 6375596055) (lf 1387137825643986964) (lf 14967070879) (lf 3416479))) (node (node (node (lf 13221666949) (lf 3424565) (lf 13221666949) (lf 13221666949)) (lf 99517145063587) (lf 1581121) (lf 132506789404841)) (node (node (lf 12013707411) (lf 3440993) (lf 12013707411) (lf 12013707411)) (lf 1044931881915941000) (lf 15906480325) (lf 7449927727)) (node (node (lf 48929945346057) (lf 116559507521576) (lf 48929945346057) (lf 48929945346057)) (lf 62126769446957) (lf 16846151899) (lf 1007707)) (node (lf 35736342749213) (lf 105015642742935) (lf 1153045214564843680) (lf 3162383))) (node (node (node (lf 92919001391241) (lf 3408193) (lf 92919001391241) (lf 92919001391241)) (lf 8412526040113556504708) (lf 46734412128261) (lf 16040943843)) (node (node (lf 46732801155093) (lf 3359083) (lf 46732801155093) (lf 46732801155093)) (lf 1417261) (lf 15101206673) (lf 13577312605488242360368)) (node (node (lf 32437673631771) (lf 131953475846196) (lf 32437673631771) (lf 32437673631771)) (lf 132503030833321) (lf 53332555702301) (lf 17249050875)) (node (lf 123705863954589) (lf 12953542837) (lf 57731139264581) (lf 3326231))) (node (node (node (lf 148437157003280) (lf 3260747) (lf 148437157003280) (lf 148437157003280)) (lf 100617059377319) (lf 1892551) (lf 68727060930605)) (node (node (lf 117108257235077) (lf 3424627) (lf 117108257235077) (lf 117108257235077)) (lf 1433647) (lf 51133264076869) (lf 974899)) (node (node (lf 51129237069837) (lf 131956697071716) (lf 51129237069837) (lf 51129237069837)) (lf 3959840803) (lf 139103322218653) (lf 141304224686273)) (node (lf 8265006124671624773776) (lf 12148121757) (lf 1062977070778040516) (lf 3440927)))) (node (node (node (node (lf 4630618117) (lf 3326251) (lf 4630618117) (lf 4630618117)) (lf 29140078370853) (lf 4228341791) (lf 9076870068535266164902)) (node (node (lf 14027071633) (lf 3227993) (lf 14027071633) (lf 14027071633)) (lf 10920940888539839889416) (lf 6241787981) (lf 139104127590573)) (node (node (lf 10268893331) (lf 92369177608216) (lf 10268893331) (lf 10268893331)) (lf 16040583343) (lf 189122443157528) (lf 974951)) (node (lf 10805829783) (lf 12148056213) (lf 53332690018385) (lf 3482023))) (node (node (node (lf 13745036271621) (lf 3359031) (lf 13745036271621) (lf 13745036271621)) (lf 125906229436579) (lf 175926223028256) (lf 15638241449)) (node (node (lf 1220629) (lf 3375461) (lf 1220629) (lf 1220629)) (lf 32438613270563) (lf 8707854109071898083468) (lf 132507192058031)) (node (node (lf 84628054144109948558278664) (lf 98967589650476) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 62125695639569) (lf 9224371956933029675162) (lf 16980599019)) (node (lf 18143888220177) (lf 1107986125593821334) (lf 6778806307) (lf 3293455))) (node (node (node (lf 756688309946753156) (lf 3522881) (lf 756688309946753156) (lf 756688309946753156)) (lf 30239724216359) (lf 1459221259950268420) (lf 9224444023324234498218)) (node (node (lf 46732801122309) (lf 3244399) (lf 46732801122309) (lf 46732801122309)) (lf 59926403964941) (lf 6107603027) (lf 132507192107217)) (node (node (lf 10404368998033204142098) (lf 1523770) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 132503030800529) (lf 68725718556701) (lf 17249050845)) (node (lf 88521223381137) (lf 12550840493) (lf 59930430971973) (lf 3522841))) (node (node (node (lf 11678236816) (lf 3178833) (lf 11678236816) (lf 11678236816)) (lf 127005338427555) (lf 127557309087940) (lf 59930162339885)) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (lf 7449485359) (lf 12544200348022960848916) (lf 811091)) (node (node (lf 10478164982626875768844) (lf 1966192) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12148170915) (lf 8265136760400524181660) (lf 141304157438144)) (node (lf 2886000675) (lf 864793395117523100) (lf 1062977070777794724) (lf 3359011))))) (node (node (node (node (node (lf 286739) (lf 3260711) (lf 286739) (lf 286739)) (lf 12013838499) (lf 35738356244511) (lf 108203214782563847118798886)) (node (node (lf 5435957261) (lf 3195219) (lf 5435957261) (lf 5435957261)) (lf 1035927981531652258) (lf 127557309071496) (lf 139104396091627)) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449600047) (lf 990909030104334484) (lf 2023651)) (node (lf 2214846487) (lf 12550824099) (lf 1826911) (lf 3227907))) (node (node (node (lf 9463472261) (lf 3522861) (lf 9463472261) (lf 9463472261)) (lf 55528088969221) (lf 106115691405487) (lf 62129454243881)) (node (node (lf 3422724115) (lf 3244383) (lf 3422724115) (lf 3422724115)) (lf 128104447402149) (lf 5167947789) (lf 62129856929895)) (node (node (lf 10671546515) (lf 126454038577176) (lf 10671546515) (lf 10671546515)) (lf 35737416622121) (lf 6376087579) (lf 2023607)) (node (lf 14966579355) (lf 65424633159703) (lf 12986944727638820388896) (lf 3178761))) (node (node (node (lf 1188972292932182020) (lf 3359035) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 125906229469349) (lf 12953575585) (lf 7315742763)) (node (node (lf 46731190509587) (lf 3539301) (lf 46731190509587) (lf 46731190509587)) (lf 10994736874783114616866) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 720660063086346376) (lf 131952938975276) (lf 720660063086346376) (lf 720660063086346376)) (lf 91882494649641645491191824) (lf 68725718605909) (lf 2072701)) (node (lf 35736342700049) (lf 67623924883483) (lf 15772459235) (lf 3358995))) (node (node (node (lf 42334217805837) (lf 3211591) (lf 42334217805837) (lf 42334217805837)) (lf 56628540203047) (lf 14295801989) (lf 68726792478821)) (node (node (lf 99516339626131) (lf 3375473) (lf 99516339626131) (lf 99516339626131)) (lf 11068532859376786243596) (lf 14295916691) (lf 8892402629997261095088)) (node (node (lf 981871590655615122) (lf 138551351017536) (lf 981871590655615122) (lf 981871590655615122)) (lf 3691421747) (lf 123709890977949) (lf 1720442135784570974)) (node (lf 123708011454621) (lf 16980074653) (lf 13134568226422340206628) (lf 3326235)))) (node (node (node (node (lf 1335443) (lf 3408169) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 4362592311) (lf 131407143526567)) (node (node (lf 3288604689) (lf 3375445) (lf 3288604689) (lf 3288604689)) (lf 26940786663433) (lf 181426532859980) (lf 139104396091621)) (node (node (lf 30238247673875) (lf 3539325) (lf 30238247673875) (lf 30238247673875)) (lf 12819243183) (lf 122059885166742) (lf 2056403)) (node (lf 4228112411) (lf 169328347856932) (lf 15101321435) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3309873) (lf 11074117765) (lf 11074117765)) (lf 55528894275589) (lf 105015911309487) (lf 15638257893)) (node (node (lf 82814444134824463330082835) (lf 3342687) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8560081976655523119240) (lf 14027432133) (lf 7584210991)) (node (node (lf 1253401) (lf 94569274638376) (lf 1253401) (lf 1253401)) (lf 26941055115281) (lf 16846135515) (lf 8389615707)) (node (lf 8191210140627843104918) (lf 11437512780695877238806) (lf 1013431976714698912) (lf 3178765))) (node (node (node (lf 92919001325701) (lf 3244351) (lf 92919001325701) (lf 92919001325701)) (lf 125905692565637) (lf 1153027620231053472) (lf 15906726115)) (node (node (lf 46731190542357) (lf 3457383) (lf 46731190542357) (lf 46731190542357)) (lf 1053937981860438178) (lf 16174948557) (lf 13577312605488510992464)) (node (node (lf 87971199107208) (lf 116560312827956) (lf 87971199107208) (lf 87971199107208)) (lf 132504104607919) (lf 68725987057749) (lf 1711436586065690716)) (node (lf 87046200935750735069642768) (lf 94905178124557991190806554) (lf 15772442787) (lf 3211543))) (node (node (node (lf 253969) (lf 3162443) (lf 253969) (lf 253969)) (lf 96218610196643) (lf 1026937276964839556) (lf 62129722662989)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (lf 11879686309) (lf 1744981) (lf 1007735)) (node (node (lf 18143888236557) (lf 125359358771296) (lf 18143888236557) (lf 18143888236557)) (lf 3959873587) (lf 139103322218709) (lf 1720439936224313406)) (node (lf 123708011454609) (lf 12953428125) (lf 13134568226422339960868) (lf 3473693)))) (node (node (node (node (lf 1409359877) (lf 3195179) (lf 1409359877) (lf 1409359877)) (lf 29140078338083) (lf 34638576148511) (lf 9076870068535266394278)) (node (node (lf 10805715081) (lf 3539285) (lf 10805715081) (lf 10805715081)) (lf 10920688686960707141640) (lf 15705260236) (lf 139104396091565)) (node (node (lf 1252017190694215698) (lf 3441023) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 16040452267) (lf 1108007568218308758) (lf 1728691)) (node (lf 6375858207) (lf 169328347742228) (lf 123160269373598) (lf 3424517))) (node (node (node (lf 13221798021) (lf 3473717) (lf 13221798021) (lf 13221798021)) (lf 125905424130211) (lf 35738356162593) (lf 15638257833)) (node (node (lf 14161191059) (lf 3490145) (lf 14161191059) (lf 14161191059)) (lf 1400875) (lf 13758931085) (lf 13503521126143666995246)) (node (node (lf 48930482233365) (lf 123156577386536) (lf 48930482233365) (lf 48930482233365)) (lf 62125695672337) (lf 14967070875) (lf 1007675)) (node (lf 35736342749209) (lf 855784546461073558) (lf 1153045214430625952) (lf 3211535))) (node (node (node (lf 10268844169) (lf 3440961) (lf 10268844169) (lf 10268844169)) (lf 1368103) (lf 55530505150469) (lf 16846282987)) (node (node (lf 29139004465157) (lf 3441003) (lf 29139004465157) (lf 29139004465157)) (lf 26941055131685) (lf 16174948497) (lf 13577312604388730732592)) (node (node (lf 32437539397651) (lf 1474612) (lf 32437539397651) (lf 32437539397651)) (lf 132504104607917) (lf 68725987057693) (lf 16980599021)) (node (lf 106113677910169) (lf 12953542829) (lf 59930162520133) (lf 3408153))) (node (node (node (lf 1302673) (lf 3293515) (lf 1302673) (lf 1302673)) (lf 127005338443943) (lf 13356277897) (lf 62129722466349)) (node (node (lf 117110136316053) (lf 3473779) (lf 117110136316053) (lf 117110136316053)) (lf 3288719403) (lf 12544200349672429731908) (lf 1007715)) (node (node (lf 10477894764999764770828) (lf 1867876) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 3959840787) (lf 139103053717709) (lf 141304224555201)) (node (lf 1335331) (lf 16980025517) (lf 1062977070778040484) (lf 3522847)))) (node (node (node (node (lf 2483200005) (lf 3375405) (lf 2483200005) (lf 2483200005)) (lf 24741763391493) (lf 4228309039) (lf 9076870067985174806694)) (node (node (lf 7674638256168252833928) (lf 3359067) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10920940892388331929608) (lf 7315529805) (lf 130307497500845)) (node (node (lf 100615985504407) (lf 94568200896536) (lf 100615985504407) (lf 100615985504407)) (lf 8781505959783715651750) (lf 1794139) (lf 974903)) (node (lf 12819112095) (lf 99517749035156) (lf 53332690018337) (lf 3490053))) (node (node (node (lf 22541129293829) (lf 3408183) (lf 22541129293829) (lf 22541129293829)) (lf 99517413531813) (lf 1441187619047604256) (lf 16175145129)) (node (node (lf 15944596496403) (lf 3391845) (lf 15944596496403) (lf 15944596496403)) (lf 58826892337187) (lf 1712209) (lf 131957436268718)) (node (node (lf 10330573015638421454868) (lf 100067101294636) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 62126769446929) (lf 1810525) (lf 16980599003)) (node (lf 35736342732825) (lf 1107989974220062870) (lf 7181492323) (lf 3326223))) (node (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (lf 56628003282983) (lf 14295867589) (lf 1941613)) (node (node (lf 83417800140907063963435012) (lf 3260783) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11068262641749675245580) (lf 5704933395) (lf 132507192107185)) (node (node (lf 10404369013426501156891) (lf 116561118134336) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 132504104607889) (lf 68725718491165) (lf 16980484317)) (node (lf 106113677893785) (lf 12550840477) (lf 59930430971941) (lf 3162395))) (node (node (node (lf 1187857) (lf 3211601) (lf 1187857) (lf 1187857)) (lf 127005875298467) (lf 114362498449544) (lf 68726792233005)) (node (node (lf 117110136283269) (lf 3187075) (lf 117110136283269) (lf 117110136283269)) (lf 3154468903) (lf 12544200349672429617172) (lf 811059)) (node (node (lf 10805813397) (lf 2064508) (lf 10805813397) (lf 10805813397)) (lf 12148170899) (lf 9298167940976811344028) (lf 3162371)) (node (lf 6644097059) (lf 1135009372759752860) (lf 1892455) (lf 3457315))))) (node (node (node (node (node (lf 141839281831940) (lf 3309863) (lf 141839281831940) (lf 141839281831940)) (lf 11476983971) (lf 4362592315) (lf 108203214755541699262988326)) (node (node (lf 2214731785) (lf 3227987) (lf 2214731785) (lf 2214731785)) (lf 1384489) (lf 745549) (lf 132507057873069)) (node (node (lf 7822230220957885309060) (lf 3441021) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 91277957943850287122169894) (lf 120960574849172) (lf 2023635)) (node (lf 4228128799) (lf 12550824083) (lf 6510338139) (lf 3252619))) (node (node (node (lf 10000343173) (lf 3359023) (lf 10000343173) (lf 10000343173)) (lf 29140078338053) (lf 106115691405471) (lf 62129454227497)) (node (node (lf 5570207763) (lf 3277151) (lf 5570207763) (lf 5570207763)) (lf 128104447402121) (lf 7315628109) (lf 7584211051)) (node (node (lf 12282159251) (lf 1245208) (lf 12282159251) (lf 12282159251)) (lf 62125695688745) (lf 104576584825608357357961242) (lf 2056315)) (node (lf 12819095703) (lf 11437260579116744491030) (lf 123709890896033) (lf 3211529))) (node (node (node (lf 1188972293469052932) (lf 3391803) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 125905424130181) (lf 17248559295) (lf 7449960491)) (node (node (lf 46732801122323) (lf 3359079) (lf 46732801122323) (lf 46732801122323)) (lf 10994736881380318601250) (lf 1513262256791060496) (lf 62129856913457)) (node (node (lf 720660063086346376) (lf 1409068) (lf 720660063086346376) (lf 720660063086346376)) (lf 97318524526761) (lf 51133398294557) (lf 1711436586065690716)) (node (lf 53328528744465) (lf 11585104751532957909034) (lf 15369789603) (lf 3490067))) (node (node (node (lf 9887797112474236461060) (lf 3227975) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10846928735012546469922) (lf 15369543813) (lf 59930565189677)) (node (node (lf 117108525670547) (lf 3408241) (lf 117108525670547) (lf 117108525670547)) (lf 11879686315) (lf 1794259) (lf 9445818464107209818288)) (node (node (lf 981886983952629915) (lf 123159530176596) (lf 981886983952629915) (lf 981886983952629915)) (lf 3959857203) (lf 139103053766869) (lf 1720442135784570942)) (node (lf 106113677861009) (lf 12953493677) (lf 107598382910851810972958756) (lf 3375389)))) (node (node (node (node (lf 10872832132) (lf 3424553) (lf 10872832132) (lf 10872832132)) (lf 24741763391523) (lf 4362592303) (lf 135805726941351)) (node (node (lf 5436088337) (lf 3391829) (lf 5436088337) (lf 5436088337)) (lf 57727649128487) (lf 1794253) (lf 132507057823949)) (node (node (lf 30238650343447) (lf 3359103) (lf 30238650343447) (lf 30238650343447)) (lf 16040468655) (lf 135254830104726) (lf 2056371)) (node (lf 6375596059) (lf 169328347856916) (lf 123710025195679) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3375413) (lf 13221601413) (lf 13221601413)) (lf 88255274378863047984037892) (lf 105015911309471) (lf 128108608659625)) (node (node (lf 10134659219) (lf 3375457) (lf 10134659219) (lf 10134659219)) (lf 1044928033423917192) (lf 14832771277) (lf 7449960551)) (node (node (lf 18143619768341) (lf 98967321215016) (lf 18143619768341) (lf 18143619768341)) (lf 62125695672361) (lf 14832853147) (lf 8389615675)) (node (lf 1318945) (lf 11437512784544503480342) (lf 1153045214564941984) (lf 3195149))) (node (node (node (lf 10268778629) (lf 3350935) (lf 10268778629) (lf 10268778629)) (lf 125906229436549) (lf 1613893) (lf 16846266603)) (node (node (lf 29138736029701) (lf 3539303) (lf 29138736029701) (lf 29138736029701)) (lf 1053944579064430763) (lf 132506252353741) (lf 13577312605488510992432)) (node (node (lf 87971199090824) (lf 123157382692916) (lf 87971199090824) (lf 87971199090824)) (lf 106114751766697) (lf 53332555767837) (lf 1711436586065690716)) (node (lf 87046201075363972919787536) (lf 12819325099) (lf 1053968771944571042) (lf 3227927))) (node (node (node (lf 385041) (lf 3195211) (lf 385041) (lf 385041)) (lf 100616656707747) (lf 1630279) (lf 62129722662957)) (node (node (lf 117108525703317) (lf 3359091) (lf 117108525703317) (lf 117108525703317)) (lf 11879686285) (lf 48933972369477) (lf 974947)) (node (node (lf 51129505521691) (lf 1835104) (lf 51129505521691) (lf 51129505521691)) (lf 3691405347) (lf 123709890928797) (lf 14093861976347205419070)) (node (lf 7084274890716363292816) (lf 16980123821) (lf 130307497681061) (lf 3490077)))) (node (node (node (node (lf 2483101701) (lf 3244331) (lf 2483101701) (lf 2483101701)) (lf 55528357404707) (lf 4228341815) (lf 8781695141208057757862)) (node (node (lf 11879456905) (lf 3178841) (lf 11879456905) (lf 11879456905)) (lf 10920940892388331929636) (lf 1679437) (lf 132507057627309)) (node (node (lf 1252030385236402194) (lf 3473791) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 12819226791) (lf 53332287332377) (lf 1126035161941164210)) (node (lf 86441664369572614550798358) (lf 12148170901) (lf 1843297) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499043) (lf 1441187619047604256) (lf 16175145189)) (node (node (lf 12013723795) (lf 3514795) (lf 12013723795) (lf 12013723795)) (lf 25841543503907) (lf 15906611405) (lf 132507192090855)) (node (node (lf 48930482233353) (lf 125355600674856) (lf 48930482233353) (lf 48930482233353)) (lf 35737416572945) (lf 14698569883) (lf 8255266875)) (node (lf 53328528793625) (lf 1107989974220161190) (lf 6913040483) (lf 3244303))) (node (node (node (lf 11342585993) (lf 3473729) (lf 11342585993) (lf 11342585993)) (lf 30239321546787) (lf 55531042021381) (lf 16040943787)) (node (node (lf 46731190509573) (lf 3309933) (lf 46731190509573) (lf 46731190509573)) (lf 59926672416811) (lf 132506252353681) (lf 132507192107241)) (node (node (lf 50031738724379) (lf 1490998) (lf 50031738724379) (lf 50031738724379)) (lf 106114751733905) (lf 68725718556749) (lf 16980599005)) (node (lf 123705863954585) (lf 12953542813) (lf 59930162520101) (lf 3424537))) (node (node (node (lf 1433745) (lf 3342667) (lf 1433745) (lf 1433745)) (lf 127005875314855) (lf 14027382921) (lf 68726792429645)) (node (node (lf 99516339626117) (lf 3539315) (lf 99516339626117) (lf 99516339626117)) (lf 3288719399) (lf 12544200349672429731860) (lf 1007699)) (node (node (lf 10478164982626875818004) (lf 131956831289446) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12282405043) (lf 121510330736797) (lf 141303419248833)) (node (lf 2617548835) (lf 16980025501) (lf 1044961022799544484) (lf 3178785)))) (node (node (node (node (lf 4630683653) (lf 3391789) (lf 4630683653) (lf 4630683653)) (lf 55528357437477) (lf 4228309023) (lf 1908841)) (node (node (lf 1204243) (lf 3277149) (lf 1204243) (lf 1204243)) (lf 10920940892388331913224) (lf 5436448781) (lf 9298240007368015970476)) (node (node (lf 10671562903) (lf 105563317338136) (lf 10671562903) (lf 10671562903)) (lf 1450033) (lf 6376104027) (lf 7986798647)) (node (lf 14966595743) (lf 1499191) (lf 12986944728738600517712) (lf 3514795))) (node (node (node (lf 22541666164741) (lf 3424567) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552453) (lf 1441187619047604256) (lf 1925227)) (node (node (lf 29138736029715) (lf 3424613) (lf 29138736029715) (lf 29138736029715)) (lf 58827831877675) (lf 62128917192781) (lf 131957436235950)) (node (node (lf 10330573015638421438472) (lf 102266124582956) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 91880723694654925561987088) (lf 53332555817045) (lf 16980598971)) (node (lf 53328528777241) (lf 9076653868811560468630) (lf 6913024035) (lf 3408145))) (node (node (node (lf 24740957921293) (lf 3178821) (lf 24740957921293) (lf 24740957921293)) (lf 56628540153895) (lf 15369609413) (lf 62129722712165)) (node (node (lf 86321931657363) (lf 3285391) (lf 86321931657363) (lf 86321931657363)) (lf 11068532859376786292772) (lf 1522266157712302098) (lf 141303419363537)) (node (node (lf 10404369013426501148690) (lf 125357211287616) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7084346957107568115856) (lf 105180088500219139439820828) (lf 1153060609606910172)) (node (lf 123705863938201) (lf 16980074677) (lf 57731139018789) (lf 3195163))) (node (node (node (lf 1140957193) (lf 3244369) (lf 1140957193) (lf 1140957193)) (lf 127005875364007) (lf 1044949476048404616) (lf 110016382146554406048989228)) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449468971) (lf 120960574963908) (lf 679987)) (node (lf 14832378013) (lf 12550856883) (lf 9298167940976811278492) (lf 3187075)) (node (lf 87650737709102135901454371) (lf 1564735) (lf 61029942616103) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xabc158880505da25023c3c0390026006400a801700fa00ec01e808702120954036806f143602241d183a1000605143c3438b8f9a23fc3ef41458716051421b82dd10a62076482881e87170e2c16e83a5874a20ca0a2c145124d0b860748a1c828b05144aa8933055e187c31e863512f225ec2db866f0bd2259c17043a591f620820a2c14512a2252c31d891a828b28a44af8a31055e0ac44c6834901c201ec0ea8144800720741d2895310d200f401d806f144a01b400b8019000600045218a3c90d300f401d892d00de01b450d83a1002e0054434892f147e0e424a2c945069e0d4c4b0494592820d644a2495380de00f440e83a5144a01b401d8a1b0742095400b8015003200e40018a3f0722274c52185e90bd6187c32282c5102a1e0c4008269147218841588947047a254a521c06d00de00ec01e8a1b074602240438a41917a1e4c4298436947f01bc01e8a2500da00ec00b80190006000441a879b118228f62f58645058a205451dc7830f9a0452512c0030b6e16e413482c511de20024e9c94713a6288611e895493a70aa41a7896292672634070814a874b00f449c8015002e021c044806d00de00ec01e8a1b07460e841d289bd103a095401c8933123a248c48f834f126126f621b838b128720a44294937801e24d6071814a92670e9440e806d00de00ec01e8a1b07420e8c12a8089010e005c00a839110621e4c42984370f0d24c612082a88f0f042403e80390f0e25d431d82411282246e1588805869201ec0ea814c8f0f00e4402878691df23fc40a478792be24c44a143a5903a0ad4036806f007600f450d83a304aa04240448087002a004c01c8011074a1e1c4968933126e246c497846301ea092c28187110e2a13944e947878f0e2474490892308c618ec12085fb05e20ab23c3c9350f0e14f451188ef12a2253431d8463144a1c442fb493591de288c4a5893b12630d3c154486987ce24c2402c63b055d1e1e0bd8437078b26f43f443a5903a01b4037803b007a286c1d283a304aa04240448087002a004c01c8003000204543e687cf0fa21e0c3c3878b102a2294402886905860b14510826908e20f142de8647126a10dc42888530f461e4c48787e902f6153c2c5876e9473187c157495386a6254a511ca2312a2090449d4a23945208f44a14935926a24c449683e7125d24d6511854f1269288e0bd87e70f46231c301861f0562288c4a5834f12752076036803b0002207408a4a3791ce1b5251ac955145625aa50fc06f000620545108a1e946713442414a31944618ec4a84a2f89a216d2516c0e3001d287627280b88bcf16dc337862105ca259c2f3496d85ca17ac4b3c821129f23ec45f4935924e24d44a58969129d24d64b38a29126a05324b3c14d12be07ac4b6495d9456259c4ae896983d6053240ec06d00de00ec01e8a1b074202240438017002a004c00180010f9a1f443c1878b0fbe20544378885100a09a450e8a2102be287c1e2806d00de00ec01e8a1b074609540448087002e00540098039103a05ec3f487ed0f261e6c4298823086e0b9433d867512d224e4511ca2912e925a64b489510c6e254a49ac93103d624d24b4c94b125e254c1ac82b091df28ac4b48a2912652076036806f007600f450d83a1074a0e8c044801700260004253855905ca20743d188ef121e137c5114a2b81ea052a514c63b048a0aba513c3590dd1289628084ff01ea118c4a84a238e02180630087668bff17fc3b34a218916055c1634a1f90de1f7c036800102be0afc2464a1d871620cc3cb87eb104205ec17284a70a4619142464a1b8006000408982670fa2237c4024a19940210e24d6c401135922be4fd88ae942f173438b4a15882e1da2509c073091a1ed4507c8ff10dd20ee507883a9423113c2814a0f8f46214421d4a0d8ade1402505c56d0a0128264db8440916b22dc45a4a078b42240e481890511612816270851093e7187c4f94a03936a239a500c76713d727ac48748cb91f6232a421c7a1108527fe2a781c30b4127f623585f893f7244448749f98e7e1c5a4fbc5c30c5e18524fac37d06f6003a4f9c6a90d9d27c60de844093df16143b249ed922a20fe47d883e93d7244442849e9871e20e63d0883893cf138428549e59062278e48287d493c319743a449df8e021d2c4778911120127764e1883693b7038c272850093b3156c3a549d783d201ea4eac8ef0e011e9603980450f6623f43d249d38416003a4e8c86b0f7b01cc3c887bc939f15542d041ad82a206b24e6c21b0719272e114838c840f081c14249c984460e324e3c3670e9e0e3c4e2c991120d270e3cf889293830d9c1c749bb839226ea4dfc9b7087526f64828852937710ec4dcc74b136f214c4dac905120526ce26b85b0936322ec4d7c911118d26b638f832b04be10dc1d488511357244441d49a982f605dc031815502a6269e00380730f0223fc3da49a5800e1e163c38784934717944d0c835133f23b4460499d86ca0e3a42dc7a110b5266e482888e9333158c2b88494932f001c246878511f221c24cac56d0ebd264e249858093231e5c419498f8e5e1d22414c9051061078e3d988fd1051074e0f181d300f526361198243001d262e31982770561262612f86050dfa0ea24c3c2650d5618124c2c4bf0aa616924c1c46309fd26064ad894712f610044bfc3330871) (q (ReplayFast.packedGroup 6 0x287c0ea807b069209b451c82a90c7a18d431d8231123a251a50ec10912d628744b14a479256000c0448087002a004c1e2c3c502e9291607781469457118c28340038076249c5158003021200e44958a4381da052a520c4cb0b6928fe2b981df145d28ae0018109007600e448f8a2a947b1da451dc9fb120128e61588201056528c62a685a4945725dc4934a1b88460ee24bbc92b12c607740a6497386960ac24b6c0ef1255247e0448087002e005448f4937846a0aba48fc7eb12a9231e4a18440917f17a4460879b106a0e5244bc5c30be5000e01e80031271224e34d85f48fd324143f447eb88821f2e4a18394800700ec00189268f471a342fa478386a61a5437543a18b5616d40cf81ee85e30d4c15942dd896612c43af411384ee0aba001c2f1010e00ec0368017002a006400980010006187c31a863b12f225d42db85e9117e23043cb879b0fd620d40bd83930a460d941b3815f0716044a001c039002a005c04382f1074200440018109011224dc16e8231055e09bc4ab8365081a26f2001c0390026006400a8017010e0bc4084807d029a28ac0018241055e0acc185807b03ae286c4b540039456042401c80130032005400b808705e2052c1c4801102d20414006814d000600ec03e806d000212b42378a310b2e075c03d8347056225b413a81150f961f343bf8783112e1f7c437851b143e021c0368017002a00640098001123e148c2ac815f091a0d9c1c9882f106a20dc3d1879b0f3e231c460889309f21bc437d89730bd6197c320860b12ed25ce4b989710d4a182a518c14b071205a4082800d1436287a1e2c3c5088128ae17882dd85ba251a4b6c4ad09a21214236849109661b9418c86110d8124ce23987210a21208e39486790e911e1e00780e306c3139428142f18112021c03e8017002a0064009803900220d8417845e78e5e1d2a1b0c61f021218f431a863b12f225d44aa8a350b6e179c2f48947117e1e5c3f5814d0f0e0d1c1b04787847a0aa40a6814b01c2003c136836180f6075c4b7854f02f50bc600181510212005c00c803900220d844aa823d055e0acc1a9897b05e225d4515814b095a0384237800f04de09c44ab89790e3e16dc3108607136217a2178c78705e217d23f6c6f70e950d8601c810906c224cc4aa4361802200e40098019002a01f4043810902a20e845188433011200ec036801700020abc18583610fda251c4aa8a3500de27d44be839d01c20f7c007895b04e2055c4bc85b712da19ec333848d147621ba3f6c94712ea255451a87870bea197434682e512fa208c2ad879b0fda05ea51bc7050be928c6518892312660aca518c2b3048a25521d0c03b0742249a516c67312a30b944a88748944b23b448443a18742258a511c4630bed2886118834704da0ab24b4c26f07020eea4a9c391117b26842f443a1807204244b483a1069e01f400888bd12de254c50f814d04620754154826d00f5254e0438017002a00640098952943f24dc4b54a1d92d2286e4a9896e884f109c03d48bd80720e840458089002e006450d87938c3e18f431a863b12f225544ba897b0b6e17a41f588bd12fa1e4c3358a3694370d3c51082b293a709cc492c92508520ef638483bc92cf09bc1c083b48743251c1d0896292cb0c344b0c19d00f50e860098019002e02241d0863d0c6a18ec48e492588520ed248ec5e712e90e8601c81090022004c00c8015002e01f4043808902a20e8448e85d11249257e0ea807a923b00e408480110026006400a801700fa021c0448151074224724aec2350bed24b63cd8834923b24b44b4895512de24744a9c54f123f05ec3f58797106622441c986ff09f524760a681d512d601ec49a8349001e08d415943a18742251a3f8c7a10fe10e861d08975123e0e8448e897492a324244a5c8ed104525060a285f692630d2403d48e791ce24be48288bc85bb0224043803b00da005c00a801300020e5441987970fd620840bd82e505ba129c51d8a1e925b257c492c14d03aa01ec1a4892385660ac41008252923f18f431a85e680df19e42ad806f05c9247649989f5055e0acc1ce80e1001e09c44b183590bcf25ec2f389788743091431d87870bea19741d082e510461e6c3f6817b0ab615544ae43a1945218ec12282b306160e841b0881f87d625f21d0c3590d1a2592001c003074112b62418481095a11b23c3c7110e26171c00780e101710e8e2aa817a874300f449c41458e22171c516850280df05ec41188ed0fd9000e001806d00de00ec01e8a1b07420e8c12a81090112021c03e8017002a00640098039028a1e1c4938015002e021c044806d00de00ec01e8a1b07460e844de82550212006401c881f123a187c31a89790b6e29042f4491d85620abc17689331275207e00a8017010e0224036806f007600f450d83a3074226f412a8039146200e412a8015002e021c044806d00de00ec01e8a1b07460e844de8a23055d1e1e01c80130032005400b807d007600f4043808902120954036806f14360e8c1d08003028a274c3c3891d123e0d3c4988923072220d43cd88c1103e0ac248dc55b0e9d207e30f86350bd216dc49247878072004c00c8015002e01f401d803d010e042412a806d00de286c04483a30742000c0a289d30f0e0e4441a879b1182207a434c4730c31207e40f861f0c6a17a42db8978903f) (ReplayFast.packedGroup 6 0x209642e88248ff723ec3fd402391f6008a3fac9050fe9211e4828846895722dc25547bb916e1eea3d9c8b70f651e3645b878c8f8323b43e047b791da1eda3ccc8ed0f3121d647688ea904f23b446647f392221fca293c9110a4d0c1e488830683ff24440ff40ad922202b2380c8f50e011ff647b87008ff723cc38047f591e21c02324c8d50c911fce46986488b8322e42e04527913a149a26fc88709bd1f1e44584de8f8b222426f47c3910a137a255c8790955123643a848c860f209c18341ff8ff607fa3e0c7fd03fd065e3fa81968f7f1fcc0cb40ad8f8a02b23ddc7c70159024e3df80928f6f1f0404947b38f86024a039c7bb00e51e763d980728f2b1edc03940238f2a008a3ccc79900451e363ce8022800f1e3400347898f12001a3c7c78f000d14d63908534930f1c7c4c34af98c7a2be256cc4e315b1247e1b6891e9453016451442078622081a166c31505992d1e3548b458b6e18125a1cac70e952d063908b3f88e6184a566c47315992cf63e887b98f7201ca525c00714961f32289c55b0a252cee1b5836904422692507c58b091a283c45147818f02001a59cc04905512cde423890512252cd64838748909721744254845922221124b2c09912c92cce37e85e49663049c1dc49d5922227523c2c15b000e1e143f0486f891a1ad443788ff11b1205628787110c291f7e47f87df102a056c00282c4965f1c9409483b8925b24b41c74b2d8e962cae4e28394965325dc3a54b2780b2053a592c6910bf51fde3fb8072964702ec0a34b218d4618723fbc7b311fa1fda580c2410bf5144e06c8b008a1b14343838512963f1ca43a54b1d8e4211cc28947b991be1ee258dc365150516060b48580963311cc2854b1787222c564088296962704842874b1184e60eda3b6c7290ed92c3e37486eb096e192c24a4b0d8a5614a428544af896212bc23d49ef8d4627ba585c42b085201ea584cad10f2e0e32583c365139924c61ab8930960b04840a649938922264a57fcaff0bd52c0e37b84f48b0718dc2f9457d8b06123c2be4a7580a229d2580c76d071d20ce084850e8edb20cc3b6874a95ff113c2424afd8b8617143604afb8e4a1c5a166c65705992be61ad8af780ae0ac21d9c3b305612bd61b3839295e7241c3a34af18e521da23bec8fd0efa001a430c8f910c12bbe17b86ce95db016415847a991f21ea2575c7290e8d2ba63818ae78d261d7a572c5110a26139c2ca4143812a009c0a1805a95c70e3c570c9dd09ed2b7e39785550e9521de43b848c95bb145c0698adc93c7088c313829e9063145c069854d027e278c4184add827e27941c74adb86ca0eb256cc5670a752b5e2b7850692c30eec1dc831712c12b561ff83be95a70e7438a8502916722cc2d24ad18df21bf43a78acf91821792566c05909012b2e2de85bf132d2b262a684f6958f1bdc27b4ac586ca0e32561c10f021a269a560c223111f0d941c848319062223c55fc391125b1bfc27b4811925a204255ec74f12ef25dc27b4abb8e92280c36a433f867e078e0f18072957306fc2d24a258e8e230651288c08fb719ac3a447d791f61f5a3d0c7a10fb51ed63da8072956f279409f49a193420e4a55ac3ff08992ace42a883f15051e6e3cd8810956309dc1db480f91f6203a557c62b0be92ab609383ba90e321c42464aab837a10ea554c70d0e062a9e0908510954b145c0e4813c954717a437d84f895430ffc1db4a9f82420ee254ec62f0be92a6e22f85f295330d643754a978c7a1baa54ac26f076d227e10e829e90e7227c3c5c48d0f1621ca549c25b08260ea2548c70d14a11f6645b87d8951f1c2c2e289990ebd2a3623385f68f2f20cc41a87970f36241c460874f0dea1792545c36713992a261bb83ba93af075c4eb4a8782420eea542c5c30e4211cc316861895071c7c12f83a895031cbc20b871d147b28f43a44a7f8c5e0aaa53ec9b7087129ee2f286f50e9129e6311825f052d286637c86f31431059638b83d109c606840b24a09839228243a44a6f8ace29ba53bc0d3072929d612382ae94e7067c04c807a94e311a427f4a6f89c61412536c5c308c618b42fb4a6b848e11ac2fb4a698b1a16aa533c6850dc129962c684e70a15298e08e807a94c3103421c4a5f938a292252ec4e309fd243e4878911105d296e4d5890086970d2c03d4a598d06295e2e285f294ab03cc2814a53809e11942404a5188ba13fa436c35d069a01ea3bfc77f10da1232527c12108e61442526c3670719292e47f878094931ca43a44a4786ce0e4c4e287488edb23ec483453588e624cc3888618834b069429a85948ed71db4376876a94871cd41e34a358de61be43b44a1f93420e3250ec955044625d24bbc907112323ec448491f8e3a105c1d5491d89b2143a402c6f90e95000e01e800312711fbe18b82b08f3f118c2f9479389b6151427d47918d521b32213c725077110962398514800700ec0018926878b171c2fa426d90de1232037c79f0fdd0056077857909c21402009c7d3091a1e4443b4011884a109a001c0030212022c044808700fa005c00a8019002600e40088a43021209b44958389146a258c1f3879307d6251c4be806f12ea091440282b284db0f144954011807200440b4891f021225da008c1090112021c03e8017002a006400980390022291c4bb810912aa2874276814d12c6))) (q (q (ReplayFast.packedGroup 6 0x17b42f286d511f211442db85bb1366131c4408806930b26145dcc32f16c526164b589270a2e25541b380d307de0fc41c789471256261441b4bb7924e25ac4aa80d3176e25ec3b9877112c62e544b74bb792aa0d9c493896b01a61d4c4b1877512de145c1f783f1071e251c4958837065e26160df854f0fb201bc4e188b5130a04f40bb8ba902a605543dd81170cc6004a5d8c45f0bf1197e32f85b90bc92ea626d853f09ed2db620d876893670e4441a88750d9e2c5c181826a8ea70ce45b6410b92b6249c4b5810b0ea625ec1f583f507ee258c4a3892b065606f4066844110a2214c42a885913f61fa44cd880f116a2ea438587030e4e1cec39e8755092a101c266858312ea087c4d98297053e09540208bb112f21c6c12e82590ed226a42c2854f175b16c44b749b38c3e188c37086eb12f21a8c35d835f0ed61d9c2c286f113662dfc4b7458388be160a5d4c75f0d0a1a4c24a8bad174b28bc4b747538216256c493896b174a1c2c39d873d092a0fac1fa83f70eaa258c4a3892b0672101c5b48aab12f2214c42b881d125e21d45d789750c4e19bc10f86d505ca1d4c2f64ba592ae0ddc3af83eb07ea0fdc32e8963128e24ac19c81bd019a1104429885510ae1fa440e892f101e21d45d289750c4e087c36788f905ca0b7c2f282970606019415d82bf0b6e09ac4d488010a8e09b25d2c96306721d7c34c8689092a2e944b183391752170c27387168217042c5dac3eb12c52ebe22f862d0be5042e4ad892712d6042c4bd877112de0fd44a38ba110a6215442c87e90fae22d45d78bb387ee24aa5d8c63110d12ebe28b81c9019a153c5528b5f02ee05ec2d2815302aa1ebe03284c9022e1f4c441475380ba113c25e84ba8217249c4ab895b12d60ce43a989750c4e0fd44a38ba10cde087c429885510ae216440e892f101e21d417282df0bca17b414b86d5093e021415d82b90dfa1bec2db845704d6200440387af0f0201cc03380bd02152eb606685170a9e2dfc0bb85a109b22eae0a885850a751d4e4ad833917521d4c3168ba497531c8c5d2475386ee1d4c3ac8ba712f2170c2fa8717049e08ec274800e974f0ce45b44ba596d225e25d1c94307192e862038a46973f101c55547bb843629dc41a894b106e23e417282df00ca018c3dd4b9d87fe2dea3ddc0d306ce0aec15c82bf10e221dc4d287bd09ba042e0aa810b0f752e6e0698b99938220a44298b97880e10ea5cac407138207244a1843a97032e042884b938e36217445584710722180c41388349723086c3f54b8f881e10443ca4b6d96da27025c6c5b70c4617925c5c4c90efe21ea5c4c6990d1212525c3c21f0bc924a60e481bd12512e162a788b50b412e0e4cd84fc91cf239c3674b81825216542854b7f8a2e03342a784f696fb0c5c1414b7b8e6a23ea5bcc4670be52dde309861916eb0c6435e4b7388e6170c542861306321af4140864b040217d25b8c0db132d2dbe29f854b10ed2db6414885316d7101c21c4b698e6a101c5b3c43913d623ee38d86a90ecd21e643c897c91e71c7c12f86230b6e181a43cc95b11e6105c4b1892712d61c7439a88fb07de251c1f58955151620bc41b89ab108a27ec3ec876910f21d9a59fc1a3035614ea47dc7350e3a249c4b5836d07de251c19783eb12aa034c10d8a8b11aa20bc41a89ab13f623ec3cd8a830ece278c14f89790d4625d42e18b3e96cb0fc44954b6387de251a5b0c5870b12284a5afc041038e04fa59fc7210c3e2cfa2dfc2bb0b7e07fa086c4dd021a02b247cc32d00be0b9243cc71d0ffe096c48f810f021a0db4541873514860f2415f86b510f2149445387e30b16056c28b81bf11f12d7626e84f696b727b43b348f392fa25ac493895b080223cc06989c11052214c5558a4716b324ac4d6c3f9128d23ce4ad892712fa25544d6894707ee23cc49540f781ee03940074b579052214c5304b55948e214c41489cc96a7034c1c74b518c8e2d3e03988e10d692d3625f8a129697143c27384949693191c003c00710320b121c5c15b07160452591c4730c262b66388850a948f0cac21c49ad92fa24461fa8954920b24cc4bc48f9819a04fc09e803f008223c412d88f891db104c47647858a4a1e1247fc97d07d6255247ec2b9134d23ee020803f06da26ac42283a911da23e612b8ac291e70cac0de844110a227ec4d58401110e25e423988f911e6143247cc5850e3a1cd43b448f78c961af247ac2bb148523ce084891e91e31c741d448ed86da096c15c83a90dda0f1a475c70d0a01237e1948661142523760848b2291ab0d94445838f11a720a441e48cd8b8a1c5a1c2c387070a003a45cc05509aa027245bc45d099615ac25d48ab86d20dac4d248a98092027244ec5bb13a9226e38a850491170d941d547ff86ca0ea230bc6170e0a186a117c77d134a1ffc4388677045d22263978a46910f0db44d6484f8e7a2b623c7c84f0f1d206e427881a9013213c40447e5909e1f923e9c84f0fa51ec642787b08f57213c3d5448d91561232039c8ab00e5001e4558006910322ac4404885915622a23c4c8df0f1121e646f88dc8b8323e42e044df91f2137a433c8f91135200e47c88028f9f23e43e7485d91f2219a3e1c8ff0f8509b647f826c8f0323fc3c047c991fe1f223d7c8ff0f5d1e7647e879c8fbb23f43ee419790ba065a409c85d1025) (ReplayFast.packedGroup 6 0x1d2a420c8410c0d331e28b854d0b4122be3b488af0b41331607d8a0c998703040688780998315145094cbf851224343a54c6584be103438e872906ca1ffc6328289107a243448c88290e921d2c3b38af11392273425386af0a3e19fa144c36510b620e4421828908712d6e38e86190c2609543518b5b0ffd32f6396874a85130ea4144838c99770cdc0e584409973103463286a90672286265bc0cb037a2ade55b8394996b02ec29e850099670e541c680cf115532c63da87950f0222ac05f838e96672ccc1c64ae181a62b844868907107222444964ae181a620143a58b530dee2b82657c66510e132b64a78cab920e2922654c62704460a5a653c7b5044208441b58780994b103c2088a12994319846504ca38652237c5098ca18e561d2264fc4630bf5327635686a714252cee1ca8b3b071d281e503874a993727ec5784c99804e00c41574c97805600d415749cf837e273a64ac665149131b663688b0992713844c1490392061d42648c50f07760c5c0d58430968f18845a34c8f90520e52646c8c10ea1322e3888705154d32262aa8b1e990f292420689be990b144428581a9015e04aa572cc7117b11eb6286851115ca1c540d58b2e80cf1e743d680669907103c194843e9903138427f4c7f8b921c5a63ec0f30a0600ac0a54c7b8ace140263cc7330ec931de23284fe94ab119452a4b4d898a2d3263ac6fb0bd531ce37586e1061e1b025c6c223171931c64a1838e96af0ce45ab89c898df19bc36749c986ca2722636c99b09ed041e0e4843e8207040c004810698d7097c58b4c6992862d4a633c9d5105d319619c840d15662982631c5c70476288a630c1bf0279280e1ce8ad306fa0dec5014c5f8e761c5a3d1c6390f45280e235800e8e9b1d3450186d08817102c62ec1b90875316e1d683a90f1206443e8811498af145c62b4c59829a052c0ed810498af0d940698ac913ba0e3a62ac1c915b925de066855b12ee3012629c3330ce610f44db874898a308b41c84c4f8e3a0364627434b86b60d2a627c40d11a931361b2840d0755312e1bb83b694370dfc50d4aa184aa2a824e8c6050c0609744e88470989313442424841904e2102623c03f019204fa531cb0b076e0ee413f8a62981b199c6064c458e4a04845024c4387020e0c0074c4186de0dc43c04c3f88c617dc61ec7110a0530ee5248c3994061b3a61bcc290cf230d64cf89090e9130ce3a48a030d9930c63358223185f1d244e2838c982303342ad8c11180930b62d88c2b938a179a614c679170d309e18c82808fcb0f24054815b878e0f24322815b0fca21da612c777145d303e26d8545181e1d2a611c673065e2aea610c12709d224ca60fc5170a9a30443a34c1d86ee0e724f8c33913e1306e28b84c5038e28c260cc153036205da35ec4730c2618645c0831909261af24ddc517159110562a689ba882710542098794982f13ac1be8716982b01945094c1382ae2ee2608c907112213f2607c907112213d2504c32b14112ff65f88bfc981b16e45c34c0b8b0a2bc2202c185032616820c1c405030610ea604c8ef11b3236435a4c0786060bec14b4c058e5e27620c1c1830791300e17d886e95270db4549466d86da043c3364c0184aa0eda5ffc8710b7626925fecbfb142606d4208843a97f70c94207843897f321c442e847097ef18c45fac7230b9609f430a4bf38c82284a5eecbdd078d20b620b8766868b20b41a2467f8cfe235e24688d6831b0f2c1e3818d02b51ac6358876697e30cdc0e2844090e721cc2af4bef83160f225f6c5570ce21d1a5e4c5bb17912fae2e1862d0be91096390842497d31a94301489f807e227a5f3c20f04ae0a5a5f2c1c50f292f8e2e385f897c300fc112829e97bf191c162466d882a0eaa085c65f021619b41364bdd86ea26925edc5850ed12f660e4843a97af101c5eac33908712f4e346875e97a30cb414f4bcf808206ec09f4bcd883e10743da4bcb915621c25e4c2130bc92f1e1b4836b044226945c74bc5838610ea5e1c297002e0a7229fc53f0b41227624d849909f91dfe43b877f0f1e217c1b9889d08b52eee26d81570a8e2eec2934bc189b627525b9c7210c5a2dca5dfc1b5080a10ea201c325080610e25ddc4db0a3e13da5dcc4db0a7e161c2934bb789ba292e525811696db1cd40c98b6c89431e743da885f0f02137427b84f90942116a5c2c18703121da25b5c7350b122db25acc73508321ab43b3410b8cbe17b4228826c80bb042c49c403782f613f402e844f006d2c86351861490f3095459047af880e2dea3a9c73513a9042e085897c8b630d9c5a9410b90f2256c08585b1176e25541b3892712d6034c3d7838f1052214c3a98963080e0cac5558b5893670fe449549858e3625e23d7c5b1176e25541b3892712d6034c1c7882910a61ebc5b589628f5f249c4b5875386ce0fbc4a3875312de28bc4bd475387e224ac069838f106e22d44e1806f0fb2145c4c28b5f16fe06fc2a7858909ba04f40bd87af0b4916c6493896b12aa034c2d8875312c5261628b80d307e20e3c4958837037e2e122d8cbb7124e25ac4c28bb912de1cd44aa836701a60fbc1f8838f128e24ac41789fb136625d45dd8a8f0ebe1cec39e849509962ebc2d889790b0a2ef6354871b0ec92eee32e86990d121eec28e849493670e3c41a8875133e252c10d86270cde)) (q (ReplayFast.packedGroup 6 0x20dc4c888b510aa2f643b085a10936168a192c33706720c940e486f3071a20dc4c888b510aa2f6420887610f3a168c43d84c89baf0dfc1dd4dd58b961c44239893313ce2e042948d3c9ba7200c5c74dd181b2270254fc72506fe2a7a6e7c33d0881373605f80cf0f1d36363108d8c9b770ccc6dd4dcb83ee269a6e4c6710ea1337e339874896bb2d741ca426b99be09aa6e3c3e512b537163d480429b8708ec1278dc189ca003a6dfc66b1b4536f63548625065e36ee3398c3a9b7316ec0ff4db782320eea6dac21b072936ce39283b69b631c9454f4daf8e0a082a6d6c0430f521e5256ccad90c3936ae12f83a69af70db46bd4da9805200d423f4da784460a6a6d2c0a1075923c61b2840d11e1368e53089b7149136861118a1f1719367e6868229143d239e3378d0d0c42239a6cec1a71a7e01ea6cdc439136e208a6ccc191027936164a1899c875f189c11284571b090e9e1d786f3074d29ee41a8991133e241c53d4a018e5228045ea4d978e46365613e83b69b27244c3b34abf81a6153428b8747121a241c41c8891157d27964f2813c9b23025c02d4d8f81a6249a6c6c6a91a45362e4ba897b0cd625f26c4c56f0b59361e345869d0929361633585ec9b0711742bb84fe9b03032c0de87ea9aff10e44a189c89afb1bb43a44d7b882e23c26bcc829136a20141c74b5d81aa22aa060c0c116b935de2a68c2c9aaf18dc6ab4d75844e22aa68bc9911a2d358e2a68d629ae7153427e4d7194be0e526b7c3671a6935b633c821f12a135ae03988e099d7266c4da8cea9ad3266c55f4d678c6e17d26b1c6790452358a575c67915d5359634185f49ac71cbc57a89c50e9d35863dc8d5f8fa2045a64dcbd9193621426aec83919650c4e0d383b704160c4c21847f7844208444d241cd8fee07326adca351505313638e8c4c964309545904d5985921a1c35b865a9aaf1c442f94c3d987a17ca6a4c79f08c630f2671c5670ebd293e3928a4e821b03040864a0b89c2282a651c33d194527be39089ee8d7b1c9435e4bbb8c66338a434c72310d1262638f89888e731ce45dd4d3d8e2234f202ec28700b92e063928b80879b0dcc1e64ccf8c5a333a607c72d181d304e39c8c128b7f0dcc2df410d86e204321a8c3511a91349631d8d2487631c741d84aa78e4a2a9a557c5c3155d2ee63998bb8975f170c5d745838d1e160a1dec72507791456392851499a718c46694cd58d1a33521e6c72f05760f325f4c4db09ba1e3c435887708e22fa26aac62506720a5a52dc0f104860e7241dc83b0ffd1006397840114b5354e4e2875099ff118c28146cb8d9633fa6a8c4e112d53416392863b06ae34146a0800f0e262a321abc3571a01353e31d82b296730d5c59c4d4d81f2003a6a5c42306fe0eda6a4c23f1671351631a872304ee11cc434861906ae0d246a24d299a620aac118800e90d309dc31a8d2910d12fe62c38bf894eb18ec53a4d298e261c1413b86351a51351e31d85f294af118c31d8a5698030dfc6004d458e2635026a1c44f0cba307a6a0cb0b165e01ea69fc37f04e610b41db4d3d89fe140401980af001d3436114866f1a1934ee1ab8049056528ee51d8b7a9a731abc15f87f28347068c218451589d2049c28a41a78776069c1db46a58dd6342437446498d4a0afc3244d3780560aa24d0c66f045226846864d3584520e4a699c4e5131a1c541ce4c8d8a061404227853d191a178a481c1bf0aaa240c2d24c358cd630d46894d31855600a41584d2f847e0aca54ac381152934b627280af0a09195e32b83d09a3b34745944cf18a2e0d9c6784d2b8ce62922678c0d30a9a33c2694c3b70562015c58549ef88e62d044f7850a9a4f1c6c20786b30ecd34960288247056531b60e1854f18d9348e3358c3a9a2b03342ad8d149a43033468fc55b165112ce259846c995b19ac6568d129a3b1bfc678ccf10725346e48989b50e8d346628080e9001d345e48388229a2b1ca455e4d138cd63432688c71d179a1ed4687c5890ed134362db86210bc931b663685a09a1719ac3948d0a9a0b0e0c6824d0b8e8e341e38d8d069a0b2c2c682807a9a13192c3604d078d5224044d78d0687630db420b83b09a0f16dc31086049a0b048c1dc4d0380b20aca680c057056533fe5a686c90fe533f60e58435078e07e417a89a699f70f7c1f5895b080e258a52dc36d1506296c3a54cf986fe0ee267bc38104fa0eea67ac149004e0532679c02b08d933c641b89911386241c5a14aad8556025c157492181b2032c49043bd87062ab21dac3bd076933be37b876499db1a4c34284948c371c8431a84730c3533ae563874699d3088c1b580bf0721339e2a185870b412ffe2dc8bfe997b152465e4caf872a0e3406180d50df20da440289a50e9215242ae8cae94c71c8c531477d8efa217c22c4ce5829e066c0a54ce384ee0ac40a7814b03360d2a45fc50109fe02ec22788be99c30be42d285a1012206543ca4cdf90061e5266ec2fb05ee181266dc219045a22ac3c08cd981860e3a66bc21913493356315889683c3088c2f641d183c20742669c6b70b922d02668c359055507460e8807a999f170c5428c27168131162398c44999b28ec3b3472b8e5619a43a44ccb83921102664c66b14912b862a6851715c11fb64da899b0a9a1fb44dd48df867a19c446f412b835204aa65ac38f196a) (ReplayFast.packedGroup 6 0x360e32e86730bea356612089469a5313846c14cf9950a134c13f807a8b3f13242cf446988d2125266ac583092932ae1ae84d5161d31a62b48577092929ee53d838c98bf15b46494c5588ca141a612c693099a1b825cac62d0b861e7c5c484e30ace260a5c0c20105012a461998cca934709643e0412b8256142a439c9a3071910d60d2850e85b319dc43942938e3a255c38d8979052624e438c8869086a25f437886ed12de0b64069854d0a2e2ca216cc43512fa25bc548895b05b2258c38d8979052624e44b58b81121a20e44e080cb12560fb44a386f3071a272c1068c54970335444b5871d12ae1c6c4bc8277077a25f458f8a490a7a260c4ba8d8b104618cc1ac8d29128d0b6614986ed0de607245ca8407172e033c05f885110a6211441489b5078e0f241c68b1f149207e432282d90a4608ba548c71d12ae1c6c4bc8293127209dc21a897d12de1bb4379871906fe352c1db896307fe2b845ec896b1aa2214c41489b5196910d638e89570e3625e414989390e3210d4434c2770c6a30842398a650c3217242e5849518d2003a284c46108f510d654880d30e3a255c38d8979052624e44b7843512f614244ad8b9512c60d644344509852624e438d8979086a25ec319896f0e3a255c13b871906fe2e041dd87110a12186221ac43512c61c744ab871b12f20a4c6a28938886b25bc54880d30de6072421a8b951803251c1f1895a95231d1438e871b0e322a444b54ba387c6251a5c0c71d12ae1c6c4bc8293127209dc1de86f30e320dfc39f8d4b1b3a0edc38b896307fe170c2e581c912ea003c1a8894704522e8c21d48c78ace15d424a44358666231c5a9429397020a4c4bd84350e3625e438c8bfd99a618c423989e7095e14a424a4b818e3210d438d89790e3a255c2768d51052625ec6698c2108e6279c28084ff00661174621800f092a172c550c5330e2d0a4e14989750dda1bcc61884350e3a1c6c38c8a9192fa13b46a8895712f20c942b68c5e8edb1bcc2afc76d0719126e2e487411ab10a4e24d853d0abe256c149871b12f210d437985e7121a20e41c6820d14d9126e6498434852710d4276871d0e361c644be82930ada0c92149c71d12ae1c6c4bc829312c610d42e88719152225ec24d89e912dd2a463b98cd517a611a44ddc73b0e7a125224dc5970e3625e431686c30e3610d4276871d0e32126a2afc71b12f2170c21a84ed1aa21c744ab86ed0de61c641bf87170e7e1d043a1897d092a2a4429e85770abd12c64ee8390886b0a4c37886f312c625ac069843512fa12c44b78aa1128e086c1c8883713862dfc5b246ef8dde26ea550c29312c625ac21a83ef12f9290631385e4896310d44be829312c62d8c06986f304360e4421a897d0526258c3ba871d12ae1c6c4bc8719106a267c25889e992ea25e435e84730c5a09f45328c21001e2e24233889689630a1c09686ef0e3212c44bd89bb8cde189c5c344b188e618c466984d114ca371c24a848308c212c4520809500b510d637880d30de62d4c41b89c3137625bc4c889070e8a0a4c4b186ed0a26292458f892b0a7a079421a8c251b1510d614989630de2034c3798b53106e270c4dd896f0dda144c49581e51322241c58f853d1492197438e89570e3625e42e886bd184a3084316827d12f6003c3398467128e09342fd42938de62a84149896b16a62e044c8897b10aa241c5248b1f0cba129c2a28bfd192a19a44a389750e3a255c38d8979086a093411c8c21001d10d638d8979155e25d2149c29312de2a8437686f3086a14f42b7855f8e9624ac48680cb13d110d62708aa10abe26444838435163d157e37988a1071d10d6149896f09c21c6c4bc8aa10e8a2924253855f086a228605d85008abf138401c84731306362c3188a32886b1bcc1c7899110aa20dc3ec871d12ae1c6421a8b99087604e44ad83ff021233e221acaa1132221545f88bfb106a1e6c41789fb108a0a4c276871d12ae0e2438d89790e3206d40de87bd12562284471855f0a3a122c28f8523195628744ba8dd90d6a1dac1ff8407086a256c60082949957138437686f30e32170c640850108d611a4073800f092a0e0413e8717076e1d041ff83c912b531c63cf89910cba32aa5c0caa10dda1bcc5a9899110aa241c58f8ca117da2e02634c461099611ea5c0c54517f92a864be8b8105261c7438d871912de25e44ab8aa112d6354462fc4ff141600cc610847308ba003c53284950702172c62f4aa18e3625e4149896f050e04b4379871916a6264442a8aa108e62994634897b0ee2334c676863109a2125424186eb08c23642550c6f316a6264442a88350f361c744ab871b12f20a4c4b7871918e225d42398dc712f62f5c550837f12b5371e31884d108f52a8619c8ca915422f52638c71b12f233544bd8c6998d22f5c6e3892a95ab0dfc56a4b81970225f42b885630ae61c6c4bc8495125631a4669897a98d31bcc0658c7113e12e064b782938e3a1c6c38c85970526145c192c97912ae35444b584731baa279c5c085330a521c5c27f85010066310a149c293064a088c106871b12f225ac62aca6d12e90a4e19286f318d20a4c62a4c698de631a4665432583920c946edc6f3174611026ecc6ed0de630c235ec979150a25d224dc97912ae35444b58dd50d790c9624d83248b4725ac495857912f9126e0e486f3071a)))) (q (q (ReplayFast.packedGroup 6 0x336670980eb01be003a653ca4d105e2644422885508052546394832b104619e44a88d9b121a1044207885b088202040e647018f821c02648c55b037231664868b1e98030d9c70048738df21bd44394bd78b8a196a49dc3e312751eb626a8482833b04843d640a592de258c0ce8979014a28161bb81211c1e33dc6f940a5833a25e462280a48b3b32242ccc90d0373216c41c8598814b24e44aa896b037225f4394854d163e243442d883917f61664052892b128e16743b6c3e112b506e64b5893912aa06744bc8c011256281405d80eb01be310c0078d9707fe30a44a383e112b61cd41b38b9913821db40dc81cb105e264448c884510aa1d9c1e38bfb17ae2d42614c21b0f96291a600c96b12aa070c06c8b9117df2e646004a0592d624e44aa819d12f238444ad8735080e1db448c81210ed2161458e459d880e1db20cec19d12dd166614c84799bee0dac66c429997f637e421d8dfb088106764b1819d0532281407984758e4a04842708c4319220ee214cc19d1c2202ec07a80ef1272255449581c31c1a25f42aa8c891af22434429883908822fec62e8ca684130dfc392812109c2375c007820913f1076e2db86231851067670980bb03b60a643bd896b12b625f439a84070a9a2c7c480890d120e1c9409087ad13f6216c4488af10ece23ec2c286a312f6143c38a84d907720eec56483170b3a10c421e819d063e053423b84790dd10a660ed8e1312b6101c4b589390e4a04843d6859906ee37cc1fb8a8907720fd44958255041208040f9894703860534195803908f211d421e85f710aa25d44078623043e0a622ccc1210e4a101c39a8939017625544e0876d06ce2fbc5cc85991bde20bc48c81b9039603ac06f88450ece349c039800f14861abc40c8b7d83ea0b120edcc5912fa0dfc2fe87250242375c1dc8b7d04f20ffc217807b0de605340d781db125638564df8c8898b317f41bf872502422df46eb83b9001a002c13c842f00f61bcc1ef8c589c270484707814b009e310a708c37f1c1f1c94090814b029202544b04a0582422812653c395071e0cdc6534e0d92aa02ec5c88ba29a9318dc6a44a058e4a2814270850f0a02140c29484750b2a067c0a3459992aa1cd42038598814b1ca42a6874b121a216c10d8dfd039602922ccc76d121a24643b48e0d0b32179c4be476d86ce216c41c884b0eda10ea706c73512aa1da43d785850b3a25ec2878b970e2208346b38a1c9c17167421d453f8b0e14fa6f7c9391256070c06c854f1bde2e64496897d12b6214c6fe8ba2972f250c5cb41f3833a07cc2184e09887610e404683230399381e6f9839c9c0b0ffc2038a9f12b506961c181a49c071abc5b04de18a9e070c45786f71bc1364e137800e8feb16f435787f51b2537be2ad8dee9c03319c5264b7d86fe375c5be83b8925b20a44cd892c9bff10e421d83370399100e39a8367172e100c0c181cd080e023421c4d678d1a359a34dc69b17c537f619584409bf70cdc5c74df9836607043ca4df78fee2d725b8c36906d62dc262ec41118b92d765ae838c8edb29344e0843904421db267bc72319ed37d60dc85a09be703846f8c0f1001d250e4a18a4c97230cac5c84def81b21ca428986ff16512fbe10d8bee814b1ca42a6874b121a20e448089fb071a0e54052836901b61e044d287b5171e1624578476d818e1db25f7ca4d12862e823f2c9dd0729069627481270172069428a476197de1f92376c1c90dda145c2a684150ec2281a21ac38309d2049c21a80b89167224425e88b29bdb09dc1bb85cb04660c4a63fc73b18fd24de2e589369bd703a407e800e98fb048463e800e94eb09dc53a8c429bc30364636468b8d1617e26edc95f04fe24924c2c27707690a4e14989848a1319d403282e485271c642848293124e1c744ab81211bb6079c5858de09bd30d743754d95988636540074de7849a17e26edcddb1bc30ee41da8c4304fe33d44afc1e712bd376e5858dd980aa053234bc12114351a1e4a386970d0e12526e3c68f0d06125267ec11b029533e61238235001d224e120889299172e245f5440988120ca421c498b8696262a56ac3bb076a16bc6214aa988ca140a50bca17092927a62b584948d3b17e434e868b092a158452e493784fa18623bcc26f126d07ce03b81f28edb06e467e46f380aa01ea284c5090dbf1c744ab450985261c6428489270e3625e413b812107761c5452745af809a33d40a5896500620aa2284c38912c624e438d89790dbe27a44be85af12ea28746ec876d12f614f4284877912d5142614989270dda1bcc38c85131256077c2848a2e8ef30a4c62289268b5f16bc38d89790526249c0908c8a8b5f258c49c86df13d225f43bc897b0b5e083438d89790b8618b45468de08b5f0ce438d89790eda376c29e81af0b5e16d42c88cf893d30a4c49381210e3625e41c4871913d225d450e8ad512f61dc42398cd314ca371c55482dd09292b563138ad493d31c6c38c85d113d12b5619c86f30e320e3441a89910f36215414b8bd717aa095456a895a9bcb101c4ad4de38a7a15544b685009917170c669893309ce335236fc293124e048438d89790e3211cc3d64509824211cc6108cd3126618c464586190c26139c13e86df092a14240074de1950a308413e800e9bbf310c598800e9a9b039c6a64ddd8d1217e26c8c5690929) (q (ReplayFast.packedGroup 6 0x1ecc42c843c88a7186c15789790c7a23ec4bd40938a9e070c2068965131a114c4d5809288a726343f38851087a0c7c1988323066625ec5e189f5001e0e740fa80bb1351024e2a78735081a070c45785890b0e0db409688450792290c0aa82b905760afc4648255076204543e687d104da1e043dc806508a6035c001833109822e0c04948c98b12161c464843d10b222d42d28b4d12f6016431e82ae91930c7c02c82a8881725544c4840d025a2f6c3e489b307ca102c4a347c997b624aa205c95b0716102a038c3a900e20eaa1c5c73506ca10344d5884513f631341e48b6b0ed202a4292838a881720bc428899d0816031c4d3478f8b1237d206ec0db08ae03744ee84fc80db0d94206840500da214420589a680db0d94202840d135627ec62688f10f1e214c42c892d116a036c036478f8872102c1988323167a0452036c25500da098c35e4405818e23220e5c1cb087e02442d240dd81b63142038c07109ee1bdc6c287670fa20c0c3dc4071814204543e687d10f921ee406e8303003e26e2036c78f0f121e043e8811500e201b42028d110e622dba5edc1c3197d269e4178851133a2b1421c80db042a0cc419189a691cf1aa44734bc3809a18f4159496581c2046c02c814a91970ce46df401392de004c4b144018e521034200874b0d6a3332009c9391196004c62c80a509c2255c4be8955081a24cc4958de307e62c7c4b289469267070c70a43a7926611cc1d348cb9272004c62c80a5002a13844ab89551256103407a8501118e375c4bc87210b9231fc465895b0e6a2f1442889ab13f62f6c5e14dd79256070c4ab89ff110e1eda62cc0a50026375c49c84e112ae10346f08c59038602ec4d84de192da316620685010a7a31644be4dd79272375c0528957081a0e246f081c30876214c4148a1d1589378600980151255375e00984e1014a00544ab8365081a24ac0e1843b10a620a41c780bb19fd365e23385fa89471aa42514815907a244c44587ff0ece042412a86a31029361626e8114968b0dc408a4ae38e6a35ec4f687689193137457140138026258a3c8c25f1689018612f8d7a802724e400989751192070c4c4840d197e25ac2a789bf12fa04b43c88851135601844fd876919cf1cd43dbc3df12b51e462068bc480c316142c487911b09004e46480a5131210344b5854f038626fc4be8bc510a227ec4d58857025a004c46b89790ef62a0c6d585870b12166c37c83710ece349c08a86af0f9a1f443e9887718821ee40308337007a1eda009c8c9131210344b5854f038626fc4be8cbf178a04b400989ff87ea251a009c859116a25ac4ff85890b0a070c2a785a519ce2144206832b0026361658e89788027214c4cd8851135610345418dab0dfe0dc450c84f5022a1abc24c80129ab7256c66cc3db128d32fe4b5895518fb03644d8cd850875232649588c9127124d63848bc2919324d44c4840d119225aa3c8c5b70c46097c5418dab06e2042408a850d0f9a11bc6208607136208961128790963b27ec4d58b1c97870d8c38a883307550a7614e8bc300852c762398b1d074f04241d34935927231f44c4840d12d624d44aa4c598512316263ec939131210341fc8c2792aa251c1b28b5490f316143888a350ed621e41d443a78e420e9c1d582550df228d43b385850d462b62581c08b0b49235e23987210c5a170c5b988e51acd1a0646b868094e70cdc0e0843e94b703644ce49bf937e2c7a4dccb030ecd26260528956930b0cac6cd4965921a216c523493592fa1ca42a68cbe91cb18643098201184d233e04781cc91970de44fc45af935e26ac206825f15061dec6d5898906de0dc40c986b3022a1f343e885af0f0123261ee83f707e6256c4be89470e6a291c2a689b885e721bc17982808f23115c2f4477b935627ec6ad45af8f720cdc5e143cf849e08ec00740b584520e52052c0a500b202d206fc0f5073a296c119800e816b1c9405280b501be0f3a251c9af13f6181437a8bbc879f048470989691be10c4e1378a950b8e07ce18983cf0415037e0708119029502d64b78963016a1dec05281f312fa25e439487250242037c702892b00b2070c644814d120224344fd885b15e223ec3b3843d0b0a25ec351831f0a1e18f4374871518f902d64b180a5016a07ce13b872302420ef44c289690b5e003a05ac72501690676079800e816b25540528cd9024201640a68d9704e6095405a85d112d224d40d7819d08de384c05d8e0512f225ac49585b70a9e1e440f983b91bbe1c54018850f0b0a29cc0cf8de1056601ec03e84a28f2301640908969126a25ac2a78e05029a06bc05d837f153e25844b2807d1bae128c159803107c6094a251c61f0c7a181c4bd88cf119226bc46586a910b6266c47289150ece1dac21e86f70e62166c19484fb16c2128c3c84dd78a9e02ec6f085850a1e1364274800f09ee00c444682b3135e187c3034d979bae07cc1da4cd9814a037e02c80df1b2d02d60528cd9016931f604d8960816b384c05a8974926b0484270893518f902d602c8121029a37bc0f98965016a349449a82089bdf0164090814d07720ed438a8c4304e6143c5398d24816b18ec02c8121029a0dfc39f8a9f12c2259404d8d250566121408285f1016a1c5a66cc0a519b225d26cbc1211c2625a4075800e99b3016431d877919b1037e08c80df0295) (ReplayFast.packedGroup 6 0x7ce07080f10e460ddc6f98d9504fa172c0f94bc583822f12184c7710b5616cc2b8856313ae125467686b90e761b9c185830d06120edc382865a978b0cc421e496986ee1c940908e0f12d237ca13cc279086128ce31e8a32970f251c1f9892a97071a3454787a2964315143a54a9f87fe2a7a581c98d12712bce2db8623170d2ac63918ab0954b009c0198c4885af1ca442389b514860b5c3a44005800a25ba358c1c50f690f164d589fb1af62c843b3423b84760f12002c43309da31d40028954893b02a46b04005800a2a94358897d07ee12744954aa5800a101c4ad83df12f9001621984ed18ea00144aa45a581ee24aa002c0050b4a1ac2418c9470fdb0f8449545a5841a1ca42d246b1886620c22d2c4150a2e07242a68729080e1034207841112b60de4358839d0b4a02ec3f68b2910a61f5426e8ccb154a02446b04005886613b4002487d880e21f2548c7290dd21bac351865d1a361d9a42cc0d117051ac62a68729116226d43a546118c221b92305c4e9024e143a205c4710c1500160018c750d622554002885907fe10342038411081e27b44938517039225f42a68b1f12ae256c486890b0e4a0ddc597885b116a34fc1dc807b08822a44093807d00ae0c7c4bd898d08160acc31c897493db101c6ad487d87b6256a002c00318ea1ac44aa887d124e24e40e48517081e104420688af019a25f464487ed120e214c3ea88b111220a6465d89f1188e2a943e7840b000922be203892b110b0f744ad440b8f7a220c2a687290b4a132433b840b15e521f600186b110b3249c4be872908291cc62c58885100d1ac64b78c7b0d6220c20d1c377073a090c119898d1bbe049c27483bd01720c5c0d146b187ee24ac67d849d8a9e03340e48517178a1cc442c88b50392145c358849c8f1f0bdc0f1473190aa21643eb88b5160604fa358c5890f1e22bc458899b158d127628b85a50a7e214442989fb1336145c563889d13da1ac2205c499093a102a358c4c910fa21ec136879d0e621ac263ec3150d8131ee63a8954886b1c9421a48318006249a2cfc0d30a2e15344dc88b1038e2c0c41843018f7a2d84441859e81170c0430240458a2e169409f808b113a132402287ab8f56220a63ac98912c527b63b389ed0ed1317645584df13a931664da872b16b93146394885110a627ec4da8d790ece29242a285570d5e19fc1168b5c97b7156c4df4bc38e5220bc4c889fb10aa241c3b3843b17f62fc45248b1f036a1ed425386410a8a09b2002c51700092e0e01f813e822f13744ea40058942001408b4b6f969a08441108b6f1492243442d883917e232c25b7c0d30ce219845ae885317e232c450989910a8a241c58f4b5d905235e41c7854517952d3639480d314ee1fac4c881c5120e2c7c5f68ca119812cf6195821b0f9610da565c5b1080e264442a897e95932d4c6ba8a7686871ef4456858a83c7078c1a14a4588a213f24f6c589193926e64148d68931325ac4c4800312de249c570897c93671c8c13b89f69313000c493896f12d607245cd895b1312153c4d3c3e512552626001892712de25ac28b80d3039224b442987d5116231745ec8441154a103467087cf022e10161b58404919322ac1c648bd8e66161c3b448998fc2057a41dc6791aa517fe00e888b014217fa3fac46314da370c28147e781e605123e4c8bd1589180612f8d548bff10e421d87ff011a0bdc6e5459b8cf2321a28ccb371485114e39483650a2610343fa8519105e21444808ac5133a114c5248b1f003a031c2a28557045e2b2c0fb87fd108623c228cc365081a26ac4fd89d50c0223c227ac40d135627ec2ff88f088a7103421d8e09030a2e144f68c4c86f710e421d8409011a08c60d9806c838708c413882ac81bf1cd43d78b6912320cf4194885b1072212c21d838f0306037a0bfc5c51bb9000e001896e81bf03640e640159a2e272a009c4e318f5000e4b180030026037c00a40a5848a280a00ac9550006138405280150026255c206897d126624ac07781c31356313402c81090a0205fc52241c38e520d944178901196900560018013002a037e270896501be0dec52a800e802b25542298989081a000c09680151256070c5e2883b10a620a42768ac5133a07dc06180d50f02226428c44539312000c206812d09c2005449581c3107610345e288511356313442c88b510a620a4562899d03ee007405d80c30f0214043e6853d0f1e0452036c7b50f2a336c5ae400392d6000c052806d12c5072e0a58109076101b60e5806c8717251c038c3f3126624aa036c06d12fa255c2068933025a01c2036c12d00da072e4ab897d0a9a0e2a049c3e1128d01b61c48957081a01b43e4845307c2024a038c54d163e242c45a878f120e22442068729120227ec3b3890d10b626ac53081cb05f601c43da86ff18822b2400f84f488a7070c63e440b929e224463a84f48717103458f8901121a27ec42d8e0b15e1024e4be87290a9a1d2c4ad838b120101b61b2897d0a9a157c4a3822900d9000e4b589631312004c206840b07ee24ac1ef83f50386256c4a3809300b2114c2cd843d10a226ac001459b863e0ccc159863d12f5114e4c6839b19f9000e02c836d0e6a070c206812d108a27ec1e48a4316d61da43b3815505720aec2cd86a312ca26342298255076204543e687d10f021ee403180030662))) (q (q (ReplayFast.packedGroup 6 0x1eae488894689e30b0c1ef83e3128e24e44aa80d91851031e063845386d60e3a204c55900ca05e21a1c343124d0d1e0e08440858700044be408f8ed60206399858a800325ec047834701a600042048956800300040478347058625e4040827708a6292433586bc88a70b0c3948901121a27ec42d8af10ece10ec0c486ad0f550d1e000808f0e52020414380050b2e0d1c4ab83650a26130c5248b1f1b16114c500897888a700142cb845309e22d1a1a3c001115e251c0478081000a165c5168a491b16090454f895b01be25e413b87230c5e29d40d38a7f155a0d1c03d4a9f8e5227643f64a2d8e52240448684c313f608c447d876712ea26ce4bc86a313650006208840f081a023c04080050b2e255c1a18927000225e413b87ab1492362c500c62f0b86360a3d5c90d10b620e45a98a770f5608b435e47ab86d21eaa1a1c40712b6103454f8956811f023c1a18cbf115e26fe5c389548687023c203872912aa256c1a1840b87ba24aa1a1c1bd13b2243442d844106663362047c081000a165c0478343081526de480890d13f6216c3b386c7087122be1998a7d1a55102e261840b1a56251a205c92b07e625521a1c729050e156c4ec89bf120224340e081b3135627ec42d88fb0ece10e4356833312aa249c4a387950f9e200c4b4895707b6256c48f8d7b06da361413481fd13bd023e047808083bf01640ef408f881a2554493896912ad02064be808f12f6020449c8729000a165c5ea8a0110a2214c35389fb136a2bc458f8bed0a8a09b41a188a3170a162a040c93916de0ce4208840f080e1ca4002859712b632444958343039a02041f08947043628b21a1c3390e52110442989b519422c7c5f6840b0a8a036c06388710fee0d0a047c97d12f624e40478729136e0ce44aa892b053a10e442989b51a56233a14ec9550e5226dc457408f92722d3419c808f12aa249c4bc829d12aa1ca421c8853136a27646958b86919f0fcc4a3429d87fe101c206895b12ae0de439183b9076e046413e83cf1c0d023e5a680050b2e25544ba8d8b12f2189c19c87291a46232c5248abb0d5a255c486872306ee216c21c844107fe104404783b7119e2e3c12a855b0f520a725a6c97d12f624e435486251b7625544a383db174e256a543c725150d2d1e206872911f6243c4ce4b2d904608a459542c38e520b0c47d8917921e16c2204c99d1322215448384088587034c39486a911f62464489885b136a35e421c82c308751ac60da86b0903b0d945a947ab915632c43a68dce8463216c41c843908760cf4194823084cf1aa43358729149232b46c68901067a0ca44d789fb168e1d9c0fb840d04cd127e10f832b080e189c3378a4710a6215442b881d101e21d447c82e5053e1b54031849f00861eac26348df939220bc4d588f104b610346bf87690ece0cdc0c98b4e90d707140f14827844629dc4c88bc310aa241c20784110c862fc464a85571981204e6148b550e562dc23f9c65d14911dee0c481cc8e9b06d45f246d1920224344fd885b19b62bc2338c36d0e5226ac42289fb15260f243b38af10a4a21ba330c3c703f609a2261c729120224344fd885b0ece2bc421c843b0d5a062419e81cc853b19ac3a3890d10260a721a1c829136a0e346508bca85872fb42a28329036a0b0a000c729081e1044000833d171e1ef4456801711be292448089fb0b162ef2161c8df067a1ed44778333194609b4480890d0b7a1fcc41c82c306d22d4a00bc0d30a8a1dec59640018822103c06986a90e52000424385570ce235e43a6891309860d0c5de40018822103c5a680d30cc20714220885310aa26d46668d790fae328400080170a8a1e2c6af81388cc310442078b4d0d521ca45c787bd11061dec65286611942242443a84c70da11dee06985450e962434483883911222d4c3c98021115510263948bed081a2984204843b0e96328419e81b51981190e06987290e9635e4486885310722fc45a98bc714ed102e22087eb10a608845ae412f84be103439480050b2e34045fd843b17e206d43de886b115a04bc3bd890114921d2c2ab8a130c82190c3b38917104e102a3bdc58b0ef504be2a284db0e9624044d58dab026204bc5944d018e52214442989ab13f61dec4da8dab0ece1d2c08786af0aae15145074b6f8672103c2088b6e99c3214466dcbfb087606246ff45af90a2215440785ae999b26d46508b5c997f06f45ed4cbb8b6e30da4dbc9f1136e276206fc367080e037a133cdd304cd2d9e19c8b6687771ba437586850d810c361bb83b70776069c057898d07be0fdc2188101061a32d601382a899331c94189c24518f60ddc1ce863908660c4c2c88aa50c16003a63fc3bd160531ee31e834b18ea09cc15541618246058405c4c758c7a0d2c680807a988f020c0f14b838e4a2a546ef49f592f221a63918868931709145c14309873a27d4154414184ee18cc3918c9918860eec0d38141131509e66f9837709a20c241ef8725024216445448279077127d602689f483bf077c076814e96471c845914b838ee22e0a259c0590c7a13443b88c490616090c259846d092231ca185c63d00b20abc159830b0696275c56ac11f0299092656a814d04e6275a0f9c635155903864bc80e10e460ddc623839d04fe36dc1e740e181c20f3c0f94237849208dc0074c4793ae05240a7811d0de5) (ReplayFast.packedGroup 6 0x1ee403988a711c20c5e35a848b0b150c364bc840b04f31ca4493805d12f600145ed89d9036624044d589fb1a4e37e43e7827912722594581830a84f32a0c5a28daa81db249c4aa805d12f60014219837701da09e470740ed861a256c4be8735124e25541bb80050b2e10cc0908db10e4a25a45448e0f12720c5c05d80ed086224ac2c889d90a1e243426c885b1a3e0a64433851a861b2554493830d085a10bc03d800513ae04846ec430d86ee36c214ec40712b60ffc040418592aa0ffc203895b124e10344ab83791b6102061bf8db1124d017602e8293053a0614040895b0b622e6c39a8acb06ce20bc0de81b5108a27ec52183c916b21d9c3b485250d621a9c3ef405d80ba255214ec1851bc909de3918277077d07ce4ce8956830b01740f981850d89074e0c5849c830b074c04080cd00ba13b421989550526262414e885110a627ec414838f133a1be44ab818511f627d20c2c05d12aa020414e885310521fa40c283c117460b0e20880c7019a06f456487e1171e017c0ba817b0a8e057a14ec081037a11040c283331745074e040805d019a06f40c283e30347255449c8b91128d01760c28bb303a617f40d189570e3a00142cb840d0102017414e895b06da1cd45558851135621144fd866d07922d643b481570e62023a0e9c1851766068c4bc8957081a020414e895b0f5e27ac55541a38102061402e893907ee24ac0de810707ea251c199812d09da10cc21f88510e4a27ec0e98277061a0f7c0d141d392f22dec3db4107880e1eda02ec05d0dbe01740c28957176632e44bc8721081a020419c81bd087e21444d589fb08e62c7443c83a680bb0ce40c2808100ba1bc416181d312de041c429899b16fe2eca0e9c18507ee017404081850e3625e4161871912562aac429892f08e6308453281d312ea1bbc4ff41d3879e322a02ec2c3000a020419c81850e8a04b427683430e460a744ad87350c3624ac2b9805d035e074c21f827f10a227ec3b487670b0a1a8c2398ad88c370b0c1a1829d12b61cd4391808106720614555885110aa27ec40784730ed21d9c2c286a31646142c30f862d0e2225d430e8255052e087c4ff4343867225e414e8b6912b50b0e203895b053b0f7c0c2c6c3058606140f9c29312a9061636182c30e3a255c36182c30e361c64219837712f2061449c8277077a0edc0d3898d03e610c418d861a83e709dc0f98662830b1b0c161871b12f225f419c818512b6101c4578439128e214c4da8d7d0cba362c1258bea830b25f40c288af19b1061604086c3058625f4149829c81030204149895501021c744ab892701021c6c06f416f92f228144ab40df940a25e2040c6c305860d0c040818501be2144429884513f620a449583f702de255206fc1850102037c00285970d860d0c25582c2839b042c0e644ab925625fc1fc8439087624fc49e833d06520db439a81cd09561b220c2c0810d89042e0c28b850df20eaa054c9ab108a27ec6fc88030f5e023e1b687350cc235ea040c08f01be0d0c4ab895b06da1cd4085808110a2214c4d5884513f61fa46bd891f078e0f245ac87af0ece07ec054864702ae09a4400880311de1e041368df9058a018c2ac80d702f50206085808f01be255c36183430586260421c843b05a60204488462f84aa1af2085c343011e256c39a8339087221444fd87690b0a037c4ab8cb9163a25e2047c08f10a620a406f895714b61b0c16183df12a903864fd89ab031e062c51a83aa811f0d0c070897f087210ec5ea808183660ca419e80d901be00142cb86c306860b0c4ab894706ca313c4ce8df90f6a1ef4417883510721f3c40188ad135627ec4cf8d8511e2023c363876b01021d9a047c9fb1272023c4bc82690c5e07dc0fe897502161ccc3fe40e18d860d0c1618439066624ea047c6a9011e23ea06fc34301be03843c2885110a621144fd88290f5605be063895b0e6a0d9c4e08a4d0ed20f1c1e480db03f205ba3d5c6c3058624ac1fb89548c5f18bc449478586861e1407080df000a165c21c833d065213c2364c6c9127d13c621d84f112b51e1606f834308720ccc4df46c98e6a1dec3b446c58d8626ca278c1cd0ef61cd41b3876909572cdc0c1416f831e1e12070c6c31431037e49386c309e2038406f88531052256c4b48dd112a9037e36182c309e20d0c21c8333087606cc04680e1000a165c4ad89470e6a0fd44aa836701b2037c1c78979105e20dc3918277108a27ec1e4876702de055c0b686a30d8a1b2464e89f7095611444ba40e18d8613c41a1895b12720ce421c88531052374436184f112b61cd41a18b67124e00142cb82c3086625543d580e1093e25d23bdc43b087202343bd48158e3a205254fc71d153d198e1bf8d9c8c93198c32447918e3e1e42566c63515991a6e11c869a8d2f1c9434b4b478de22fa240ac72110292c7638e8b1c89eb0a4c27a4ae38526300255dc7251bdd2ab63908bfc85130a4c14444a38e36128a54fc41715c529fe3918dec94eb1c946ef47378e463752324c7370c91235614988d48f23188c3c8416187060582445c29311151ffe14987fe8c171c9430549378e4624da50cc4f11367269c16148938b86224a278c2c3068626cc2784a018df613ea49dc3df127526ce1ef83e312aa251c06c897f0666214442989fb10520e541c782290df228644ba88fb1365)) (q (ReplayFast.packedGroup 6 0x20bc41b89fb138618dc26885f30dd61b84227830f0d46275c51785b30a7a15cc2c2892b01b233bc27d410b92d601744bd808f12aa0a4c21989270006042c1068119061624e2046c29310a620f44898a6108761ffc04682f7039904660a3810b924e023c4aa82930866000c4b5805d12f603b415686370b2e042c4ab8317127201643bc800f02321c941244317862e023c4aa82930866249c001859712d61ca46488ca70da224ac4ad874b0a8a155c4098092862f023c4aa82930866249c001859712d6042c7028956855b18dc02784671891051e394808f12aa03b42e8896b00ba0a4c21989270006165c648821b1256251c0a086d114921d2c25385450cfe19043b3891910b6212c201876c8283101c3b6410b8e520a4c2068365158a144c4178991135627ec42a87ff0ed21d9c181877a81db25ac02e897b011e25541498433124e000c0a38979062e24e431980ed0ee213441e086e10dd233b41a5856303ae28ba076c96b00ba25ec0a38979062e24e43198975011e25541498433124e000c4be814112ae10041068229128e0d4c076865d00b213445198611055903b61b2840d0e520a4c5248da3190e2404483808d135627ec3ff8c4d02160bdc076414192f2050402c8bba88031ca402e8293081a0d94562855f105e26442a28557135627ec42a89070ffe1d9c5308c9505ee21ba18bc14712f225d44b5805d12f6023c4aa82930866249c0018223062e25f43b883a713222154268863107821b8467686950ac6251c51781af1bf90f063b886b70d76275c4cc85b486870c7c19586eb0d2a251a18bc08f12aa25d4111896b052610cc49380030b2e32444958ca712a20c5a0a3c97512d601744bd808f12aa0a4c2198927000617f42db8343080225f43b883c112ae016431e84d118921e0c227894704522b1441788351356267c62685eb021219743708c7309221ae423689d7154a051a24ec4950e761d7a200c975068625ac02e897b011e25541498433124e000c39483c112ae103402c863d14663124237844f080213d44178901158a177452444018b6e0a4c3e4820d0452251c1a982ad04aa21043ff43c192ea0d0c0478955052610cc493800300b21c9409082488687023c4aa89390686255c20682888687249c0478955052610cc001896b1272088c31185b700ba25ec1a1897d0ee20e9c4178835132221143cd899f10aa08945c685e908a228fc49381210e4a24ac02e808f12aa25f41e082d307c6256c203873506ce0f241e381570c8a1a021e0c92b0866251c1fd832b06fe0a7c14b825504ba0efc1ff8437038237146fc43a7949a0e544ad80d9134d0d0e047895504460a4c4b58433124e000c2cb8729192230dc4958ca7062f1db44a3430988d213fa134c623044616dc144895904d215b44ad88bf0e6a1364571426992b215b439f8268851327244698b1a84d3265445f86930d0a138c24a42678e820f4211bc729081a0a4c4e488cb051220bc48689191356325446f888a8307088c0c141df8b8a1a0c3cf41838e52189c618866b0dfa2b3c52440a5802615b43b88ced11d62652047c389011e10cc0ef892712d6255c07a871d0006165c052897d07ee15b41ef80131256276c28088eb12b61c54699839d07ea24e41e7894712ea127c13440a5924e0e24047896b03be255c38e840d01ea060c49c80a50866000c07a89391a66140429e872912ea01640a7874b035e275c2d485a7120224344fd885b0ece10f4351831f046e25ec54886e70c3e18cc4bc865d0b6e323211bc9390e52099c6298979128e09d411e83088307249c1c4808f12d603d40c1897514060f3c2728cfe8307077c21989270712023c4b580f512ae1c74001840d119626144a3831712f2060c38a84e5046e0e720c1c97b0e521c742068501141a14f42b0856b12561d2c24a8901121a18fc24d884510b6256c5fd8a7306da10040c18d6a862f1ca438e840d0c4616bc5fd8a6108760cdc0d78149021236ac41e883f136a245464a87490e962bc45c286770a3e284a186c6730ea109e638d826684d325ec3b88ced0ebd077e1bb89270712023c4b580f51c1d056e253815a830b188c2db85e911821d2a0b7c6231975023e047871b0e3a25540b7892681db1ee403987d1100e361413481fd0ff502e605c870712c1023e4aa818501da255c0ef897d04f2001402e83df12b60fd44a383f71256339c2cb830d068621445e2843b087206cc19187bd00e622b44718807062e2464421884b011d0c5e3b383170ed10d0e1b689ab108a27ec6bd8a430ece0c0c323808f0d6a2024471430d86da01745d0885110a626ac42289fb0fd2247c6bd88ed14860f243b387690326095c323815502ae1ad443788db11c6156403289a50f7a035c0e0817a84f3001402e897b07be256c1fa8947124e13b42fe82791272262c259427986da2acc5d041df861a256c0768957124e2554002818504f20d0c49581df000a0d0c49587290b2e0174368874b0aae233c5d0872b0ce221421a1c36d0e5201745ed89d903660704480890d135621144fd885b1af6290c3b38a6105ee2d4213cc30d12b603b44ab892712aa00142cb818504f224ac1a181df83be24e21a1c36d04be2a0c54f89ab19c10c36076895712aa061418685fd08161ca4002859700ba2f6c4ec81b30382240448689fb10b61d9c3b48a6105f6) (ReplayFast.packedGroup 6 0x12ae2e38dea893f13fc248c45d092911d6041817a885f00a40138c3e885b1c442e5819c83570f9407f800d070e02c405787170a1e173c24986590b2a06ac1e843a39912032c20a890d045a086442d88390fe232c466580830745105664480cb1655100e1b38729052619ac3ed8901136e21144fd840314f506e65248c950371100e521876704322f7a19ec7290fb6243441c885b037a070c2208c8308220cf403641b98cee06e2118cca113e232f4429823110e1084e22c85e904260b145ee44018e6a214442989fb136a1ebc3ed8970878b1cd40a98589146a0f221e0c4070452250c4bf43098e1a1cec39e8308877f088c52643b381962ada1d3c33304523602179c63900a6103465f892b0e52105438e824501e60bcc1bd885110a626ac4fd89b515e22924395867d0f16229c2c5866d11090dee3948415087610e40da81c506461ee43de88a70686162c51e42f38a3a303c24a844f025f1a3c2fd400192ae10344be87290e3a014c49c8a4710a227ec3b386a310a626d4169805d025e00046138a49163e1cac4bc862b0cba19f42a285c30e42185411d82f2869723ec69381e2868f103c2088347171d0826113821504110d1e5098ac9138a1caa1a1c67d0cd221da18bc74111990b662038729107a26ac41f8847136a214448a83c9192a292458f8b9f15e2149416c430b83c60bec17a85190ecd073641182291b36243419181cd10b606d421d41c3838606ca17bc40f0822208c114890d039a216c41c844105e332cc3a642ad997e102a118c829046109a634785f282b709a40ad429d8e861c5a134c1bd01962e620adc367080e0a4c394885110a621144fd8829136a0f2457889c11492179c0c78525017e056a124c71d078908de42d883917e22e3c118ccb30fee02fc59d422f837a032c4d842098822103c65841cd90460cc44868d5d0f29070610c822d045207020e1c219045a08a40de80cb0876214c0e0c829136a0e3c5248c95197a0dac11741b99b0206e419b890d197a32920d9c1bd01961f2c21d419d98ee34620c4c56f141a31dc073800e822703ec6998cc481db1ca4149882f105227ec6058814811f319411b40818cf22822029c08112f6014c1068927011e25541498433000603b408984630c6e0ab44a04113811e2554040897b00a608344938975143a08a449c894700b218f417840f38b8a3592071c56113d102a6071819c8103014c1068927011e25541498433000603b4040856d13b603bc00780a9127201640b28975045203cc4a3895707c6256c08989790c6a070c510831f13ae29844288853135620a448f88dd1339044e0478955124e03b40408053052610cc001856d01de276c00780a9127208340b2897501e608a44a38957081a0f8c4ad85970f5e2da448c833d0652216c11884f08153255450e821b08c61a6c4a340818d86014c1068927011e25541498433000603b42cb897d010224e402c816512ea362c13c8a4912f202a431a811312ad0596231863b028f288c3f38c3e8103014c1068927011e25541498433000603b450e821b028e118c4a38081028a1a720a3c08f12aa25f407682930866249c001853d0ade2c7c2cc892a8153243441c885b052610341bd84c280a7249c0478955052610cc00180ed00a615b44ed818901de016400780a912f61dc451781d7028d02a6047895503120a1c0b28957081a014c1498433124e000c2cb81b312b629345cb882f132227ec42a8b59015212aa0d9c053011e25540b28957081a2b144c8885512fe2e8a0c4c16512ae03b40478955052610cc493800300a615b449c818912ea2e544c189790e1a32e4046897a8313249c076808f12aa0a4c219800300a615b449c816512ae0d942068745031225ec2688771014a28bc13480bb035e25e43188343137906260478b5712a905960798052828f18f41a58a3881e7249c076808f12aa0a4c21980030ada03bc23a892701da023c4aa82930866000c2b689db041203be0798c54811b1dc45e9408188d60732029c08f12aa0a4c21989270006165c4be872900a6255c2068365158a157c4178991105226ac4fd8855120e02343ff8767087629240e081b3197a15741818bf280a725f4047895501da0a4c21989270006165c077805900a6118c31d8c4912f6020451688af1492251c32e8b008103249c1ff8aba80a7249c02c808f12aa0a4c219800301da0a740a384d10c7a0c2c242803508ea18f4493808f12aa0a4c219800300a602020a3c97d011e25541498433124e000c2cb824881df023c4aa897d01da0a4c21989270006165c49c81471256329c077895b15ae118c4ba89510125051e047893912fa1ca44aa892701da05a40dc890d123229243a58cbd0cba129c29e818912ea051c231898307fe101c4ed85070e221c54383870d12b603cc2fc800f0402080c0b283be83130a4c64a8caf132221545fd82f7194a284c578818908750bde19b834680a710bc216834b13ae01ec02983b3029909264bd8d8b145a29220e6c0f30a0d051e39482930372243448c8a490e9632f43b384a70c8221c423c899110aa2f54523867e8233170c3158aaf0be624dc085c035001d03b60478955052610cc493800312d601744bd80ed021625f43468771151e04641068d668233042c4be80ed12d601744bd808f12aa0a4c219892700061dc43468a8f074e))))) (q (q (q (ReplayFast.packedGroup 6 0x251c1498001143a060c0d9897b125613442b783e112b60efc5cb882f035e27ec60585ac80f3014c4ba897d00da2554049894707fe101c208840f12b60f8449581bd019603b403c84411b02070442940799272014c049894712560cf44bd83530c7a134406581bd12b60dfc1498729025a10cc0f1807d0106044c4868919163e292429e865d0dca1a8c3b285850b5a07bc0cd819900f209dc36082c904cd044e41c87f1072a0e3c0bd8175045a0dac2a488ab113103b64aa897500a6287411b890d0371024e17b81cc80db25f44ba800109da1ca40298093128e01b44ab840d01da24e41f9892b037a321c21d865d1b162144268863d06a627ec37286a3026903b64ab871d081a024c4a380010b2e13b44be805307b6256c1b682d907562a0c6a88109120901b64ba8093128e00044be805308660ddc076895b022624e411e83f3073a24ac07e80e9173e003c53f840100d9044e4be80010126251c43e80ed12b6044c276872900a60fcc49581bd173e21444298855108a27ec49789b50fae2c7c65e8c950aba21c4246887710c2206409a813105f6300c19b871b0b6e188c3de821316da00fc0648138826325f4394800109da024c4a3887d01da256c02983f312562e7c42889fb026a1a8c42989b51492197458f853d022625ec26881310dca0b9c17788b702de25e42168bf7033a1c34271865b092905be4be8053173e214c4da8b1f0aba325465e848d103221c44308855101e24bc42889fb108a000427687290b6e188c6938be1042504d63b3876b0e321c6c2c289791aa22c62098c97d00a62e7c42989b5163e157464a8cbd091a2064438886110aa203c497885113f62114089897b000213b4394861f0c622f844bc85b71a4e084a089c33914fa3322076ccd9012725f40008053104624044fd809312ae103438e859b115e2bc40d781bd12f6161449584d11b11024e4be8823121a216c00080530126261421d8939037a044c495409386ee25f44118907129e243442d86790002014c1ff840712b6024c49c8113156224ac4bc81bd0b6e09e4220897b063e18f400b820d131a0e6c2f584e51421024e1958441037a102a036c97b0c7a0d4c00bc377073a0aac07e80e91b2500064be805312d604d44be806d12d601744bd86370ba21ca402982c30126255c38e800112aa034c00b899d105e26444fd890701da1d9c58f8a4912f21abc2a285570cfd00064be896b00da0b0c0298cbf1256233c036897d12d60b0c029809312ae32fc394816f12b60db400089390262214442989ab108a26d448f83c9163e292429185570ec104c6049895702de256c1b68053058601744bd8a6108760b5c41e891f02620bca000c97d12d601b40498287000105be16182ad00a5024e161805d00a6024c4ad82cf12aa0a4c06980171736056c4e08367036a071421c882f178605ba167c2c300a632fc49588cf06ee024c1618053197e24ac02e897b0c6e0b4c17a8939048a0c4c63d839d01e61c1403c80f7059e09bc10542f5858601744bd8637148e214442989fb136a292432e82991842182c4bc85850e362bc214cc23b079e365c00740938586014c65f892b05322554049801780a6034c00b8853105226d46bc8ac90e5615142ab8870802f014c3948293087610e41bd81b5038a0c8c00b87948533014c02e897b0e520a62161c05d12f61ca40298407081a256c4ab829912aa0bd4161892b068e014c069834b038a0cc422087eb10a6089c6bc855718b10d2e029840f08221ca45c787bd002e2b241a18a5e8587014c069840f0822101c02e8729037a27642ad890d10b620e43f8844102f60b0c62342f580a61ca402e897b080e256c206895705322554648892b05ea0d1e0a0894685eb014c32185570a8a034c5c881c5068d0a6614c8c9912710a661ee892b037a2764486885b08820cac66c406d92d625f4029806d026b25bc376800480db25d44b5805d12f625f43948053026a255414980d3104e2cb449c863d00da255c20688d5133a043c417899101da27ec42a89791a4e2984435843a80db014c14988271272034c596872910d225e40368cbf12560a6421d8439012606d40e2895b0696243c4e0429980a6034c149805d10a63144647406d80a6034c59689470e521044207806d028224aa036c0d3037a27642ad890d10b620e43f8844108ea01b20b7c1e3108a0bd4521413592d625d44be805302de04d44ab8cbf1256233c38e805300ba1ca42cd88231b360c8c0da81c50d62240448689070f7a27ec42d889111c61d9c1bd848b0a8a136c35a85b713be0dbc6208cc3053104d60b7896b00ba25ec268897500a613d44bc871b0b6e32fc49583dd12b6233c39480531046366c1918901121a241c42289fb10b62244578843b06f61ac42a284db0a4a277c27883cd06ea04d43c0829988ae1e4a0b7c96b00ba25ec268897507fe101c206840f12b6255c1bc84f512f205bc49c8b83165e090c63d416f8b6e1c6c39480530c4605bc41881bd13b203342ad8901121a26bc42d87a10fe22fc4220829902ee21740e9847102720a3430344f588e63084318893708f6120c007846119e513c659489df06e6330a261c40d19362f642c2885110a6143c4d589b5021220141d543a3881e10440e483a289670d9420687290cd61f6c6438901121a26dc0da89ab10b620e453d85ff1339) (q (ReplayFast.packedGroup 6 0x1744bd80710c6e00043468017125600d400282930e3625544bc829908e603940d240358d1a1dc454785730b0626ec046401792d601744bd80710c6e00043468053006a25bc00285170de20a4c38d801712aa25e42c2829908e6145201ac96b00a603340de816900ba25ec038863700021a34219877109a22a3c37586e11ace160c2f9831f041a0bb401a8c43010625541fd8a770e7e20dc4c8808d00de215429e8563086e05dc24a83ff02a2195a041c00100e225ac02e897b0c6e1a343b88a8f0be6359c01a84d10dd60bb4370830f086608ec4c583df06be01d42188a7480e325ac02e897b0002020c4ab840d0e3a00143b884d1013224ac2b983f9128e0fdc4aa8071158a264442a85b5020e16aa04cc05d12f6255c38e800509a200043b8840d00a625d40b481bd019a024c4aa807106ca2b144de882f063e26ac4d783a904aa02644a386950dd61b9c31e86310d4624e43c88978813313443b8812d08662cf4076893919da2be42b183a08127014c0de805d12f61c7400284d100021dc42068ce707be0fd44ad8947012601e4076843710a227ec3b786a30dc218f43188939110e25e203cc77100f1020e4b5805d12f600040298433010602644aa829313121dc4268807114ee264442a80e3125615cc1fc85b50b56251c083c1af086e03b42c68cec81c7014c4b5809912aa0a4c2198001131201744bd877109a201c453b899110aa20d44cf883700de1f6441789af01a6020c1cf8975037a10dc18f872509ea25e42db80e3196e04e40848107128e1a54375861f0c7a33742f4893909e60cdc0e98176820f13443b880ed19da1a4c342858d1695038e2db831f052600e407189470d2a1bac373861f0c7a1a8c302828d1271038e59e80ed1272197431e8afe813300045d9896b00ba25ec02981bd019a02644b780050a2e153c37880e3116613da04cc96b00a603340de81690002020c02e897b025a10cc3b884d119ce0f7c1fa895b128e038c04984f512f2026429e85710ac61d7424a80ed0c7e10dc428885313f61fa43b7817702f63064359815700be305204cc7710b5616d41d0858d00ee026467686e70ebe1cec360409389a21dc40de8585012616ac429875d086e03b618f832b0dd618f449c40e38e3613d44bc40938fd2165c06685850b5614f42b88563183205dc0bd849502ae019431f8a0e8107014c000896b00ba25ec203895b00da255414984331312034c3b884d100e20f94041892a811f11bc23e408387c613443b88955037a36040d1831f0c7a1bac03ccced0ac629a2038c95512ea28741148939128e18f43c1406d820e000200bc0cd18d90006029897d000213b4036896f002e118c0388957081a1c745ec8c9b1aa221444298585192626ac4da8b1d0a7a25e42618751100a1c1432e8a831a8e24e2038c97d002e014c036896f03920004038895500f210ec499815b1256020c4ad40798002005c203895b00f224ac041c37f09da35443928c931a520c5c6c84079880e256c1bf83ff00e22554029806d0002005c231897d12de07242ce8555082a032c6448939041a35e4486863b10a620e43f885fb144604c40bb870b128e054417583d080e3000400b846312fa01b44b784ed00a601c45ec8853136a354464985030a7a03f40748751079e003c32e8be280e3014c000801700f224e4231897d00da25bc203895b07b6251c1958ccb10a6215c4da8875011e25ec31b83dd125615543a8865d053203a461e401780a601b44b781c912fa25d400b89550126251c041843b1266056c038408380a625f400b89550126251c036896f080e0e8c038c7ed12b5005e4be805300da25bc0e4801712ae10342cd838a802f005c4a3897d00da25bc038801713d902065568978802f25f4029806d12de0724000872910460204486893910b6020c629843d12f60c7c31e801716060e6c21a408380a625f4036896f0e52020449c837707fe101c558895b12f209e44bd872517062cbc69f824318e901b603680ed12a901b6000806d01c6118c02981130106251c34e824d0472083400781b309ca062449540838226014c000806d01c6118c4be84ed0e5222bc041897b1202243431b89fb10b620e42fb8135087610e410682fb05e1044e000806d01c6118c0b78141128e24e4120869c81db25f403680010e5201e4089893901da25ec5b381b592f229b43fa817581d20f3a071c7110b8a038c4c14141800201b40b78947028224ac231897d00a608dc4868a49163e1974253853d0462260c6ab897a82df0004036846300a6020c486885b107208dc49c863b026224ac2b78ad713063534388895c8263014c0de80cb08820e5419882088227101c4ad897d00da0004029887d07ba251c49581bd00f224e4195844110a6215c4da8875011e25ec076c6371926077c071408f8ce61d4429e89830e2213941e78a6d144627cc4bc4083800201b4231897d163e34ac524853d12f619746ab898280f3118c31d82450bee12ac61f406d8b2e0004276897d00a625d403689550526024c4a3807912ae10341b2822f011e12cc49583e112b6056c16c843b08722efc47881c50f1d01e6029897512fa01b44aa8093128e0a4c39480790106070c49583e112b6056c1b3843b08722efc0e2830b00a6056c21c843b01260ca435888ef0805020e03c805312ea25f403689550126) (ReplayFast.packedGroup 6 0xfe65ad897887ef2d044bc43f596ee25e21f9c89712f10f96667897887c7334c4bc43e1955e25e21efca6312f10f76610897887b72ebc4bc43cd97d625e21e2cbf712f10f065fa897887672dcc4bc43ab94da25e21d4c53512f10e9e542897884f709ec4bc427f84fe25e213ac27512f109c6138897884fb09f44bc43a588e625e21d1c6bb12f10e8635b89788737172c4bc43978e4225e21c7c63312f10e2e31a897886f718b44bc43798c6225e2103c5fd040d0a0e2fe8282850b17f414243758c3a25e21b7c61712f10dae30a897886bf18644bc434b8c2625e21a3c60f12f10cf62fe86be867718344bc43398b9225e219bc5c312f10cce2fe86c0866318ac4bc432b8d061b82194c24b0b8a1a2a036c22900d90c9e3978cde86370c6c360432580b2048458289d312bd00761c6873500390c8e262833b0da9050648588c302810c5e4e18ac6862715342f3430b8f2a0c2c509430f8e4a2c4a185c1510cbd0c1e107838c826b135403b863d0dd2342409a4303841a157a17fc29318b9051e231814685f718dc3cf42e186fa0b8217bc32f113d0bd639a8a1485e726ac5498795134a0bc60aa810c827b043c0d8813c85df06ec0bd42ed8a9e2ae20e1c21f03850bae20d83c485cf302416242dd9b0e2f8a16cc1bf07650b5e05f8452859f016431a82ae8593170c54e42c38c76365a017c02f096a11b2156c29306ce1d4a14bc21b065e0e4c1d282e483f313a408d851083ef1cd41e48a4302a6055447e40a383b619e4512401d8392007452183c90ece191c0fc80a3000d02860e4801d082e247c6bd8a430ece02840fb8b48851b1164163881b10c509e638885cd093d09de33d82e5094a17b2134c6ab04ba1822133c735105908de10d829684631cbc4ea422f86ca005210ac20d045225141594097812e01dc26a86a4841f264410740fd81fa2aa2109c33b064e284a107c9071911082e430887e8413266c4da8b4283df135437441e38e821c5a0efc21b06ca097c58a838c831f106c1e4818f0ed107361b389ca80db19e4411890d120e20e44a7806d0719072620c83c705fe1d9a0e2c393129e1bf452041c3837e155433c872f0e9e24343f8882511f226a40e0c2b906420b7a0dec48f09261a820dcc3650a25024e1bb80928367080410283b68327064c44541ab8c6e1eb2001c1e912be000a0d2c223053d068e389838314d6003a0c4c3831661061e4f2899c82fb11a4134416f8bce058e4e289c082b712dc34f4151845a335a0a0c7470dea290209cc25903fd04d626a8a96826305ec254874e825f152c522411385720c1a029c72f00a5041e16e8699112d03b610780e584b216fa071c54f02ed02960c38d988133361c4a34093824e109a046c5571b91020e3968b2080f30dcc47a407186061d9a029c36718ce270201ac2270729005e4d288ab042a0e32002c45f025d0006002803512ea118c00b8957081a014c00080710ace231c2b68579171217140bf8a5712521e7c1068939087618dc316885512f625e4407860080e3001401a8c9312e901761d483ab04ca098c5614035802e255c206800509da00043a28053006a255402e822f0b45017600b8957006a25541b2840d00a60014276805d12de2b946a888a080bb00d44aa801712ae1034029805d045e24aa01ac01712ae1c742068053000a13b400083df12b61cd41b68035118e15b43ab875d12de2f646a88851135621144fd891f14861d9c3b48109056a1a8c2c280710cb500d600b895700020f7c4ad836d0e6a1c742068053000a13b401a896f17b235444288501033a26ac42289fb07360e5c48f8d7b14861da40848255056a161410580718e0a143a01ac005002e255c00083df12b60db439a83f712561c74206805309da2e7c42889ab108a27ec48f8d7b14861da408482551aa20ad42c28a0b033a24d4287839b1b5d005e00b80050002118c01a894707ea255402983f907c624ac4ad840703660834649817f118d00d60298001000a005c62f896f039213b43a282d300e2255401a8567118e168c5c480cb14ae068a038c001000a005c2768377006a15d446389bb1aa21c944664035800a324c00bc001002e24ac4d68035002e24ac4ba896f00a6072400083f707ca25544ad8229172d00d60008745000a13b400b85a3125625d401a805d12a901b637e85ea80bb001400083e507f2256c4a383c112f602943b8817d145d00d60008bb3002f25d400b803512aa014c0de80cb1732256c036837f000a000409683e3128e068c114863d0fd60c7c02e8071118e1d6c3ae86530dc501c61bf873f09da354402e87250a0231dc39b81aa80db0004029897b074e2e8a01ac053037a05a401a405d89da354439289f8806b0ddc1cf8001000a13b467d83df0876256c428873513f6354439283250e361da42c2860b0a1e04a40b1884f006a231c3ab87170b9a003c6f58aa8806b32040ce845d1376285a00bc001000a005c01a897b0ee2134403c8994806b000402981bd12ea00d44aa80cb074e2fba01ac001006a0ccc4ff403580a606f4036843f10a227ec1bb8001000a005c2b684ed07be256c3d789790e4a10b46a88716802f15b43868a5113750016000805312d601744bd80710d1a18dc00b8957081a1c74002877109a22a3c01a86eb1ace24ac18f820d037a10dc429882914ee024c4aa401792d6))) (q (q (ReplayFast.packedGroup 6 0x36344bd46b1825224c2355cdeb183910362cd840d12711a9e621889b006232d2352c42b161624c457b466392ea25544ad836705261b0c4be86a51492198c2dd8901019e02fc42289fb134a07240c787948d4b25d4361897d1b161794460898e8d3b1c4c2878c42806700cc0a7432592720c942cd40b980ea066405c469b82ae054c5094695809a34ba016c02d11511a3e3948d1c8d170d9c4d0468183d6053a33fc5cf12f519f6054896a8ce3156c104466998860f7a331c95512b625f46c588888cc318ec61f465f89ca1194007465b873609c41af46598bfa2eb232bc7f70f29194e26886e08a1f091c28745259472149225cc5cf03d6113204ec09d0dd612e403540d781ae115c5008224862f145c2a680d3157e1be42588ac68283145c2a680d3044619ac0a08317157d19161498ada8c8718ec51146418e4a2c2c5888d4080072c14090800312c1008613a8972803f008400f83948c6b15b43af45f590ea267c2f684590da90ea612a81090751048e2158123076916462fa86e306322bf2293c1d90b2216ca1adc35b026907de31e8359161d019e2b8875e803727ec42287290cde087c1978627184630dc6b686ef181a2f2413b85ed18761bf437d808516b2006c0c78c9d00ce07dc31985490ec6149a319c15502ae265a318c397074a2c32307c1d903da01ea300c60917a5143637486eb0c960cca205c72f138d080e31e8600812b025403d40f3866e0e840798a590d061d0432d840b0012080c08541d783ae0e9e09083a7074a143413f860e8a7304844b0445f824207ac0a6845d04f701545858db083af0de426883e3072e0e9430883a707ca120c22f827b092a1bcc58681d70a7118b626885fc8c5713441bc83a50bfa18442da8483095e33ca2fec5cf03da07642fe461d89c615844c1460d89c20e5c1d2850b06f2183205ec155017a05da30dc37715f50cae1d0832a8c0f0e5c27086068c3317cc2fa844f041a1f9427e46098612166a2d6c06112ad163e6c7896a8613186418483eb0b5a163c106873d0e761cfc1f8849512b625ac4aa892b06ce03641c9882f135618244ab806107b5182639d873d092a16b41ed830907d6255439f895b06ce163c10683f1125625ac06c8393105e26bc39d873d092a16b430d82930e1a1c2c22f85830be625ec30f86a90c3a0954304846f154d18763878a868c370c241f589550e7e256c1b3858f041a0fc4495896b01b20e4c41a879b105e21141f789470e761cf430c84950b5a1c0c387870b124e0d9c22f85830be625ec30f832f046e227c14f825504b201041db83ff03ed133e26785b48013002400682508c3326ec49c863b0b5a1c2c54d461796160ee22d6c73d1711163e39e870b17122ec44dd4309937615d418440ff82d203fa29cc58f0b5914c62988aa08a6f14dc29c87168c2b076403d461389a607b42d9423386ee08cc1378a95034e2c2c4988057055118461d2847a8c1f164403d86f309a6120a306c4d10b1a0e941f1849108f50abe13882ae8c170dec19b879e8c0f0e94285460189a21baa2ffc5ab0b6a067c0f685fd80f621b41d186e88bf707ac2da405d8e3e01720a0c66b0281072639a81c8831f1cd40c7417d891e05f2029c29300a5038638e80e084d3189413445a18c7a1682133c71d04cd0bd638e82f4800701dc00145978ee6166a0f8c59703e115fe2cb857e8af7165c2bd45958b2e16522bec5970af916ce2d9896e8b5b16b44b745ab8b5625ba2dac5b512dd07a60f4896e83db07b44b741d783ae25ba0ecc1d912dd16362c6896e8acb15944b745638ac625ba2b0c56112dd07ae0f5896e89af135c4b744d389a625ba268c4d112dd16462c8896e8b1f163c4b744cf899e25ba2b5c56b12dd15c62b8896e8997132c4b7456f8ade25ba2e7c77712dd15b62b6896e8b971dc44b741e583ca25ba2e4c77512dd170e1d08a668b5f1a243cf45a98d320f6a255c70d0e761cf4255435f872e0e941af45a784820b222d1c811046d16861ac8aec8b3b18dc2cc879e86970d2c1fa864b07e5166e0008962814b02946874249882e09222ccc4630289036e59d87f701b623222b9c82f0a9726ac6bd44c395a2130a29ac397074a3212050c3670e5e0a4c2f3816f0abe24044d5884513f60282292c3190509148e31e8d028a3f18dc5114519846609c41c78cd088b3126422c820b098d0dd63518374859f09c4167450f8c762a32118c36d046113d60f383de82cb118c0b28235048e1e1a279c5c7001d13c619b871689871e5c1c944b5874a07e2259c68d07c112ae463849e89531cec19c83a10cb5129e0858d3689371a2452b448b80f207da239c75b089911b63b98ae6875b10743568aef0ffd08de197823685f309d403d4191806203fa044c25f06ca0a4c1d68b1b032229e46d382f9011236b2234c4e1072e1c5a038c0710ffd1176621812119e9114e2c48b850b4111060658c60887f032c4ce412b8256144221ec6f90dfe2af221dc3d312b50c6e2fe831a826b17f409a44398bfa31f204bc5fd012d0b261648978859f0b3c4bc4107820e25e2124c24912f10eee2fe83ba886f2c8c4bc4119823225e221ac8e512f110c646b8978885b31144bc442799ee25e2212cddb12f1104649b8978881f2b344bc440d9a8a25e2205c49b12f1101e2128978880727bc4bc4401949e25e21fdc5fd18e5) (ReplayFast.packedGroup 6 0x137a028c06300be01261b6848a806b105c21d402792721034091859b004e09cc01680350c1e0124106823d05460a94122824312ea207c0808cad089a25ec58583e909ae0272024c59b1272009c139802d04de095420683eb12fa0ddc32080750d6e040c0244035805a166c40f805112b61cd401683771272166c320807d081a1c6c013826f04aa0c944938035041a08f41228b03128e25d404f8093104616dc33c83ff1202241c4fd85bf129e2dac57887670bd6161c35986af0f2a284c22a89a4806b0ddc32080750d5625ac2a68b1f120227ec01a8b83173a012663d897a806b153458f890b116a241c448890113f626bc42285170e6a01f40248d3b006a187c05d85a51652273c17686ff0df622740e48e030c090146016803787a6166a01ac907112224343f8851707d224ac06681bf006d00b649c8325081a048c2cd8027006a249c05c802d0c7202e44b5846302c22c2c02b84d5090900b64b5895504e609544ba802d12fa165c1f883ef07b224ac4a3895b019608a457a882f106e16fc037863d00a204d41dd8129089a01ec26681bf033e06644dd884f19da12543af863f0a7a05ec0bb806580c60192016c27304aa014401685cf0c1e1132016c051012a00b449540519616111c1ad402d8c7a1b0c028835b06ae13545c1844b005902562db83d707da256c4a388230cf208a44808907111216fc156894f019e02fc6e685eb0f8e121c3be40518866032c644890d1706190441c805106c608541c9403592720c9420681230b36009c05c826f04e6095407b897d07de0954139826f017203dc4be833d12f6249c01a83f1128e02e44b5895504de249c49580cb07b2256c04a868b0e2213942718975001e33e45c489fc812b251c4aa892b124e032c137827312b60b2c34589750e4a182405c896b04de09cc0b1844b0c7602543af8bd7118d025630481a30e2e0ee42f7819b012a0aca0b1c609017225ac239844d0eb218ec3928c9f19f20e0c38b83b90be234b207bc97b01ee108c081897502c334945c140f792aa249c4ad80f71256032c0b1897b020625d4394896b0e920c9c32e8947048218ec64f40f792f6040c4ba80f712d5040e6838cc881ef35344aa83670c763494231800f09ca0584282807b0a7a0c0c1ab40b992aa09bc1398255124e034c05c897d01ee25ec081895b035e0fb44a386730d1622244ba820d1a0906be4be892b07fa156c685897504823412081c42307ae2e0c4958d250ab6342c4ba40f7817225f4493895501ee173c081842b0846256c678820d18f5040e05c897d01ee173c2a689270a2e2554069826f04e62c7c347890d120e08345c187f11122040c49583d712b60fb44a38d630d6d040e2a6851701a613b40b481bf0206014401b40f7817225f4493895501a613b413980f70a2e15340f6844d035e074458f82090d1e24ac081890d120e22c41068b830fe222441768037097a0a9c28640f78c1e07b422640b989da255449380f707e2040c069859707b2256c1f789470c7a09cc0f883bb089a026c03d819b033e08fc4ba868d0b2233e41c180b8847f16dc1148af5105e0ab4392891c83e3165c0f6c35b161503de07b81b387b2256a07bc95512f6249c07b83ff1706034c692823f12e903de07b8926825317240d98615089903de4aa82a112f5009e2cd8123081a0c94493893901ee2554013858f025236cc211895b03da07c412989750c761a92150c91716f5094e4bd8955047f1a2c5b141f195f22c2a0f6c423161601f43528af900ae187c31d897b0552362c106866280cb0194319412981ee009c4aa83250b1e24e409181290819063611489528253310c698837f12b61a74028863d12ea0aa44bd823f0d16251a013c0f71272166c091840d064a249c013897d031a0ed40f6864107060e046218129094e1a9c239857903e215b20f6c927031a015c1548db30e2a0e0c1c08c43021600c428141b383da1724226418d96162be401ac9550846256c4be897b173a246441c884b16c6108c4ad8b0b00fa0ffc4be8b6506ce032c01a848a804f03dc4aa89390b36048c2068325031a009c1ff8b0b08460a840d981ed088e134c2da41b3928e094c2aa81b284a7251c1a8807d04a50a86211894716160d4403e83ff0a7a094e4ad83670e520a4c2f38901108a27ec0c783c703921d9c3238073077a20645be800e804f06344a38725076e1c54621823f0552009c015850283670fb4495418d831a06cc4ba423394760c9a0d9c2d30e8a1c941de84e11a9633e44ad82ab055218e44bd8673131e24044fd8b9d076a2e0c1db8129004e11ac59c871300f617e4282815b0ca2192c18e418d92aa13b414989270b6e19e43928d4b12b60d9c39781b3117623144a7884513aa20e44838d6f0e9e032c06780bf0a420bfc3e387e11b9a0aec0c641b392aa08a42db85d105a6179430f82ab1a621a940d982528203173c656897a81ef31fc1bb893902460c941548233073a1aac07b8027077a0402119c59b12721c9411941238b360c7c206893906b20d3c1a4897b128e1ac4091826f05420fac4aa88e70d6d06860d0853a824724e420686b1126210ac1a7894706b225ec18f8123076a06a40d083eb12aa239c4ba863b0d3a182467c81a70e0e28dc5c4875d0a751ac6498842b06b20d2418f86b112ce0ed415086b50d6f34144ba46b592fa)) (q (ReplayFast.packedGroup 6 0xb62e58ced092a15c41db85cb0ae218044ba83eb12aa0f644ad836716c608a41f8892b092e249c0658393105e20dc41a88450fb2270c4cf8521095625ac04f80d10e7208fc13684170832106c4ab87b5179e00b204fc57116c6172c300897504520d9c1c98835133e14844178497013e133c15685b7073912ae25583608a4316e433385e48a1b0f1c1e482b90d3514261f8847313390d2e10d872906951406149871d129103ee07d892a89f3138467f42dd88c6187416e44f786ee1c9400144b990da12e21f3c72f1092241c1e383c90e9e0ae40ab815307cd13c637d85d309f102d606c80b489bf20e457a427b891a2062001c27b00050b5616a85890d95031e4178901018d134e1eb892a898b24ac1eb895a89872d8c25fc25f046e20344148b068123065404844b38436157a150c2a1125504a6480890d135620e409444ad8032369a253c0350251121e1cb80da890315bc4954473819624aa174c3670e5e0d2a139c55b01b2130a079c5c50d1a1c9419884b3074212a407983c104e60ba2236c32f04361422235c39d17490fd60f2892a877f0efc4ad43618b9218d207ac46301ea0d841fa44699b82140a120c4e1120903c61a7824081b702e425a800e818f031c041808d1942036c438404d81e201340a7444b8b9e0eda16ec23905b9098613087c08513105c14442f385e62eda069c0d30ab613f44ee881c87cf1ef41a142b182f6021426481c907cd05161ad82ff0be630f40188144834b00e40d24285850a0ac2053c0a70f89031626e80c509ed034622b80d1154503de07b8500848309044a342d38d2a251a139c2d304e50586169816080130b4c00444278b4e251a0adc2d302b506f616981bc87fb0b4c491406b85a601aa1f7c2d30d3d0fb616986a0869f0d3c4a3425185a60942168c2d305a10e3616983fc849b09344a342e985d2251a1a9c353128d08f611e8946845b01045e84113935e301c190825d0116044a003c219045a001a0c9c195032508461cb84b5074a0e2c05c8a53001d04a61b2812904220e32110c3ef07da168c4a3414d829a02bc0a7412986ca0e344ce82210251107e26886370dd510363888a550b310b7616e894687eb03d41e78ad287db0fbc4e68946868b01cc1a243e78f7a220a094c12918b50f561d283f486eb26ac4fd8d7b0ece09541ba43bd81b22bd21ddc32f18dd0ee619a82e4813f1bec27784dd09b6027c4a9439d89a20de42fe418d86ce0632125c65d0ce617e4125894686e3093c1bd8a8c86530ca44a3435b8d22251a1aac7030e121c1423442418c76090468142698c4a1aa426284bf0b1227442de8b6117f209a21a8c725160a048425a804f084e003a145c3b70a5216ca124c7ad00f506661ae86e4806f105c3b740358516097c1a889750c4e25ec01a8947006e09244aa800112c60fbc1f6897d12560c1c0cc860d12d509260008963006a08261f38946833313b431540378002258c01a894707aa00044b1835112ea189c4bd877312fa173c01a89470516097c4ad8199041200dc4aa4209949a02842a083548333105c38e8adf120221144fd8198806f00041f38962806b095412f861f06a225d41b8895505160a3c148862712f600dc104800112c61dcc4be800112c60f4c411895b006a0922104c95512ea00044b1839d12560fac1e9897d12b619e41048927076e15541ad43b789a217ea104c00112c60d7c040896b0c56033428b854d037e08243ea813e873b255400083e912c500de1b889550002258c01b839b87d224aa124c9011356247c08489fb0e521c7457882490b0a1c4420343578742125201bc53d06a225d4147828b006e256c20b839b12fa19e41ab8aea87370dc44aa838180022ed201bc371006e25521b8c35112ea00044b1861f04be09541b2836b12fa0e941b786a3139620bc4fd8267036502061cd8711120a020469e436b845e25d2183c365060d09261cb824886b7105c3a8835792022434422882500a20b921aac991120e20bc42289ab06ca1ca420b85e7131e247c2a8876086a3174412f862e869719cc61742398472251a19fccff1456138c25b8494867b19cc6a98ac4864b30ac526431f82ea2552188c39b001d0a1651c8284860b16f4324430386da105c52142ff964a251a173cde7128d0b3619b834a859715343a342a986aa251a153c57508d9026e1ea89468067120c2568481013600ca152c78117990a8e26883790c210a861f6894684e70b34165831106d509be06580b484a7161c63c424389b6265a045c305011508fe39a83c900f218ca055c235015507c6013895683db1cd412441e39752265a0e8c7a5083a01720dbc585094506be4988aec81c306dc20f80e083470db420b873507922eac17a419f8aaa2ae20cdc4e10a6a004c04e41978ee615b43168ba4813b0e5c04e40e1821e03842c4819683330db413381c91486191c0fd82e682c701646a74161866e17dc2fc83310d3d04d62cb860082530dc46d240918d9e0244366411786e2045a091c60909e1040e2e78202813b138404e409181220cfa080c46309c2324c281853d017605ba07bc65f0a0d02fe13e839b06f20d7a05cc38b0cb502ae2e38642812b1c9404a409f82a221c204ec3a5120a024c4f340958672078a049c1a90b2901f612f864480eb159c52e401b999224044868907104a253c00d40578156) (ReplayFast.packedGroup 6 0xdf411d83eb12fa1ca438d82871912240442289fb033221b41a6812505060f4c221895b034e255c17a841706da16140d683c883331b8c3518ab50ecd01861cd896b00c213442e783eb02d206641fd89930b6906662688dc702e716342d9406189a2173c1f5897d0e52076430781e510da24ac20f86e90ab61974341831b0632312c3a7806112ad051e312897b0002258c03b83eb12fa1ca430f87090e0605cc2e784d10e4a255c293886d083e1ba432e86831b8e10e418d858d0b5614f429783d112b6051c3a741738e4a00044b18077005225ac0b9895680c324044d583d300c2256a0b9c3eb12fa10ec1898147920226ac030409789aa37a203bc62512f600a44b5800112c6255403b8705012e25f45b1854107b20fc44ad892b06ce03641c98725105e04d64d585ac812f01dc4aa862512f600044b1861f026a051c0968729005225ac38d854d0e962404486872502e501de4aa80290c4a25ec4b5800112c61c6c30f80970e5204d409681470a9a01dc4ad874b1202243434b8173935620e4253895680ef153438d85e7120224344d588390b5a000c22e807703ba0d6c495821b0779051e2e784d103d60edc2d98529013e2c3a09ac955005218944bd896b0002258c30f858f12aa249c394813512b62b840a2c5cf09a2149c1eb886d12561bac2ad865d06b61d3c4e28db4826b249c39485b11322241c6bb85cf09a2149c43686eb0cba371c3a7858d0a7a16aa04bc95512d61c6c4be802d026a1a345b1853d07b20fc410d895b12560d9c06c8393105e20dc4d588450fb201bc2d6839f00ee000c493804b0a2e06fc5af8c1910b2101424584191ac101de3898b791885012e4938517088100a6000861f12c60b1401486230c4a25d44bd846314b2012c03b897d118e04d203bc463090a324c0b98463050e01dc217805b0b3a05146e381470c3901de0b9846314b201dc04b833302a606641ad814792aa118c52c821b028e371c24a82fb0aee10344958415124d06d6634892a809700a431189750c3e18944bd82c5009605ce6318deb09f1012e2318a59099a1254268804b12fa051c1ad82ff05f60834126859902e6249a0a3c95509c60a1c10d8173124e10340a38a550492260a0b9c95509c6118c20a892b0ad2141405d8d4d072a171c638404b8ace04d2014c00112c6187c0258173124e09bc01484d1099625ec24a8627067225d41d5860b036a02642d7820d0cba25544be82e90e521d244ad890d10720f5c239839484df18742b089750c4e25ec128c5cf08d500a6025860d005102061378954805302040b9861f050e25ec313897508c60eac30581b5013212140048029001e016c1e0807711ed020602589570c1a25ec31389750c1606d40404173809618342168957009625ec31389750c1603d430e80819712255404c897d06ca0d2a025c09d0c3e05cc040804a8493094429682050e2d02fe1e8895a81030e94303808107ee164c1d186f30491012e0b982c50c3e0a1c04e84e3074a181c04083f706be164c1d1807b09aa120c02580bf001a0f7414040bf874a04ac05f800e82e70b1430f897b0c4e25d42318172832308146a680b307320642162c2c506a90b462b989c8858b1c1430f86230c4a25d44bd879f0d1a371c4be861d0e0a288c106870719fe260c2b4892b0e4a255c183831e856b0e5c1ea419989aa06620ebc4d1073a173c1d281d7090616d402d863119550a761bf829c84f730344cb41f78e0e1c4439a8374839f15ac538419788ce0b9a0bcc37b072e05ce1d282cc819f0f1c1e482c502ae09ea00bc2d7072a033c00b41538b9e166a016c02d0b96158c268810682730b4418e41078b1a16aa079c0cd01962532068c3770e4a14e2016c02d0b3500f61b982bb04b21c02016c5cb19da0344676802d0c3e172c49c80f3007a065c315403d805a187c2e58309020e00f424a40f38b96188c4ba84d1083e027e293886c805b0fc4016892a810f106c286403d8b9607da016c5cb005a1a1404f803d01a224e201ec17312ea125c2e586850e760fac4aa836112d603640b98b6304360f644ad8af5106a1e6c41b89c300de20bc42283670ebe14f44ba863f086613ec37d84db09ba00f4043848b01e6106420d84091425021e10d832d00be05ec043829e81e7054c422895506ce086c143848b082e10641e189570f2a03cc09c89a4807b018c3cc817902f600fc01e8153039e146c43387f882e71a1439d83eb12aa0d844b580d9052618fc11183d912b61cd41b38af5105e20dc41a88451386267c25586fb0b6e16ec25482b5078e0f2c20c841b02ae055427784fb0ab205cc3198a13007a1e62277c45108ae1dfa255c2ad09de17a204fc09f036507de26883790b8503461ac8202813f172c01686850e760fac4aa809f124e0d9c1b0896b01b218fc3af8b630a7a12ac4ba8229072620bc41b88351386267c26880d10e722a8c062845117fe265c31582bb03fe07dc12c893889570d9c06c85c50a8212ac1c9409f805a1a1439d836112d6255406c809f12ea2d8c2e2853b15ea1506106821b0f4624e229dc73b0b961a143af853d095720dc4e184fd092f113c31b8a58813f00b4342873b06c218fc2e58b630ba225541b3896b01b208a41c9882f106e20d44e1899f09a20edc39c8aa30a7a07dc2288457018a24e443889a517fe0aec0ff82590c55)))) (q (q (ReplayFast.packedGroup 6 0x944ab84b70c96125429680290a7a0f4c4ad865d005a25f4397874f120226ac1b6864b07da174401584171af624e4541862e804b00b401484b70c96125436c852b0a5a0fb436b837700b6166c1998025063236ca015c64b092a1b5c36e802d015e0aac18c82b30666166c28c8347067608241f68161182e00ac00740af848a0fb411e407b8c7a13442e78a2680d709a424a405b866e186a012cb0b0852110c26b83330dd100863b9837902d20094612802119da1272010c02502d20a441f58b6307b20de43b9849300b621b40f786e900f601ac1bc80af04ea0dbc23b8020815f0de41d2836f04aa0b02035c27f078a10a409c405b8e7a05a403584e700b501ae2738593080d016e0d481a0804b1dcc0b483a1004a133436d805a804b047c5b283eb07420094349806b092a004c03a846501fe02bc120406b823e009436e87550d260e8c1d0816916ca2d8c3b980ef12be01ac24a88b909c601ec59f844c823f0094349816905220de41d282c2804b0e840b48773004a016e24a873d0ebd00963b9837916ca05a41d0809705620b343758449074601ec1f58ae9074a0094241805b03f2047c0828148804b118425d802508fd0b363af870d0e7a127a0b4c02d02d2159c04e416996ca0de40168397074a2c342578168858b00344ad42c388f633cc24142c192ea24e44ad895705a2255215ac417108a27ec0e4830300f2099c15f878111b10ac61c78a9883df0de40f742918ee61802147c5850212101a145c3790ca507861118a1f03c102463548901121226bc4fd8875130e2ef404888fa8127024c28840eb809e03ac0a742839202243441c801c8467105c119416982d215ea140c1690afd09be0b4838c820b05a4082406b82d201aa0b3c16902cd09a62b2892a81d703ac49540f981f224aa0c0c181125507760ee892a81cf039c495408984460222124c6fb168d091e38d8268800f08a4003423b8b9e19620d1c54f034501de306807682f30f8c0bc42058c4e0eea0ffc37b074d07a628b82ec83cb0cdc1b84163848a058a081c359020502561bf8094835b0cc41954021871e00820d3c5c50b5d06261cb84b48263091c16141298e4a0622089c62512ae25ac4aa80d9034d03961498128810f1574098406586ce0a4c0168927019606fc06d882f106e20d442280e500de1e6c4cf80650c0225d431185b7181a368433d822d022619744d4875f0a861c9c0438a1280cb14f4463817702f618fc03241ab845220ec56241a786ca086c1978c6a803b27ec4228367052600744e041a3819a06fc0bd419982a613440f5828a83230814276867d032105f602c8d03028f24c40ea8ad4826b1874231863714b212540be8711039d036e0658db480c307cc4aa403586da0144177848a806702e41d28397071637cc02c840f19ca00cc06d82f9192d00be10f85bb05760dcc5e481ff051e0b7a014c0010412258a002c05503d2053a001c00512ea188c1d2800112c600144ba862712f60184493800312aa0f4c4ad86230052187c01a895706ee0f7c26a81e700aa0d7445c802f08fd00d601a8135125600a44b580050002258c4ba800311fe156c4aa820915d6152c4804003826a24ac0308927000a25d4313897b0c4600a44b5800112c603640018957006a2b04006899112b6241c0a38c8907b225f20a3c5cf005a0edc04d897d0a7a2baa001c2930e4a000c38a8400826b0184493800512ea188c000896303ba04d41a88956826b00044b183e912aa04d44ad800512ea00d4168413580020f5c4b140618002258c030895507a601844aa800512ea189c014896b0002258c4ad8135028e23fc1cd85170e6a2b7c4bb8c11037e0334480890d0dfe1bc42ed8451140e21144fd87f11206162415841478a9e153409fc92b07e225f209ac00512ea189c4bd86230052000403b896280c300144ba862712f6188c014800112c6018403bc5cf0c550186014896b0a2e00144ba8223025a163c149800112c62b844be8061073e0f644ad873506ce0e4441788370fb201bc4e18b5f09e227541f8892b0a9e11040df80dd027e05dc60c82f30522074c1608db880c300144ba800112c600a42c78957006a2b0441789ab1af606ca002c00500ee018414383b2801b35ec4698a5a800b01dc03083370ba2187c143800d0d7a0e941fb83e306322e04002849509ce241408f86f3035601ea006c0610ba21b0c31488d100ee00a44b5800112c6187c4938337050e0e5c1d283e5086210d4006800b03ea25f40eb8cc30e5204d44aa82991a8617da09acae1124d04963398d7080ef187c0308725066e0e941fb841100ee003c62184e90a2a1c5c298865519aa0ad203bc33707ee0e9423382cd07e617dc36d8da880c3000431289630e3600a430f896b12f601dc1f5897d0e52051c03081250cba0d6c6e382cb0a3a24044d5884513f6139c1f483d3026a15f44ad892709ee255c01a81a3076214cc41941358a2e1ca4165890b116a241c448890d0fe224042a683e907a624ac4ad81bf019a3484176817b113a1bec0428d3917150496312897b0002258c03b83eb12fa187c014814700c225ac2a68729053204941e984470e96256c48081890269049603b861f053218944bd800112c60fac4be8029028e01844b581250892153439486e30d460f4c222874b12b624040c489fb04ce255a092c2990736) (q (ReplayFast.packedGroup 6 0x9b437388650c9e11c430d88f312ad00de01784d10b36173c062872912ea19e400a80650ab61d3c03b852712021c6c051886d13f624e40f881ef00f616141e986a3006e256a015c02f005a005403d8103005606f432584911901007e1b684170606007c1334079874a27ec4d5841705ea247c0fb828e80db1e2c4cb87e302ba0432017c06d124e00044b18015018a019403c843b12ea208c48688250cf2087c47c8907129e1fc448089fb108a15540df802f05d602f40e180c90f0207043da407992ea03140328823121a1fc448089fb108a01b44938555037e00044b1801503e21c740a783d312b6105c05e88bd00a201e40bd80c9023a1e242db80a70461053e38e8975018a0194411890b116a241c448890d0fe224044fd89090aaa01b449381bf0e5219e428b80cd1a2a068c0f4853f0182114c21e812f0df6018c02f84c9171621fc43d89a50f3a085c15e8260823b1c744ad836d056903160008963103e0052036c97b0002258c00a897500ca01b44be87290aaa03140f8895701460ddc1ef81e706a10316032806d12fa25d42aa87290e96241c4a7890d104a240442286790002258c00a80c5043e000c47c85ed15a2148421d8049809225d2062c0150002258c49c83590c7a01642918a39160637cc67e406d8002258c1f5801480cb0054000839b12c5007e323823e802b007c39489750cf2255400a800112c625ec032806d018a047449380811322241c0a7874e823b00044b1897b12aa005400f8065018a01b43a28975023a255c0d5814f8a7a094208ec725023a108c137413d8b9e07ac101819906ae0682062c00112c601b4644890d10722c1c4ab80c512d6036c06bc42d124d0316644890d1072036c493872912ea00f41a8836309e901b64bd872912ea00044b181db0146231429e85551072036c225892680cb007c02bc97512aa08bc0f8403d8cf2036448d89c51a69007e00f897d12aa00544ba82290002258c4bd896b0ee600841ec895b00ae0194036803d12ad02d64ba8229171a031426f88c4807b25d431187350b6e25ac1148293016a2bd405d80d50186031433d803d0bd222ec15684d914aa310c707403d889e1df428184d90079031606180d506ce1cd44ba8229171a22ec462884501da209411e89a511f20ae4245841b0f2902d64ba86230b6e08a44178835055a267c26c85e914aa113c621850309fe02a446387570b9a2bea036c28912e9015e4aa897d0002258c00f83d912b60d9c39a897512f600842db896b005a00540f8841700da249c0658509037e23544178837108a0ab4037830300a20f2415f817b02ae154c02b887080db00044b1897b12720d642708172803f25f44aa801512ea08a4000896312f600b4010854f0b6e007c311806d12b602d441b883500de270c4cf8af301ae303433d813d124e145c0d18b7f018a0b6c37f89a2827b04b434b827f12ad01b64ba86230b6e03641148af5031a20bc41a845108ae03b41568c13133e137413d401f92ea25ec0168955002a00044b180210a9e0364114893903e20d94447882f106e26ac3ec806f003e249c28b813d0346037416c805f03a1007e31e835907b201642d0817d12b60ff412a8031039500561588955027e0054148401787ea173c155401592ea19e41148823121a20e4412814f124e33a400b801500da073440b8369003e1df424484a505ca0b8c19082c6829f25d4411890d10722c1c4ab8907129e076c000896312d625b40ee80eb029e015433442b192aa04fc14882b30002258c1b58957056200044b1807712f50ace000896312aa0a4409f897503b6231441c81cd09890ac6394897515c2153449380a303ba0d4209fc001027e258a155c48117490a464aa828b12fa0dac0f8428b80022d944b142859aa214d207cc0f9001d09fe06c8623158220bc41b88351356270c3cd899f01ae02220f1cb9310e100e60df8555019a145c68a8a31198e13f426c84bd0b0a113c1d28407007211fa02ec36d08260172062c54f019a03140f1427592aa2b140f8427392aa07c42c7888e821325b45934039821200e211ec2e302e20f2a0b6c7ef050904de33c836d0e5e03342ad83e70e9e2244480890d1216211417887f1078e0f2460c82bb057e0ae44d4850d0f6a05b4228878109fa08ac09b878c840715ac26741f98446189c335827283df1344101805b0b55047625c826f023a286a0d0c4d106f20a2c02d85fe8313193432583f682e718f452a805907f905a629286e282cf01440d1413b8e7a338a01cc039027505860f585cf0b65051629b8166827313a4287800e823f138452a809d0c0e06241cb8385062214c2077c1090481012620b804908aa1432057c991129e2cca02dc0110b3500964ce8db503e10046016897d0b9e197429e84d1004a255402d8dc70c6e04d4294852d0a5e06644b5858f0816256c0b986130a4e183c008886d0dd21ca418a814507a224e4389850f0709016e016897d004a255432e853d00b615840de81990b1e102c035c09b12b5016e4ba802d12fa00944aa84b70cba14f434384950452192c584807b1272188c03b40258056016c01286830b9e12dc01684d1005618dc374834d0c1e01ac0b9858080b712dc0168209037a16041cd402b804a01ec015853d005a158409a893912fa1a1c39480a312e900ae03b8379004a0cdc1fb40258b36) (ReplayFast.packedGroup 6 0x258c0028208801b0d9c39a8005082e003418182fd00ad00f62cd804508be011401e8005003601244bd8209143a2554096897512ae2724417883513561e6c4cf813d0b6e188c12f8089095a17a202bc1fb019d0126002820901462552022c005054200141048955008a25ec002820912aa011404d895b007a249c4ba822301960e5441a899f0f3620dc037882f135e19fc14984330552134402b853d0ac2016c58786e70c3e0de435185b70c0618142f4846f04ba113c23e80490349015e268822305260a1c1288ba50b6e188c5c685e90cba113c37385070d46050c0478602809b001404d404998320d140dd8474808b25d401e81830065001e57a8155000d00f62cd803d000a25d40f8820912aa006c335809b12b6263c20b82828087039c07c403d9272166c4bd85cf000a0d4c08181ef0b1a1a1a01dc1290a2a0ffc6054039961a024c28540158002258c00280350e5200544ba896b03e2249c2a6871d0a2e00ec33582cb1202242c4fd88b508a600dc4b589270cd60b2c48588b51836145c2a68907112203044848875129e24044d5858f06ca04bc5d48039075a0c2a01dc00112c6001401b8015124e07c44b580350b1e00ec01a896b0a9a25d400a89270a2e07c41b280dd000a028439485130b1e0e2438e8c1f1ae6199433b888d112a20e407082730432175c5e0806c807715344ba851706ca037438e8729007608642f085d9059633ac480890d120e20f43ea88b11226045c0708891008a05443c081c70f2a2f34038403b8a2e1c742a6872912ea0c5c4dc86650baa20f4489803b083a01c201dc54d12ea145c1b280dd0e3a1ca4228803b04321784165890113aa045c121403b8a2e1534394859f13721f544588913014a0c0201cc5170072307c6b985dd096100e62ef85db062d00de1048954802b24e401a800112d600544b18005069e0e2c1698486802b07c400a89750b6e1ca4002866b0c420244165401580b20014014895503e20d942a68963069e25d44bd85a10c7a148c1008b1f05a60854007890d029a20e400a81dc806b00044b18033800a006a017caf5121e099a011c0050541006e5b1897c8027004c63b80fe802b03641c9400580f625d400a866f000a1ca43ed890d120e2424412894f10ea008c276802f043e0cbc313801b179208146b682df181a17b413b86ad00c60a32017c02309da0014394801512ea1f6c48089fb0002258c49c81f10e3a00cc01b838b005e0f4c4ad8417006900de394801512ea1f6c483894f0cde1aa42db8621186a363461985e304560cd422c403383e2008c0028729002a25d43ed800112c619bc01b802f07a6256c54085850c0d00be02b800480470014394801512ea01ec3ed890910ea241c4a7890d104a2404337896b0046087c19786270036308c47c83af1792081416f82770a421ab41638817103226944408073091a05645dc84c6804701ec002896b0e5225d40008963127207c4017803312aa00e401e8927004610ea01ac72915e21d9c2c286a3086d008e066855b0e5200544ba87db121a1fc44808845120e105c01a813700a208ac22b803b004500f61c581eb00b201340a6800f131a0aba01cc71d0e5200544ba87db120227ec2db8c351b1a23ec08b821704560cd4152403386ca00f2017c1f1127225ac0028729002a25d403d87db121622d44838891121a1e8441c866f006e0e2c01c802f0066249a002c00112c625f41f580a712fa01ec000896312ea00543378955009213b4021895701020f642b6895b016a017c05d80cb01ee249c00580050cd1017e1b38975002a189c197821f0cde2bd414b883500c6017c2fa4081814e01244be800112c606cc00a832f12ea2554473807b09da010c1498627043e19bc1b380c3124e032c0408b17015e0a5c41a8849122a017c4cf82eb16b22f2413540c3802a0cbc4ba88e700f613b4021842d12ad010e4ba80150c4e0cbc10f866f160e0d9402180af03c220d406a80c310421e6c2368be70ef9012603d8955014e25f4000896312d603240d9807b01b2010c4ba80150cde087c19780c510420b9403182df11f221241b38af505720aec245883508361e6c1358ca8808725d400a866f043e0cbc062882105ca018c16f88f908da21243138b0706ca2c5c43981e1105e20d412d825713561e6c4cf89e3181a01241638817103223bc3d489a500e612345e68043022205640d881930f7d032600a89750cde25540008963016a06ca062c9910389029e4be800112c60fac05381f1127225f403d800112c600544ba895506ca0f644ad84171b3e02f406580ef11a902f61088926814f25f4000896307d625ac0f8897d00f600544ba895504520d9406c8393105e20d44d5899f1a1a00044b18939071601ec0f881b3001a0ea448f40a3830625d203dc015027e25d4000896300f6006c262407b827e00044b181f1073625d4117895480cb099c4ad40378e3a242443a8907129e24044fd89af002a1ca44ba866f0d5216dc3108d13177a261c36786cd04a60b52017c97512aa08a413a402b87ee06245ba835e802f24e449381dd021100564bd802f0b36173c01b896b002a0e7412881a1040615841ab4015818a00bc2cd803712d6005c00a802b1272173c39489750146076c29e85490aba22ec5d289af03b2183c43684d10b561384640858d033a124413c863f0d72))) (q (q (ReplayFast.packedGroup 6 0x31c28980a11356211400e8557123e26443b08b34819725544ab893906ca166c05e834b013502f64bd859b00ca002a03bc0bd12fa0354394859b12fa019406581eb019e01da065c95712aa004c4b58927019619cc3a489c51039032e04c8158817b255c4aa871d0b36004c4b580bd01e2249c04d895b0b6201e441740bd8926123c06a86c312aa004c4b5897d0b36255c032867307de292405e890d1072207449381eb00ee0164065868081ab166c4bd835900ca19fc268815100b601a608380c480cf04c40348066819f004c070810d00b22c9c065c14d0209002e06b80cf001605ea023c5cf09a20aa402386ea80ef0fd402c814d01d6003c03b82ce8193038420140658b3601941f5895712aa038406b80c912b6105c39a8397074a0fe2064c0650b360084011806501c204341cb80b90272032c00740658b3603244be801312d615344ab8b1f120227ec07080d707ee0f4c35180648193032449c895712aa0d94009896b12fa1534259897d12ae004c4b5854d0142256c39481b910610326009896b12fa1534070838b01aa0f4c01e80c3073601ec4ad80c90cba113c39789270e9e145c0668907112235ca06ac97d0e5225541c5801312d615344ab80e103722c7c480839703da1312065c3870245008e01580228193045c4b28271027e003a061c03d01cd02de0ac80228057038406b802a806b144405b812a80470e5c07080d7074a10d406e4013802600e406b80f7022201d424a4013806a10b4009401581920024061401380261c9406a8013073e00544be81f10b36249c011821b026a05cc09282e9019613120b9c00712f504d61cf81f10436166c20a81350cba2924486883915161312011c013002a249c4be8023026a04bc04c4023873e07c400182930e4a038409a865d0132011c011897b12b6263c480890d121227ec41c887516b22dac52682d70646195a06ac039026a035404984e314de064409140818102125201ac97d002a03541068957158a264448387f3026900562cd801512aa1c94070803501ae05ca000c4f3000104e609c800082ff073c000417b83ae00020bcc197000105d60bc800082e7318c00040f581ea00020b8c2dd000105ae126800082cb3564000416389360002078c0f1000105762068000813302640004159884e00020a8c41f0001053e11c8000828b0cfc0004143865200020a0c24b000104fe0f28000827b33e400040ab8156000209bc1630001048e0918000826b182c000410182020002098c609000104be30e8000825307fc00041278c86000208fc1ad00010476330800082331864000411794520002088c1a70001043628780008213296400040ff85f6000207cc51f000103de2d4800081df05d400040e785920002070c337000103761e6800081af0dec00040d587560002067c3e5000103261f08000818b371c00040c382320002060c3db000102f60988000816b2f8c00040af85320002053c3cf000102966a48000814705fc000409d99260002002c0050d79024e5c480008123160c000408f800a1282044c0050b810206344800080f717dc0004077846a0002039c637000101c6233800080db001422d40698d32000202fc5f30001015e2fc8000809b171c00040498b8a0002023c35b000101163468000807b0914000403988c6000201bc63b000100d6000839b06ee37ac60e83d3049e0f3c53a812705c210ac0a2402389c60a7200ac00112aa005407a8926803705940004015825a004e2768285001b13e40004007826a0002002c5d1000300544b580050b36006c0008007000a166c1048955004e004c493800d006a3224486883912ea088c2aa8729030a113c4ba80050b3608244aa80270446138434b850312b602ec57a401392ea088c01a84150019001e00080d7000225d4002859b041225540138223006a0034096841512fa1c94002859b041200d400684e1048202741d28039024e004a000c001002a25aa000c95712ea01144aa859b006a0034002800104460c1c00d4001800a166c5b1804512aa00d44be8975001a32244868839087e24044fd884512160d942aa85010e5200dc2db89df00020054002802312b6105c0e4830304ce23ec1e488bd0d5e05543e187c5000e1e9c4158d110f1603540b58171008e0d0426087b2806f255c0228955007a25d401b83bf12b620bc20b89ab01de222a01bc037124e047c006403d927202f401bc04512aa00340968037033625f201bc975006a0034644890d1072272421f8927042224e2019c1e712c1008e000804d12c5005600089630066166c01e800d0a9a1ca44ba8005124e145c01180cd00920054361874b0ce2243448388b10fe222440f481a309fa021426488830f62115c0344015807a249c0068975002a00144bd8141006d0126006872912ea19dc2288c1e807b0054000803d12c500562768015001900f6002802912aa2874006854d0e5225d43a5890d107227244ab86970242256c57a80bb01b207740a4400d801a00f44b54035800a00041508962801b00140008963054200044b18005013625d44ad800d006a156c022895501b207e41df840b105e20d432e86650cee267c00089630cfe25d4111800512f60aa403b84d10b6e188c3738225055a1a8c26d81e2801b25d401a855b008a255406c89c1081620bc3328677108a00340f840458002) (ReplayFast.packedGroup 6 0x1ca400680bb013a14f400f89550e9605bc48688391b6a01aa00fc09d0a7a003405d8b1f121a20e400ec02700c1002e4be800b003e00744ab802303ce034200ec00b003e0f4c4ad801d12720024014802112d604b4002836d04be1c7c3978555163e105c480890d135621144fd80ed182620941d882eb079207240aa81150f9a1f443e987810f720d0c10e88f8803f0024005802112d615544aa80d9006624e400f895700461a5c392812103ce256c4b08713188601c4027814b006200d402b401f800a04b400f40338012002c010896b12aa0364143803702fa07c41068365041e0e4a010c12d003603d4270893912aa295401080230e4a04846218032804300144ab801f84be0394644401d80b2051c09b400b92fa0024005801f0042249c104839f03e225ac00280cd0a2e15546de8c890ce2243448388b10fe222440cf81a309fa227403180850039008601c84e1013a003407e80e90002186c29682811bd612dc07780b4803f0084005800907a6249c4ab896b12b6033428b8c05182219c4480890d1162244c42287f1041207a40d1849900c6007a010c00b001200e4270809d001a03f407480011bd6029c07c80b5096e0a04249815b0411006601e81268017002c4aa8079124d002e005839f0012255449381f10032086c20a401992aa0404035400b800a00242aa800b12aa2484493895712d606fc62b806106ca145c069892d15ba1bdc26e84db106e26440c3883d003201bc483810f0346021c0bb806d00fe217c43087dd00ba057a005c009001a02ec4aa8c89121a20e40f940098012002c4be800507ea0a840208dbd12f619fc225819909a201cc0b08b0f10da06a4010404187ea005a010c1810291002e1cd8005001225f449382a1001600841fa815309a216d402d803b813e0542005c955127207c401d897b0ce6002c4b58a5f1039002e240800b0156010a01dc93907ea054c2688103002203142c68bac805700144e08991120e0d9c1498729185a031c2a28557108a27ec0c78bbd1942283a009c073008d00261cd800903ba25f44aa82a10046004c4ab802b03ba005e49c8059006e053409e817c80270014096896b0026008400b402b800a153412f812d0e5203943a540238e4a0484582805508ba185a009c0730025005601b81ae802700e44b680a502120512004c39b09a600244be892700ee2552004c96b001203ec0064009801225f44aa802700260134150821b098a29344c889070e5e0ba43a4897b0cba03fa009c0270542086c009853d09a60052010cdbd12f5004e01382a10436010c01c84d30a0a256c38884e3149a004c4c8897b120e0c9a00ac32512b5004e06280fe80130014004892712aa255c49c800304be004c0fa82a1160e086c0ef882f106a0c8419689ab0f3601f414d803f1585004e021800c801f012424a400992fa002401b803912aa003c009810912f5004e055828703e2010c007800b009214f4093820d0679003e0558043036a002e01c811d0a0a139409e400981560594021811c800b00241c0859b0012002c06b80050d8600ac1ee80ae800b002409f800b01ae0014013828702f625ea002c97d0b360024005839b027e004c4b58c891202241c00289fb1122037c1d2827d124e003c5bf86f1007500262cd802300a6002c0138015004200b44bd832f12aa004c4b583d912b6002432e80930a3a1eec03289268013002c013828700a6005400480d701c2037402f810b074a1042011c28b002900862cd802300a6002c0138015004225ec19789550436004c4b5839f01c2249c2c7851700f6036c2a781bf05b2035c41b88350232010401f87d900de270c4a5865d0096038c5bf82df03162edc15b81d280f72d9400a40538b362d8c00ac05300290196094800a80a7166c011c00b00460d4200ac97d12aa002c0138287002625ac49380530e4e019410d8a771322241c03d891b0cba19cc1d2801512f501ee4aa80650026002c013821b0e1e01ea032c70d00ca256c4aa80130b1e270441789fb0e5e035c14980c880a725f44aa800b004e004c49380d712d60384029821b14ee2644483808318860dfc038895b00be1cbc4f0408392fa25540298927002625ac0058027043629dc41b89c3012a163c06b872501c21c5c26c80830ab613ec22782a300be05d430884cb07dd020e4aa80130016009c10d807b812a163c2cd812501ae002c39280e112f619fc2688091023e125413485310475014e04a89550016004c2c7859b01ae1c94070804712f601ec621871709b2026c4ad805312aa002c01380130b1e27044c88907106a1e6c41789fb108a0d9c493829312d629240c78083011a32840e4865d10e2084c50980dd0112010410681fd052901ee038816b00f502564aa8927002601e6570896a80ef35dc4ad406580161c94070829d012a02640608494806b1974205402382421092004c7250706002409180dd09d6024a00ec4c9041601b2005c0650b36002c1f5801d16ca00b401181eb019d0076032800b005a04c40708397004602e41d28139006a1c5a005c01d00161b0c011400b8b360074032800b12f500764ab801d0b360f4c4ad839b002625ac4be855b0e52030c32e874f12021c7403c401d92fa01dc4aa801d12ae24e41b280bd0696026405b401d92aa255c49c83650e52004c4b5851d0196256c20b80bd0696)) (q (ReplayFast.packedGroup 5 0x3c4bd862512aa0024005896b0022086c00280230d2e048439281dd12be079c4ad896101b2249438a8af504aa0c3c0db882e8017001c0058000801f001c0098008800f00144ab8955000e1aa400880031272189412f832f046e202c40789af094623a412386d280072554002800900b200dc14380070d52255c001896b000204c40be8017041a04f40ee895f03aa046c06c8349002a052c017816d040e02c405980be800f00144ab800312d60024000800f12722d941ec825f0589000e0028009000200e400d815d000e24e403a897b0006024c02b84bf02d6053c3c3401380e600043b98045012e2c2c011812112be11241da83190dc5003e4bd800500e60004022877300b20d640b485a0801300041f580050012003400085c916ca2d8c493802d026203cc4aa897b12d60f644ad8367001e009c10d8625065e36d4110882f106e20d44c8825d04b226bc03789c30f36252c18282f7045a0a7c23682490c66004c60c853d0a8e1d7c32e87ba8027023c3da8133015a1e02007c00512aa000400483d912b60d9c5b28b63052600344b5802d12f6249c079895700c220bc41a8991135621144fd82f112960c146bd866d0d521cd420b826504c61dbc02883c902ae162c45288a3114e269413687b9044e19d41dc400d800217240338131025e02041b0400980120fac0004009801200341cf892712aa009c4b5858f001e00142a781bf0a2e00045b183d91b6a086c4ad892d080a2adc41788370faa00fc076806f00963064525401196c60002007cb6500010036004800116c60f645b2892712aa255c4b5895b0a12105c4178837108a01bc0b3400980020024005c0390262138404e800d0e4a159c2ba800f092a1c5c0518031188500260028007001200044bd800b0c3e25544ab84c31271002e04e85750ace044424a4007807200040398006801300040b188c70139001e0988773008a0a9c02f813b001d00064be8011001600040048955000e25ac2ad8b1f121a20e406c855b004a05bc0354007800a00e400d812f000e057449c897b1b7a05c404c80a902f211a2000c0010023004410480051b7a07c41e9823312b50046005897b0cfe01cc268852710da1bac008806880030014000800b001210cc38d87290032004c493895512d603cc58f8901121a26bc4fd883911f62ef400e843f032a1894015851308f21bf4426808b0841004e394800100160024493897b12aa19fc4b580f3002613440128991120e246c32e803a80330004004855b12d50006002800b025e00e4270809d001a05fc29e801f01fa03a40008019127205cc354862502820084186832f187100860a18494803f) (ReplayFast.packedGroup 1 0x2cd800107d60024003845f000a0004003802d12f600345b28b630006044c49c400780020fac0028007004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h43 h58 h60 h63 h64 h92 h94 h100 h108 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u107 := (R (R (R Z4144 u43 43) u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z840 65),Z1554,Z2607⟩,⟨⟨(R u7 Z336 7),Z3694,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z964 u67 67),(R (R u100 Z1868 100) u108 108),Z2777⟩,⟨⟨Z488,Z3873,Z488,Z488⟩,(R u7 Z1146 7),(R (R Z2166 u108 108) u122 122),(R (R u57 Z2929 57) u58 58)⟩,⟨(R u94 Z697 94),(R u121 Z1276 121),Z2380,Z3319⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3530,(R u1 Z45 1),(R u1 Z45 1)⟩,Z878,Z1574,Z2648⟩,⟨⟨(R u1 Z389 1),Z3749,(R u1 Z389 1),(R u1 Z389 1)⟩,Z997,(R u37 Z1910 37),Z2804⟩,⟨⟨(R u107 Z529 107),Z3951,(R u107 Z529 107),(R u107 Z529 107)⟩,Z1183,(R u37 Z2281 37),(R u121 (R u107 Z3039 107) 121)⟩,⟨(R u71 Z742 71),Z1355,(R Z2458 u64 64),Z3339⟩⟩,⟨⟨⟨Z158,Z3577,Z158,Z158⟩,Z903,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u37 Z2703 37)⟩,⟨⟨Z444,Z3780,Z444,Z444⟩,Z1034,Z2026,(R (R Z2858 u103 103) u127 127)⟩,⟨⟨Z574,Z4002,Z574,Z574⟩,Z1204,Z2332,(R u121 Z3149 121)⟩,⟨Z772,Z1447,(R Z2511 u33 33),Z3395⟩⟩,⟨⟨⟨Z262,Z3635,Z262,Z262⟩,Z928,(R u100 Z1751 100),Z2755⟩,⟨⟨Z469,Z3824,Z469,Z469⟩,Z1099,(R u121 (R u107 Z2093 107) 121),Z2906⟩,⟨⟨Z626,Z4075,Z626,Z626⟩,Z1232,Z2356,(R u63 Z3230 63)⟩,⟨Z798,(R u94 Z1534 94),Z2560,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z853 65),Z1558,Z2619⟩,⟨⟨(R u7 Z340 7),Z3703,(R u7 Z340 7),(R u7 Z340 7)⟩,Z971,(R u37 Z1876 37),Z2784⟩,⟨⟨Z493,Z3877,Z493,Z493⟩,(R u71 Z1158 71),(R u107 Z2211 107),(R u121 Z2938 121)⟩,⟨(R u7 Z714 7),Z1288,(R u63 Z2392 63),Z3323⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R u65 Z64 65),(R u65 Z64 65)⟩,Z882,Z1584,(R (R Z2668 u36 36) u60 60)⟩,⟨⟨(R u1 Z398 1),Z3755,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1017 u92 92),(R u37 Z1915 37),(R u63 Z2811 63)⟩,⟨⟨(R u107 Z538 107),Z3973,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1191,(R u101 Z2304 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u71 Z749 71),(R Z1363 u28 28),Z2477,Z3353⟩⟩,⟨⟨⟨Z179,Z3593,Z179,Z179⟩,Z907,(R u94 Z1646 94),Z2722⟩,⟨⟨Z451,Z3786,Z451,Z451⟩,Z1058,(R (R Z2034 u36 36) u39 39),Z2869⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4017,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1213,Z2339,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z777,(R Z1470 u30 30),(R u121 Z2525 121),Z3413⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3647,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z940 u3 3),Z1755,Z2762⟩,⟨⟨Z476,Z3828,Z476,Z476⟩,(R u94 Z1107 94),(R u121 (R u107 Z2106 107) 121),Z2910⟩,⟨⟨Z652,Z4134,Z652,Z652⟩,(R u57 Z1244 57),Z2362,(R (R u63 Z3234 63) u64 64)⟩,⟨Z802,(R u94 Z1538 94),(R Z2565 u58 58),Z3452⟩⟩⟩,⟨⟨⟨⟨Z35,Z3512,Z35,Z35⟩,Z866,(R u63 Z1563 63),Z2639⟩,⟨⟨(R u7 Z344 7),Z3710,(R u7 Z344 7),(R u7 Z344 7)⟩,Z980,(R u101 Z1892 101),Z2792⟩,⟨⟨Z505,Z3881,Z505,Z505⟩,(R u71 Z1167 71),(R (R u107 Z2220 107) u108 108),(R u121 Z2942 121)⟩,⟨(R u7 Z722 7),(R (R Z1312 u28 28) u58 58),(R u107 Z2415 107),Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R u65 Z69 65),(R u65 Z69 65)⟩,Z891,(R Z1603 u127 127),(R u100 Z2679 100)⟩,⟨⟨(R u65 Z418 65),Z3759,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1021 u92 92),(R u101 Z1936 101),(R u63 Z2821 63)⟩,⟨⟨Z553,Z3984,Z553,Z553⟩,Z1196,(R u101 Z2313 101),(R u63 (R u57 Z3116 57) 63)⟩,⟨Z759,Z1367,Z2485,Z3380⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3614,(R u100 Z183 100),(R u100 Z183 100)⟩,Z911,Z1729,(R u101 Z2736 101)⟩,⟨⟨Z455,Z3794,Z455,Z455⟩,(R Z1074 u69 69),(R u100 Z2054 100),(R Z2883 u64 64)⟩,⟨⟨Z599,Z4028,Z599,Z599⟩,Z1220,Z2343,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z787,Z1499,Z2541,Z3427⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3665,(R u7 Z314 7),(R u7 Z314 7)⟩,Z947,(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),Z2767⟩,⟨⟨Z480,Z3835,Z480,Z480⟩,(R u94 Z1117 94),Z2124,(R u57 Z2921 57)⟩,⟨⟨Z657,Z4153,Z657,Z657⟩,(R u57 Z1251 57),Z2369,Z3304⟩,⟨Z806,(R u94 Z1542 94),Z2577,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3524,(R u1 Z39 1),(R u1 Z39 1)⟩,Z873,(R u63 Z1568 63),Z2644⟩,⟨⟨(R u71 Z368 71),Z3726,(R u71 Z368 71),(R u71 Z368 71)⟩,Z993,(R u37 Z1906 37),Z2796⟩,⟨⟨Z522,Z3886,Z522,Z522⟩,(R u71 Z1174 71),(R (R (R Z2247 u36 36) u43 43) u60 60),Z2999⟩,⟨(R u71 Z733 71),Z1322,Z2436,Z3334⟩⟩,⟨⟨⟨Z141,Z3570,Z141,Z141⟩,Z897,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2686⟩,⟨⟨Z436,Z3769,Z436,Z436⟩,Z1025,(R u101 Z1941 101),Z2836⟩,⟨⟨(R Z567 u28 28),(R (R Z3996 u60 60) u124 124),(R Z567 u28 28),(R Z567 u28 28)⟩,Z1200,(R u101 Z2322 101),(R u57 Z3124 57)⟩,⟨Z768,(R Z1390 u92 92),(R u57 Z2493 57),Z3386⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3618,(R u100 Z187 100),(R u100 Z187 100)⟩,Z921,(R (R Z1734 u33 33) u36 36),(R u101 Z2745 101)⟩,⟨⟨Z459,Z3820,Z459,Z459⟩,Z1083,Z2064,Z2887⟩,⟨⟨Z612,Z4048,Z612,Z612⟩,Z1226,Z2347,(R u94 Z3199 94)⟩,⟨Z794,(R u94 Z1530 94),Z2551,Z3437⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3677,(R u71 Z330 71),(R u71 Z330 71)⟩,Z954,(R u100 Z1854 100),Z2771⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,(R u7 Z1137 7),(R Z2141 u58 58),(R u57 Z2925 57)⟩,⟨⟨(R Z677 u30 30),(R (R Z4159 u60 60) u124 124),(R Z677 u30 30),(R Z677 u30 30)⟩,(R u121 Z1268 121),Z2374,(R (R Z3312 u124 124) u127 127)⟩,⟨(R u1 Z817 1),(R u94 Z1546 94),(R Z2592 u122 122),Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z843 65),Z1555,Z2615⟩,⟨⟨(R u7 Z337 7),Z3696,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z966 u67 67),(R (R u100 Z1869 100) u108 108),Z2780⟩,⟨⟨Z489,Z3874,Z489,Z489⟩,(R u7 Z1148 7),(R (R Z2167 u108 108) u122 122),(R u121 Z2935 121)⟩,⟨(R u7 Z707 7),(R u121 Z1277 121),Z2381,Z3320⟩⟩,⟨⟨⟨Z61,Z3531,Z61,Z61⟩,Z879,Z1580,Z2651⟩,⟨⟨(R u1 Z392 1),Z3752,(R u1 Z392 1),(R u1 Z392 1)⟩,Z999,(R u37 Z1911 37),Z2806⟩,⟨⟨Z531,Z3954,Z531,Z531⟩,Z1184,(R u37 Z2285 37),(R u121 Z3040 121)⟩,⟨(R u71 Z745 71),Z1358,(R Z2460 u64 64),Z3341⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3579,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z904,(R u94 Z1634 94),(R u37 Z2706 37)⟩,⟨⟨Z446,Z3782,Z446,Z446⟩,(R Z1044 u5 5),Z2027,Z2859⟩,⟨⟨Z583,Z4011,Z583,Z583⟩,Z1205,Z2333,(R u121 Z3150 121)⟩,⟨Z774,Z1461,(R u121 Z2516 121),Z3397⟩⟩,⟨⟨⟨Z264,Z3641,Z264,Z264⟩,Z932,(R u100 Z1752 100),Z2757⟩,⟨⟨Z470,Z3825,Z470,Z470⟩,(R Z1101 u30 30),(R u121 Z2096 121),Z2907⟩,⟨⟨(R Z646 u69 69),(R (R Z4076 u60 60) u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1235,Z2358,(R u63 Z3231 63)⟩,⟨Z799,(R u94 Z1535 94),(R Z2562 u58 58),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R u65 Z22 65),(R u65 Z22 65)⟩,Z859,Z1559,Z2620⟩,⟨⟨(R u7 Z341 7),Z3706,(R u7 Z341 7),(R u7 Z341 7)⟩,Z974,(R u37 Z1885 37),Z2786⟩,⟨⟨Z494,Z3878,Z494,Z494⟩,(R u71 Z1161 71),(R (R u107 Z2217 107) u108 108),(R u121 Z2939 121)⟩,⟨(R u7 Z716 7),(R (R Z1309 u28 28) u30 30),(R (R Z2404 u39 39) u43 43),Z3324⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,Z1585,Z2674⟩,⟨⟨(R u1 Z402 1),Z3756,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1018 u92 92),Z1931,Z2813⟩,⟨⟨(R Z540 u67 67),(R (R Z3977 u60 60) u124 124),(R Z540 u67 67),(R Z540 u67 67)⟩,Z1193,(R u101 Z2307 101),(R u57 Z3110 57)⟩,⟨(R u71 Z751 71),(R Z1364 u28 28),(R Z2482 u108 108),Z3359⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3596,(R u100 Z180 100),(R u100 Z180 100)⟩,Z908,(R u94 Z1648 94),(R u101 Z2729 101)⟩,⟨⟨Z452,Z3787,Z452,Z452⟩,(R Z1070 u69 69),(R u100 Z2048 100),Z2875⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4019,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1215,Z2340,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z778,(R Z1472 u30 30),(R u121 Z2529 121),Z3422⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3651,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z943 u3 3),Z1758,Z2764⟩,⟨⟨Z477,Z3829,Z477,Z477⟩,(R u94 Z1111 94),(R u121 Z2109 121),Z2911⟩,⟨⟨Z653,(R (R Z4137 u60 60) u124 124),Z653,Z653⟩,(R u57 Z1245 57),Z2366,(R (R u63 Z3235 63) u64 64)⟩,⟨Z803,(R u94 Z1539 94),(R Z2566 u58 58),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3515,(R u1 Z36 1),(R u1 Z36 1)⟩,Z868,Z1564,Z2641⟩,⟨⟨Z360,Z3713,Z360,Z360⟩,Z982,(R u101 Z1901 101),Z2793⟩,⟨⟨(R Z514 u3 3),Z3882,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1169 71),(R (R u107 Z2221 107) u108 108),(R u121 Z2943 121)⟩,⟨(R u7 Z723 7),(R (R Z1313 u30 30) u58 58),(R u107 Z2421 107),Z3331⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R u65 Z70 65),(R u65 Z70 65)⟩,Z892,Z1606,Z2680⟩,⟨⟨(R u65 Z421 65),Z3760,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1022 u92 92),(R u101 Z1937 101),(R u63 Z2824 63)⟩,⟨⟨Z555,Z3990,Z555,Z555⟩,Z1197,(R u101 Z2316 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z761,Z1384,(R Z2486 u108 108),Z3382⟩⟩,⟨⟨⟨Z184,Z3615,Z184,Z184⟩,Z915,Z1730,(R u101 Z2738 101)⟩,⟨⟨Z456,Z3801,Z456,Z456⟩,Z1076,(R u100 Z2055 100),(R Z2884 u64 64)⟩,⟨⟨Z602,Z4030,Z602,Z602⟩,Z1221,Z2344,(R u94 Z3188 94)⟩,⟨Z788,(R u94 Z1527 94),Z2544,Z3430⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3666,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z948,(R u107 (R u100 Z1799 100) 107),Z2768⟩,⟨⟨Z481,Z3837,Z481,Z481⟩,Z1129,Z2128,(R u57 Z2922 57)⟩,⟨⟨Z661,Z4154,Z661,Z661⟩,(R u57 Z1253 57),Z2371,Z3305⟩,⟨Z808,(R u94 Z1543 94),(R Z2588 u122 122),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3525,(R u1 Z42 1),(R u1 Z42 1)⟩,Z875,(R u63 Z1569 63),Z2645⟩,⟨⟨(R u71 Z369 71),Z3727,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z994 u28 28),(R u37 Z1907 37),Z2797⟩,⟨⟨(R u107 Z523 107),Z3940,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u71 Z1175 71),(R (R (R Z2248 u36 36) u43 43) u60 60),(R u63 (R u57 Z3010 57) 63)⟩,⟨(R u71 Z736 71),(R u94 Z1331 94),Z2440,Z3335⟩⟩,⟨⟨⟨Z152,Z3572,Z152,Z152⟩,Z899,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u100 Z2689 100)⟩,⟨⟨Z440,Z3775,Z440,Z440⟩,Z1028,Z1957,Z2839⟩,⟨⟨Z568,Z3999,Z568,Z568⟩,Z1201,Z2325,(R u121 Z3136 121)⟩,⟨Z769,(R Z1391 u92 92),(R u57 Z2497 57),Z3388⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3619,(R Z188 u67 67),(R Z188 u67 67)⟩,Z922,(R (R Z1735 u33 33) u36 36),Z2748⟩,⟨⟨Z460,Z3821,Z460,Z460⟩,Z1086,(R u57 Z2070 57),Z2888⟩,⟨⟨(R Z621 u5 5),(R (R Z4062 u60 60) u124 124),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1227,Z2348,(R u94 Z3200 94)⟩,⟨Z795,(R u94 Z1531 94),Z2553,Z3439⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3689,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z956,(R (R u100 Z1865 100) u108 108),Z2772⟩,⟨⟨Z485,Z3861,Z485,Z485⟩,(R u7 Z1139 7),(R Z2142 u58 58),(R u57 Z2926 57)⟩,⟨⟨(R Z678 u30 30),(R (R Z4162 u60 60) u124 124),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u121 Z1270 121),Z2377,(R (R Z3313 u124 124) u127 127)⟩,⟨(R u1 Z823 1),(R u94 Z1547 94),(R Z2593 u122 122),Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3503,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z845 65),Z1556,Z2616⟩,⟨⟨(R u7 Z338 7),Z3699,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z969 u67 67),(R (R u100 Z1870 100) u108 108),Z2781⟩,⟨⟨Z491,Z3875,Z491,Z491⟩,(R u7 Z1149 7),(R Z2168 u122 122),(R u121 Z2936 121)⟩,⟨(R u7 Z710 7),(R u121 Z1279 121),Z2382,Z3321⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3534,(R u65 Z62 65),(R u65 Z62 65)⟩,Z880,Z1581,Z2654⟩,⟨⟨(R u1 Z395 1),Z3753,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1000,(R u37 Z1912 37),Z2807⟩,⟨⟨(R u107 Z532 107),Z3955,(R u107 Z532 107),(R u107 Z532 107)⟩,Z1187,(R u37 Z2291 37),(R u121 (R u107 Z3041 107) 121)⟩,⟨(R u71 Z746 71),Z1361,(R Z2461 u64 64),Z3351⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3589,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z905,(R u94 Z1635 94),(R u37 Z2710 37)⟩,⟨⟨Z447,Z3783,Z447,Z447⟩,(R Z1046 u5 5),Z2031,Z2863⟩,⟨⟨(R Z593 u92 92),Z4013,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1206,Z2335,Z3158⟩,⟨Z775,Z1467,(R u121 Z2519 121),Z3401⟩⟩,⟨⟨⟨Z267,Z3644,Z267,Z267⟩,Z935,(R u100 Z1753 100),Z2758⟩,⟨⟨Z472,Z3826,Z472,Z472⟩,(R Z1102 u30 30),(R u121 Z2100 121),Z2908⟩,⟨⟨(R Z647 u69 69),Z4077,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u57 Z1239 57),Z2359,(R (R u63 Z3232 63) u64 64)⟩,⟨Z800,(R u94 Z1536 94),(R Z2563 u58 58),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3509,(R u65 Z31 65),(R u65 Z31 65)⟩,Z864,(R u63 Z1560 63),Z2633⟩,⟨⟨(R u7 Z342 7),Z3707,(R u7 Z342 7),(R u7 Z342 7)⟩,Z976,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2790⟩,⟨⟨Z496,Z3879,Z496,Z496⟩,(R u71 Z1163 71),(R (R u107 Z2218 107) u108 108),(R u121 Z2940 121)⟩,⟨(R u7 Z719 7),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u107 Z2409 107),Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,(R u65 Z67 65),(R u65 Z67 65)⟩,Z884,Z1590,(R u100 Z2676 100)⟩,⟨⟨Z410,Z3757,Z410,Z410⟩,Z1019,(R u101 Z1932 101),(R u63 Z2815 63)⟩,⟨⟨Z546,Z3980,Z546,Z546⟩,Z1194,(R u101 Z2310 101),(R u57 Z3111 57)⟩,⟨Z754,(R Z1365 u28 28),(R Z2483 u108 108),Z3372⟩⟩,⟨⟨⟨Z181,Z3609,Z181,Z181⟩,Z909,(R Z1657 u92 92),(R u101 Z2732 101)⟩,⟨⟨Z453,Z3789,Z453,Z453⟩,(R Z1072 u69 69),(R u100 Z2049 100),(R Z2880 u64 64)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4025,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1217,Z2341,(R (R Z3182 u30 30) u64 64)⟩,⟨Z780,Z1473,(R u121 Z2532 121),Z3424⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3661,(R u7 Z304 7),(R u7 Z304 7)⟩,Z944,(R Z1763 u97 97),Z2765⟩,⟨⟨Z478,Z3830,Z478,Z478⟩,(R u94 Z1113 94),Z2117,(R u57 Z2919 57)⟩,⟨⟨Z654,Z4147,Z654,Z654⟩,(R u57 Z1248 57),Z2367,(R (R u63 Z3236 63) u64 64)⟩,⟨Z804,(R u94 Z1540 94),(R Z2567 u58 58),Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3519,(R u1 Z37 1),(R u1 Z37 1)⟩,Z869,Z1565,Z2642⟩,⟨⟨(R u71 Z365 71),Z3715,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z991 u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2794⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z3883,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,(R u71 Z1171 71),(R u107 Z2222 107),(R u121 Z2944 121)⟩,⟨(R u7 Z725 7),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2432 u103 103) u127 127),Z3332⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,(R u65 Z71 65),(R u65 Z71 65)⟩,Z894,Z1614,(R u100 Z2683 100)⟩,⟨⟨(R u65 Z422 65),Z3762,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1023,(R u101 Z1938 101),(R Z2829 u39 39)⟩,⟨⟨Z559,Z3992,Z559,Z559⟩,Z1198,(R u101 Z2317 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z764,(R Z1388 u92 92),(R Z2487 u108 108),Z3384⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3616,(R u100 Z185 100),(R u100 Z185 100)⟩,Z917,Z1731,(R u101 Z2740 101)⟩,⟨⟨Z457,Z3805,Z457,Z457⟩,Z1077,(R u100 Z2056 100),(R Z2885 u64 64)⟩,⟨⟨Z605,(R (R Z4031 u60 60) u124 124),Z605,Z605⟩,Z1223,Z2345,(R u94 Z3193 94)⟩,⟨Z790,(R u94 Z1528 94),Z2547,Z3433⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3668,(R u71 Z320 71),(R u71 Z320 71)⟩,Z950,(R u100 Z1848 100),Z2769⟩,⟨⟨Z482,Z3839,Z482,Z482⟩,(R u7 Z1132 7),(R Z2138 u58 58),(R u57 Z2923 57)⟩,⟨⟨(R Z673 u30 30),(R (R Z4155 u60 60) u124 124),(R Z673 u30 30),(R Z673 u30 30)⟩,(R u57 Z1254 57),Z2372,Z3306⟩,⟨Z811,(R u94 Z1544 94),(R Z2589 u122 122),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3527,(R u1 Z43 1),(R u1 Z43 1)⟩,Z876,(R u63 Z1571 63),Z2646⟩,⟨⟨Z386,Z3733,Z386,Z386⟩,(R Z995 u28 28),(R u37 Z1908 37),Z2798⟩,⟨⟨Z525,Z3941,Z525,Z525⟩,Z1177,Z2276,(R u63 (R u57 Z3012 57) 63)⟩,⟨(R u71 Z739 71),(R (R Z1338 u92 92) u122 122),Z2442,Z3336⟩⟩,⟨⟨⟨Z153,Z3574,Z153,Z153⟩,Z901,(R (R Z1630 u30 30) u64 64),(R u100 Z2692 100)⟩,⟨⟨Z441,Z3776,Z441,Z441⟩,Z1030,Z2011,(R (R Z2856 u103 103) u127 127)⟩,⟨⟨(R Z569 u28 28),Z4000,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1202,Z2329,(R u121 Z3137 121)⟩,⟨Z770,(R Z1392 u92 92),(R u57 Z2499 57),Z3390⟩⟩,⟨⟨⟨Z247,Z3620,Z247,Z247⟩,Z924,(R u100 Z1749 100),Z2753⟩,⟨⟨Z461,Z3822,Z461,Z461⟩,(R Z1097 u30 30),(R u57 Z2074 57),Z2889⟩,⟨⟨(R Z623 u5 5),Z4070,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1228,Z2349,(R u94 Z3204 94)⟩,⟨Z796,(R u94 Z1532 94),Z2554,Z3441⟩⟩,⟨⟨⟨Z334,Z3690,Z334,Z334⟩,Z958,(R (R u100 Z1866 100) u108 108),Z2773⟩,⟨⟨Z486,Z3866,Z486,Z486⟩,(R u7 Z1141 7),(R Z2143 u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u94 Z690 94),(R (R Z4165 u60 60) u124 124),(R u94 Z690 94),(R u94 Z690 94)⟩,(R u121 Z1271 121),Z2378,Z3317⟩,⟨(R u1 Z827 1),(R u94 Z1551 94),Z2594,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3505,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z849 65),(R u63 Z1557 63),Z2618⟩,⟨⟨(R u7 Z339 7),Z3701,(R u7 Z339 7),(R u7 Z339 7)⟩,Z970,(R u37 Z1875 37),Z2783⟩,⟨⟨Z492,Z3876,Z492,Z492⟩,Z1151,(R (R Z2169 u108 108) u122 122),(R u121 Z2937 121)⟩,⟨(R u7 Z713 7),(R u121 Z1280 121),(R u63 Z2385 63),Z3322⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R u65 Z63 65),(R u65 Z63 65)⟩,Z881,Z1582,Z2660⟩,⟨⟨(R u1 Z396 1),Z3754,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1006,(R u37 Z1913 37),(R u63 Z2808 63)⟩,⟨⟨(R u107 Z535 107),(R (R Z3957 u60 60) u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,Z1189,Z2299,Z3105⟩,⟨(R u71 Z748 71),(R Z1362 u28 28),Z2476,Z3352⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3591,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,Z906,(R u94 Z1636 94),(R u37 Z2716 37)⟩,⟨⟨Z450,Z3784,Z450,Z450⟩,(R Z1049 u5 5),(R (R Z2033 u36 36) u39 39),Z2866⟩,⟨⟨(R Z594 u108 108),(R (R Z4014 u60 60) u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,Z1209,Z2336,(R (R Z3179 u58 58) u64 64)⟩,⟨Z776,(R Z1469 u30 30),(R u121 Z2523 121),Z3408⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3645,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z938 u3 3),(R u100 Z1754 100),Z2760⟩,⟨⟨Z473,Z3827,Z473,Z473⟩,(R u94 Z1104 94),(R u121 (R u107 Z2102 107) 121),Z2909⟩,⟨⟨(R Z649 u69 69),Z4133,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u57 Z1242 57),Z2361,(R (R u63 Z3233 63) u64 64)⟩,⟨Z801,(R u94 Z1537 94),Z2564,Z3451⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3510,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z865,(R u63 Z1562 63),Z2638⟩,⟨⟨(R u7 Z343 7),Z3708,(R u7 Z343 7),(R u7 Z343 7)⟩,Z977,(R u101 Z1891 101),Z2791⟩,⟨⟨Z499,Z3880,Z499,Z499⟩,(R u71 Z1165 71),(R (R u107 Z2219 107) u108 108),(R u121 Z2941 121)⟩,⟨(R u7 Z720 7),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2412,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R u65 Z68 65),(R u65 Z68 65)⟩,Z887,Z1591,Z2677⟩,⟨⟨(R u65 Z415 65),Z3758,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1020 u92 92),(R u101 Z1933 101),(R u63 Z2817 63)⟩,⟨⟨Z547,Z3981,Z547,Z547⟩,Z1195,(R u101 Z2311 101),(R u57 Z3112 57)⟩,⟨Z758,(R Z1366 u28 28),(R Z2484 u108 108),Z3373⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3613,(R u100 Z182 100),(R u100 Z182 100)⟩,Z910,Z1712,(R u101 Z2734 101)⟩,⟨⟨Z454,Z3792,Z454,Z454⟩,(R Z1073 u69 69),Z2051,(R Z2881 u64 64)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4027,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1219,Z2342,(R (R Z3183 u30 30) u58 58)⟩,⟨Z783,(R u94 Z1475 94),(R Z2537 u97 97),Z3425⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3663,(R u7 Z305 7),(R u7 Z305 7)⟩,Z945,Z1765,Z2766⟩,⟨⟨Z479,Z3833,Z479,Z479⟩,(R u94 Z1116 94),Z2119,(R u57 Z2920 57)⟩,⟨⟨Z656,(R (R Z4150 u60 60) u124 124),Z656,Z656⟩,(R u57 Z1250 57),Z2368,(R u63 Z3237 63)⟩,⟨Z805,(R u94 Z1541 94),Z2574,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3521,(R u1 Z38 1),(R u1 Z38 1)⟩,Z871,(R u63 Z1566 63),Z2643⟩,⟨⟨(R u71 Z366 71),Z3725,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z992 u28 28),Z1905,Z2795⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z3884,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,(R u71 Z1172 71),Z2236,(R (R u121 Z2945 121) u122 122)⟩,⟨Z728,(R u94 Z1320 94),Z2435,Z3333⟩⟩,⟨⟨⟨Z87,Z3569,Z87,Z87⟩,Z895,(R (R Z1627 u28 28) u30 30),(R u100 Z2685 100)⟩,⟨⟨(R u65 Z427 65),Z3763,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1024,(R u101 Z1939 101),Z2833⟩,⟨⟨Z564,Z3993,Z564,Z564⟩,Z1199,(R u101 Z2320 101),(R u57 Z3123 57)⟩,⟨Z765,(R Z1389 u92 92),(R u57 Z2490 57),Z3385⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3617,(R u100 Z186 100),(R u100 Z186 100)⟩,Z919,Z1732,(R u101 Z2742 101)⟩,⟨⟨Z458,Z3816,Z458,Z458⟩,Z1080,Z2057,Z2886⟩,⟨⟨Z609,(R (R Z4047 u60 60) u124 124),Z609,Z609⟩,Z1225,Z2346,(R u94 Z3194 94)⟩,⟨Z791,(R u94 Z1529 94),Z2548,Z3434⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3670,(R u71 Z321 71),(R u71 Z321 71)⟩,Z952,(R u100 Z1851 100),Z2770⟩,⟨⟨Z483,Z3841,Z483,Z483⟩,(R u7 Z1135 7),(R Z2140 u58 58),(R u57 Z2924 57)⟩,⟨⟨(R Z675 u30 30),Z4158,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u121 Z1265 121),Z2373,Z3310⟩,⟨(R u1 Z814 1),(R u94 Z1545 94),(R Z2591 u122 122),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3528,(R u1 Z44 1),(R u1 Z44 1)⟩,Z877,(R u63 Z1572 63),Z2647⟩,⟨⟨Z387,Z3746,Z387,Z387⟩,(R Z996 u28 28),(R u37 Z1909 37),Z2803⟩,⟨⟨(R u107 Z526 107),Z3945,(R u107 Z526 107),(R u107 Z526 107)⟩,Z1182,(R u37 Z2278 37),(R u57 Z3014 57)⟩,⟨(R u71 Z740 71),Z1341,(R Z2456 u64 64),Z3337⟩⟩,⟨⟨⟨Z155,Z3575,Z155,Z155⟩,Z902,(R (R Z1631 u28 28) u64 64),Z2700⟩,⟨⟨Z443,Z3778,Z443,Z443⟩,Z1032,Z2025,(R (R Z2857 u103 103) u127 127)⟩,⟨⟨(R Z572 u28 28),Z4001,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1203,Z2330,(R u121 Z3138 121)⟩,⟨Z771,Z1393,(R u57 Z2503 57),Z3393⟩⟩,⟨⟨⟨Z261,Z3632,Z261,Z261⟩,Z926,(R u100 Z1750 100),Z2754⟩,⟨⟨Z467,Z3823,Z467,Z467⟩,(R Z1098 u30 30),(R (R Z2086 u33 33) u43 43),Z2893⟩,⟨⟨(R Z625 u5 5),Z4073,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1229,Z2351,(R Z3205 u122 122)⟩,⟨Z797,(R u94 Z1533 94),Z2557,Z3443⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3691,(R u7 Z335 7),(R u7 Z335 7)⟩,Z961,(R u100 Z1867 100),Z2776⟩,⟨⟨Z487,Z3868,Z487,Z487⟩,(R u7 Z1145 7),(R (R Z2164 u108 108) u122 122),(R u57 Z2928 57)⟩,⟨(R u94 Z694 94),(R u121 Z1274 121),Z2379,Z3318⟩,⟨Z833,Z1553,Z2601,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
