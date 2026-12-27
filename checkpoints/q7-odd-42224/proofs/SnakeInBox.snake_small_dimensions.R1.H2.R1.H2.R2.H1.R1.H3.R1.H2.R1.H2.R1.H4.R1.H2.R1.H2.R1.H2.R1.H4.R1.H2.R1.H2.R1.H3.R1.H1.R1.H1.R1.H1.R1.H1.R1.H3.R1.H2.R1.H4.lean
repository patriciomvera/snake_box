import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2296097 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106114751733905) (lf 8302034753247350751392) (lf 3424613)) (node (lf 1812111379) (lf 12953575611) (lf 24696717360) (lf 15033171992)) (node (lf 35736342732825) (lf 1679555) (lf 1153061709118554334) (lf 16644522042)) (node (lf 10920688686960707141640) (lf 122060287918278) (lf 3244337) (lf 10920688686960707141640))) (node (node (lf 10000375941) (lf 12416622757) (lf 195719646969892) (lf 3457393)) (node (lf 46731190509573) (lf 17248559295) (lf 1859763) (lf 126454307012636)) (node (lf 123158188531856) (lf 15906513101) (lf 3285391) (lf 14227767363)) (node (lf 10994736881380318601250) (lf 14832853147) (lf 3473729) (lf 10994736881380318601250))) (node (node (lf 92918464454789) (lf 136902151184553) (lf 136904835915977) (lf 3473789)) (node (lf 1261025489527668744) (lf 5704851525) (lf 1007707) (lf 139649252048936)) (node (lf 3020234789) (lf 6510223433) (lf 3244303) (lf 139651399532616)) (node (lf 7449485359) (lf 123709890978005) (lf 3260747) (lf 7449485359))) (node (node (lf 13825851536) (lf 12148121757) (lf 8523735147) (lf 15033171975)) (node (lf 10805813403) (lf 44535120437257) (lf 3113052) (lf 109963242962996)) (node (lf 774711505958748292) (lf 1744981) (lf 3211559) (lf 16644833376)) (node (lf 4362477615) (lf 140202833862875) (lf 3277149) (lf 4362477615)))) (node (node (node (lf 13020446852) (lf 3557187603) (lf 9445746396616225063072) (lf 3359079)) (node (lf 15944596496403) (lf 12819325103) (lf 974899) (lf 92369446043676)) (node (lf 53330676293661) (lf 1925327) (lf 1148555359906676926) (lf 109964048269376)) (node (lf 6789194545579406164104) (lf 15101272265) (lf 3473717) (lf 6789194545579406164104))) (node (node (lf 13221798021) (lf 1564857) (lf 13208400242012121219142) (lf 3359091)) (node (lf 99516339626117) (lf 9445602264933327044768) (lf 205617131085926) (lf 98967321215016)) (node (lf 12013838499) (lf 663631) (lf 3449251) (lf 15435874371)) (node (lf 1053944579064422562) (lf 6510321755) (lf 3178821) (lf 1053944579064422562))) (node (node (lf 1155085) (lf 11585104751532957909018) (lf 136355080093896) (lf 3383707)) (node (lf 50031738724379) (lf 97926090784102505085681668) (lf 8523833403) (lf 13087637548)) (node (lf 29140078338053) (lf 101553310987325458780586000) (lf 3178773) (lf 15034081376)) (node (lf 7449468967) (lf 123709890928797) (lf 3211601) (lf 7449468967))) (node (node (lf 3288473613) (lf 105565197271196) (lf 69826438324327) (lf 10469212184)) (node (lf 2214846491) (lf 1477224663142154248) (lf 69826438225983) (lf 123157382692916)) (node (lf 10846892702916925472774) (lf 1531270608053633044) (lf 3424553) (lf 17047683198)) (node (lf 35737416605713) (lf 1843297) (lf 3293535) (lf 35737416605713)))) (node (node (node (lf 2483101701) (lf 1466531) (lf 811043) (lf 3457387)) (node (lf 46731190509587) (lf 1581121) (lf 811091) (lf 105563585773596)) (node (lf 53330676293649) (lf 1053962173398220994) (lf 141303956119745) (lf 123158187999296)) (node (lf 8560118009301034123400) (lf 136904298930389) (lf 3244351) (lf 8560118009301034123400))) (node (node (lf 581639) (lf 12953526453) (lf 131407277777095) (lf 3342711)) (node (lf 98966516703364) (lf 811075) (lf 140754200363224) (lf 13087604776)) (node (lf 1351717) (lf 1712335) (lf 3178761) (lf 17046683715)) (node (lf 1351106279510458404) (lf 53332555767837) (lf 3260743) (lf 1351106279510458404))) (node (node (lf 9887797121270329483268) (lf 12953542829) (lf 13355992209000575549482) (lf 10469212167)) (node (lf 10404369013426501148690) (lf 918844288368394372) (lf 17114816699) (lf 123156845821996)) (node (lf 88253503491431971867082756) (lf 1008921229322191048) (lf 3490073) (lf 2031823)) (node (lf 16040452267) (lf 1826911) (lf 3342675) (lf 16040452267))) (node (node (lf 5435957257) (lf 69823350956091) (lf 140203773452463) (lf 12482723864)) (node (lf 6375596059) (lf 128107132035271) (lf 14093884496544365527102) (lf 105565599039546)) (node (lf 11745435815) (lf 990910679573217476) (lf 3244331) (lf 11745435815)) (node (lf 4362477609) (lf 12986944728738600452128) (lf 3408225) (lf 4362477609)))) (node (node (node (lf 4630814725) (lf 1387137825643986964) (lf 15772442787) (lf 3342703)) (node (lf 29138736029701) (lf 175926223028256) (lf 2056419) (lf 10469629980)) (node (lf 123708011454621) (lf 5436448781) (lf 3187075) (lf 13422362691)) (node (lf 58826892337187) (lf 6241869907) (lf 3350935) (lf 58826892337187))) (node (node (lf 40133852274697) (lf 16711688377) (lf 1071984270166999206) (lf 3375485)) (node (lf 1261025489527668744) (lf 1859779) (lf 1153058409375531192) (lf 116559507521576)) (node (lf 3020202019) (lf 1712209) (lf 3244301) (lf 116561655005256)) (node (lf 8707655931444491223180) (lf 6241820749) (lf 3457353) (lf 8707655931444491223180))) (node (node (lf 385041) (lf 12550774941) (lf 16040943787) (lf 12885426183)) (node (lf 1286173) (lf 15503794375) (lf 25502367836) (lf 102266661453876)) (node (lf 99517413531813) (lf 12470404363979179180050) (lf 3522845) (lf 126458065109076)) (node (lf 35737416622125) (lf 12913153249393756454942) (lf 3490133) (lf 35737416622125))) (node (node (lf 11879456905) (lf 69823216705567) (lf 24696963152) (lf 13422362648)) (node (lf 35736342749213) (lf 8560262142083443769480) (lf 141304358985919) (lf 13893058618)) (node (lf 1384489) (lf 990910679573102740) (lf 3440941) (lf 1384489)) (node (lf 97318524526761) (lf 141302345490593) (lf 3514795) (lf 97318524526761))))) (node (node (node (node (lf 1335429) (lf 1466419) (lf 9445746397716005191840) (lf 3457381)) (node (lf 3422724115) (lf 12953575599) (lf 1007735) (lf 15435874328)) (node (lf 53328528777241) (lf 1794253) (lf 1153061709118554302) (lf 139650460008506)) (node (lf 1333088032240467976) (lf 15101272277) (lf 3375413) (lf 1333088032240467976))) (node (node (lf 13221601413) (lf 12416622741) (lf 195719646969892) (lf 3482023)) (node (lf 46732801187861) (lf 141300197744817) (lf 1728691) (lf 16644276252)) (node (lf 1335331) (lf 14832738501) (lf 3293443) (lf 14228676692)) (node (lf 129204227498147) (lf 9224371956933029675162) (lf 3506497) (lf 129204227498147))) (node (node (lf 110512261111941) (lf 1116998273120764072) (lf 136904835915945) (lf 3506557)) (node (lf 1269787) (lf 46734143692805) (lf 1007675) (lf 98967589650476)) (node (lf 29139809902597) (lf 53331750363153) (lf 3260687) (lf 14227767375)) (node (lf 4228243499) (lf 123709890977949) (lf 3293515) (lf 4228243499))) (node (node (lf 1187857) (lf 105565599989932) (lf 8523735143) (lf 15435874311)) (node (lf 14832345243) (lf 1477224663142154308) (lf 2089087) (lf 12080242740)) (node (lf 1368103) (lf 51132995510293) (lf 3227943) (lf 139653010145376)) (node (lf 35737416605737) (lf 17114603743) (lf 3211615) (lf 35737416605737)))) (node (node (node (lf 1089541) (lf 1482931) (lf 1859683) (lf 3408231)) (node (lf 29138736029715) (lf 17114325179) (lf 1007715) (lf 94568469331996)) (node (lf 35736342700049) (lf 1794243) (lf 141304358969569) (lf 12885549120)) (node (lf 8560118009301034123428) (lf 16711950553) (lf 3506485) (lf 8560118009301034123428))) (node (node (lf 7231862348606289805445) (lf 1515687) (lf 13208400242012121219110) (lf 3228023)) (node (lf 117108525670533) (lf 565315) (lf 141303956185305) (lf 102265856147496)) (node (lf 15235063971) (lf 647239) (lf 3482023) (lf 15436636262)) (node (lf 1417261) (lf 6241869909) (lf 3227973) (lf 1417261))) (node (node (lf 24740957921293) (lf 11585104749883086422042) (lf 128108541313192) (lf 3408255)) (node (lf 50029859659795) (lf 117111747322053) (lf 8255135803) (lf 109962706092076)) (node (lf 3557138469) (lf 123709085556937) (lf 3408153) (lf 15435874383)) (node (lf 7449600047) (lf 123709890863261) (lf 3244369) (lf 7449600047))) (node (node (lf 5435957261) (lf 1564735) (lf 110621361574202983892762670) (lf 11274616856)) (node (lf 4228128799) (lf 1477224663142137864) (lf 14093884496544902529118) (lf 126455917625396)) (node (lf 10847144907794593103878) (lf 12544200348022960848916) (lf 3457321) (lf 10847144907794593103878)) (node (lf 4362477613) (lf 53332690051105) (lf 3318163) (lf 4362477613)))) (node (node (node (lf 4630585349) (lf 1482805) (lf 7181492323) (lf 3162479)) (node (lf 46732801122323) (lf 35738356162593) (lf 811059) (lf 10469531676)) (node (lf 87046200935750735069642768) (lf 1679437) (lf 141304291655872) (lf 126456722931776)) (node (lf 8560118009301034107016) (lf 136903762026697) (lf 3277119) (lf 8560118009301034107016))) (node (node (lf 1122313) (lf 12416622761) (lf 131407277777063) (lf 3449251)) (node (lf 116558702747780) (lf 1614019) (lf 140754200363192) (lf 109962437656616)) (node (lf 29139809902627) (lf 1695943) (lf 3227913) (lf 17047249022)) (node (lf 1351106279510458380) (lf 6510321741) (lf 3342663) (lf 1351106279510458380))) (node (node (lf 95117487743109) (lf 12953542813) (lf 16040960235) (lf 11274616839)) (node (lf 120409073885339) (lf 1630279) (lf 16846250171) (lf 126455380754476)) (node (lf 95119098552483) (lf 1728595) (lf 3522841) (lf 17046683727)) (node (lf 16040452263) (lf 69825498701915) (lf 3391829) (lf 16040452263))) (node (node (lf 5436088337) (lf 69823350956079) (lf 1076488969238724782) (lf 12885426200)) (node (lf 6375858207) (lf 114912455614601) (lf 14093884494345342271550) (lf 13087752250)) (node (lf 15503532199) (lf 990910679573217428) (lf 3309867) (lf 15503532199)) (node (lf 3288670225) (lf 1585320401457250336) (lf 3440993) (lf 3288670225)))) (node (node (node (lf 10000343173) (lf 1387137825643986964) (lf 1053968771877191842) (lf 3375473)) (node (lf 46730922074117) (lf 1441187619047604256) (lf 2056403) (lf 13892812828)) (node (lf 123708011454609) (lf 6241755205) (lf 3195139) (lf 13423370312)) (node (lf 58827831877675) (lf 104576584825608357357961242) (lf 3375425) (lf 58827831877675))) (node (node (lf 40134926082057) (lf 16711622825) (lf 1044962122311188646) (lf 3391869)) (node (lf 153933775577108) (lf 1613893) (lf 2056315) (lf 123156577386536)) (node (lf 3557072931) (lf 53331750395977) (lf 3326221) (lf 123158724870216)) (node (lf 1433647) (lf 6241820701) (lf 3162443) (lf 1433647))) (node (node (lf 9961593105864873607174) (lf 12953493677) (lf 16846250155) (lf 13422362631)) (node (lf 10477894764999764770828) (lf 1035941177416278210) (lf 3113082) (lf 105565196386356)) (node (lf 95119098552453) (lf 1745107) (lf 3178785) (lf 16644735060)) (node (lf 3288719405) (lf 12913288357932668928030) (lf 3539285) (lf 3288719405))) (node (node (lf 14026940553) (lf 11732417495893935505438) (lf 24696963120) (lf 647192)) (node (lf 35736342749209) (lf 8560262142083443753096) (lf 141304358887615) (lf 116560715481146)) (node (lf 26940786663461) (lf 1827033) (lf 3457325) (lf 26940786663461)) (node (lf 106114751783081) (lf 141302345474265) (lf 3539297) (lf 106114751783081))))) (node (node (node (node (lf 1597573) (lf 3959857203) (lf 9445746397716005126304) (lf 3506533)) (node (lf 5570207763) (lf 17114341567) (lf 974947) (lf 2031640)) (node (lf 35736342732817) (lf 1925325) (lf 1153061709118423230) (lf 12885450816)) (node (lf 1333091880732508168) (lf 14564368585) (lf 3391797) (lf 1333091880732508168))) (node (node (lf 11074183301) (lf 12148056213) (lf 23891312676) (lf 3506545)) (node (lf 46732801122309) (lf 17248559281) (lf 137454121795762) (lf 139648446742556)) (node (lf 2617548835) (lf 13758931085) (lf 3326211) (lf 15033172035)) (node (lf 1053937981860438178) (lf 1810525) (lf 3522881) (lf 1053937981860438178))) (node (node (lf 110512261177481) (lf 1531963) (lf 128108608430249) (lf 3539325)) (node (lf 32437673631771) (lf 5704884293) (lf 8523833451) (lf 102266124582956)) (node (lf 3557105701) (lf 5436416017) (lf 3293455) (lf 14228774996)) (node (lf 7449468971) (lf 121510733455517) (lf 3342667) (lf 7449468971))) (node (node (lf 1140957193) (lf 105565599924380) (lf 7449927727) (lf 2031623)) (node (lf 14832378013) (lf 12101424440460528091144) (lf 69826975227967) (lf 13893009460)) (node (lf 56627600613411) (lf 1531274456545771588) (lf 3326247) (lf 16644882534)) (node (lf 26941055115281) (lf 17114587355) (lf 3244383) (lf 26941055115281)))) (node (node (node (lf 872488965) (lf 12550840499) (lf 843875) (lf 3424615)) (node (lf 46730922074131) (lf 17114325167) (lf 1007699) (lf 98966515908636)) (node (lf 53328528744465) (lf 1925315) (lf 141304358969537) (lf 13893107776)) (node (lf 8560081976655523119240) (lf 16711885001) (lf 3522869) (lf 8560081976655523119240))) (node (node (lf 73735) (lf 1466535) (lf 13208400238163494748198) (lf 3252619)) (node (lf 117110136348821) (lf 581699) (lf 141303956185273) (lf 105564391079976)) (node (lf 15235080355) (lf 778319) (lf 3514795) (lf 2031683)) (node (lf 26941055131685) (lf 6241869853) (lf 3342661) (lf 26941055131685))) (node (node (lf 24740957888517) (lf 9224227823600260169882) (lf 1925227) (lf 3539327)) (node (lf 10404224882845128286226) (lf 112713432342661) (lf 17114816747) (lf 13892943916)) (node (lf 3020201989) (lf 123709085556881) (lf 3424537) (lf 15436734566)) (node (lf 16040468655) (lf 121510330736797) (lf 3293521) (lf 16040468655))) (node (node (lf 2214731785) (lf 35738356244527) (lf 140203773485287) (lf 11543085080)) (node (lf 6375612447) (lf 114912455614661) (lf 14093884496544902529086) (lf 16644472884)) (node (lf 96218610196643) (lf 1531274456545656852) (lf 3522857) (lf 96218610196643)) (node (lf 3288702993) (lf 1585320401457348688) (lf 3342687) (lf 3288702993)))) (node (node (node (lf 2483134469) (lf 169328347856932) (lf 15772475619) (lf 3211631)) (node (lf 29139004497941) (lf 1441187619047604256) (lf 679987) (lf 13087506460)) (node (lf 106113677893777) (lf 5436448837) (lf 141303889002688) (lf 16644571200)) (node (lf 32438747504683) (lf 136904298930377) (lf 3309887) (lf 32438747504683))) (node (node (lf 22541666164741) (lf 16711622837) (lf 128108608413863) (lf 3187075)) (node (lf 18143619751945) (lf 1630403) (lf 140754200232120) (lf 11274936360)) (node (lf 2751766563) (lf 1827023) (lf 3178765) (lf 13422420040)) (node (lf 1351104630041640972) (lf 53332555702301) (lf 3375433) (lf 1351104630041640972))) (node (node (lf 95118293082253) (lf 12550840493) (lf 16040943843) (lf 12080021511)) (node (lf 14631010459) (lf 12027628456416746422278) (lf 16846119099) (lf 16644407340)) (node (lf 99517145063587) (lf 6107603027) (lf 3244315) (lf 17047347326)) (node (lf 16040583343) (lf 53332690034719) (lf 3424597) (lf 16040583343))) (node (node (lf 5436219409) (lf 69823350956063) (lf 1144045712696787118) (lf 548888)) (node (lf 1318945) (lf 8560262142083443769540) (lf 141304358985967) (lf 109963645616186)) (node (lf 15503515811) (lf 972894631594852500) (lf 3326251) (lf 15503515811)) (node (lf 4362477585) (lf 1585320401323032608) (lf 3473761) (lf 4362477585)))) (node (node (node (lf 11074084997) (lf 169328347742228) (lf 23891558468) (lf 3408241)) (node (lf 46732801155093) (lf 1441187619047604256) (lf 2056371) (lf 116558702215196)) (node (lf 105563922071696) (lf 5167947789) (lf 3227907) (lf 1695811)) (node (lf 10994520702001000833058) (lf 14967087323) (lf 3408193) (lf 10994520702001000833058))) (node (node (lf 79791760533807327459983364) (lf 136902151184565) (lf 1071984270166769830) (lf 3416479)) (node (lf 153933305774088) (lf 46734412161093) (lf 1040507) (lf 126455112319016)) (node (lf 29140078370853) (lf 5436448841) (lf 3162383) (lf 126457259802696)) (node (lf 3288719399) (lf 6241755165) (lf 3195211) (lf 3288719399))) (node (node (lf 1433745) (lf 12953493661) (lf 1957999) (lf 1695751)) (node (lf 10478164982626875818004) (lf 1646665) (lf 25502367836) (lf 12080144436)) (node (lf 99517145063557) (lf 14698586323) (lf 3277089) (lf 139652204838996)) (node (lf 35737416622121) (lf 12913288357382577569822) (lf 3359067) (lf 35737416622121))) (node (node (lf 14027071633) (lf 11732696719620923834398) (lf 202317522141232) (lf 1695768)) (node (lf 53328528793625) (lf 12175328519692063703106) (lf 141304358756543) (lf 123157785346106)) (node (lf 26940786647049) (lf 1777863) (lf 3522861) (lf 26940786647049)) (node (lf 106114751766697) (lf 123709890961569) (lf 3375461) (lf 106114751766697))))) (node (node (node (node (lf 1597603) (lf 3557187619) (lf 9445746397715736690848) (lf 3539301)) (node (lf 1220629) (lf 140200686117039) (lf 974931) (lf 17046683672)) (node (lf 53328528777233) (lf 1794255) (lf 1153061708313116862) (lf 13087801408)) (node (lf 1333091880732491784) (lf 16711885013) (lf 3424565) (lf 1333091880732491784))) (node (node (lf 13221666949) (lf 828761849185206420) (lf 1892455) (lf 3539313)) (node (lf 83418980732527781374738436) (lf 17248559265) (lf 8523800679) (lf 94569274638376)) (node (lf 11208532131) (lf 1695823) (lf 3350935) (lf 15033983072)) (node (lf 1053944579064430763) (lf 53332555817045) (lf 3547567) (lf 1053944579064430763))) (node (node (lf 109960827576452) (lf 11585104751532957909034) (lf 136904835670185) (lf 3359103)) (node (lf 32437539397651) (lf 5704818693) (lf 8523833435) (lf 105564659515436)) (node (lf 2751766533) (lf 6510223377) (lf 3326223) (lf 15033172047)) (node (lf 4228243495) (lf 123709890928845) (lf 3178833) (lf 4228243495))) (node (node (lf 2214731789) (lf 102266662387868) (lf 8523735087) (lf 17046683655)) (node (lf 8117288054694580748428) (lf 1477220814650114056) (lf 69826975096895) (lf 116560312827956)) (node (lf 56628003282983) (lf 1531274456545771540) (lf 3408169) (lf 139653412798566)) (node (lf 3288703017) (lf 1144037465621479630) (lf 3277151) (lf 3288703017)))) (node (node (node (lf 1409359877) (lf 1532083) (lf 876643) (lf 3359083)) (node (lf 29139004465171) (lf 1144019871287689390) (lf 1007667) (lf 102265050841116)) (node (lf 53330676293657) (lf 1925339) (lf 141304358772929) (lf 116561118134336)) (node (lf 8560118005452542083208) (lf 123709622493385) (lf 3359035) (lf 8560118005452542083208))) (node (node (lf 319495) (lf 104465954128038) (lf 108203214782563297027211302) (lf 3277175)) (node (lf 117110136283269) (lf 680003) (lf 141303956054201) (lf 11274838056)) (node (lf 8338730055520019054755) (lf 909391) (lf 3547567) (lf 2031811)) (node (lf 26941055082509) (lf 6510321749) (lf 3227975) (lf 26941055082509))) (node (node (lf 9887797112474236461060) (lf 12953542837) (lf 7449960491) (lf 196615)) (node (lf 10404368998033204142098) (lf 117111478853765) (lf 17114816731) (lf 116559775957036)) (node (lf 3557072901) (lf 123709085524113) (lf 3473689) (lf 2031695)) (node (lf 12819226795) (lf 1008927827197264028) (lf 3227987) (lf 12819226795))) (node (node (lf 3288473609) (lf 35738356244511) (lf 140203773485231) (lf 12080021528)) (node (lf 4228112411) (lf 128106595147973) (lf 14093884496544902398014) (lf 139650057355316)) (node (lf 11342766243) (lf 121510330671253) (lf 3195179) (lf 11342766243)) (node (lf 35737416572945) (lf 1585320401457348640) (lf 3375457) (lf 35737416572945)))) (node (node (node (lf 4630618117) (lf 169328347856916) (lf 15504007331) (lf 3285391)) (node (lf 46731190542357) (lf 175926223028272) (lf 13651140118577370775602) (lf 109961632350236)) (node (lf 123705863938193) (lf 6241787981) (lf 3162371) (lf 139650862661696)) (node (lf 32438613270563) (lf 1794139) (lf 3326271) (lf 32438613270563))) (node (node (lf 22541666230281) (lf 12953526441) (lf 1071984270166999238) (lf 3219847)) (node (lf 1261025489527668744) (lf 1728707) (lf 136904768684216) (lf 13892911144)) (node (lf 29140078338083) (lf 1958095) (lf 3195149) (lf 13893173320)) (node (lf 1351106279510409228) (lf 6510321693) (lf 3424585) (lf 1351106279510409228))) (node (node (lf 112711552966797) (lf 12550840477) (lf 16846282987) (lf 12482723847)) (node (lf 14631256219) (lf 12027736546106338197510) (lf 1144052309766652090) (lf 139649520484396)) (node (lf 99517413499043) (lf 5704933395) (lf 3277083) (lf 123159530176596)) (node (lf 1450033) (lf 69825498701855) (lf 3473749) (lf 1450033))) (node (node (lf 10805715081) (lf 69823216705583) (lf 7449747505) (lf 1597464)) (node (lf 18144022470681) (lf 8560262138234951729288) (lf 141304358985951) (lf 12482895930)) (node (lf 15503581351) (lf 990909030104334484) (lf 3391789) (lf 15503581351)) (node (lf 91880723694654925561987088) (lf 141302345490653) (lf 3490145) (lf 91880723694654925561987088)))) (node (node (node (lf 13221568645) (lf 12148170917) (lf 23891558436) (lf 3441009)) (node (lf 29139004465157) (lf 175926222913568) (lf 1859795) (lf 123155772080156)) (node (lf 123158188531868) (lf 6241755149) (lf 3252619) (lf 1695939)) (node (lf 10994736874783114616866) (lf 16846135515) (lf 3440961) (lf 10994736874783114616866))) (node (node (lf 79791760605864921497911300) (lf 136901614280873) (lf 1071983720075411622) (lf 3441021)) (node (lf 153933775577096) (lf 5167980613) (lf 1007723) (lf 16644374568)) (node (lf 24741763391493) (lf 6510223437) (lf 3211535) (lf 16644636744)) (node (lf 4228259887) (lf 105180088500219139439820828) (lf 3244363) (lf 4228259887))) (node (node (lf 1695889) (lf 12953428125) (lf 7449960551) (lf 14227767303)) (node (lf 10478164982626875768844) (lf 44535120453701) (lf 25502367836) (lf 13087703092)) (node (lf 99517413499013) (lf 1794259) (lf 3309861) (lf 126458870415456)) (node (lf 3288719401) (lf 15101321435) (lf 3490139) (lf 3288719401))) (node (node (lf 7674638256168252833928) (lf 11732696719070832476190) (lf 202317522141232) (lf 14227767320)) (node (lf 53330676293663) (lf 1695949) (lf 140204578824415) (lf 126456320278586)) (node (lf 1333091880732508196) (lf 1827015) (lf 3178801) (lf 1333091880732508196)) (node (lf 97318390276241) (lf 9445746397716005191888) (lf 3391845) (lf 97318390276241))))))
set_option maxRecDepth 524288 in
private def p2296097 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14f402d45238a82016a000c5230001149629280008a330ca428c4531805a14c23f5c2370fd505ae017816a82d300bc0b44359855e0d62235c32f08d50f7619683dc87b30cb41ec42c985560b2201fc02d007d00f6016803c85af00c416b42d580620b521a4c32906910f6e19683da8f130a2c467435186620d42239c33708e50f9e19a83e685a30acc1684475866e11d220dc2b90f110b6e15c841a856b0ad416d41a583a2069246cc46311af103421548d5910e1372469c3e30805234616c84368a87150c02d48cf89a214222a4c209040e050c28f427b89da11ec0ef84eb08f603cc0f9854904f5233604e87988a37146c00048cb80820622464c3d10a11163e324858e918f124c20f44978c92125a0d1c1a3025d1476000851d0aa923161a7840091870f441c047e98fd2085a460c4dd117f176410e48bd88ae14140b888bb893a08ba45cc3e30a11220e44184dc916f051433548b583f207fc030455b80b614f431a855a916711b428148b188ba11fa30bc4bd09b915262a4805a8a87185c2a147af8c921eba457c337066610f2456c28300c11f9e44885290429080610087e688af141c2828337093a115c117817308e522ae146806091530d0424048a789061372450c489090e2282452c4d11019069622c81a4914712f427745178c6a145c00045ab8c5a16aa299c62d0a65228610b889f8f460d9a44ec35b06ed226e2618899876e13722e2c5c505f9225e11f84b6912b144c25a463d828a061a2ffc63d0bfd224e2f983f49123123c24984df111f154c20f488d8fde1072445c45f0eed22261d7836690fb00cc43e4887891a0d9a42ac2c110a9221610c87e9892a0d9a2b5c82f0fd215aa441c81506cd2206288887f871612d243ec163030921ee26d87f78f7212022bfc1f70afe016a3f6c5530839180e26c85538fee180a2a8c7ed0aa11536319854c8a5f14bc2a94879870e0dca43bc23b096914fe29f805a90eb103421448738efe086a438c441096121be07a829e90db0e5425a452b8a5615aa435c163045d21a602d85c70c6a14f2433c769047e21962238863871a12da430c23310bf05cc117485d871a12d23c3c787030d15a631985689087025c42147878f0e15a242dc34107e916fe2df82fc90b3040414c476f8e661dba42bc7e10acd2156206841c90a70b042124851813a213e08780ba909b0ec4422484b871a12c2424c1f1053d211e1c58762908b0b041b64843820620fa420c38b096120fe01d80c0907b02741b445e182de08ba09fc13f030d17062f0852185fa14842e0483b89360b2c1c28370907317e42a8429581760a542c3c7870a9914a62c385890a5214ac31f8603106f137c245841e906b0d04174463b89b61e4c14b45ff8bfe18ec419c41f0916136a3eac48f09121f52418c10f0f86136a417c09d04391466039817f030e071c02d853d0a32156c2e3811300760d22416c05b04fe15262a186170b25029e00080a70a2e18d42a443df87be0d7c1c0482b81ea0a62323c6470c92160a2ddc5190b760bf2414c40d083d209e0fa834709012096102821b1047176426d44f3813a085c24a836889e313cc24184f090431324123481f8912123c277481d8916123c210881b8efe085240cc1450dd9205e0e981cd0321205631f85d58c661752409c48f09b920461aa83ab06d5203e23184788b7b16f417e480d87c61412405c2d90dd520260a98188900f09ac14d48058f6218e23e8c3af07e918263e8860890071e8c1b448018fb60a7a3ffc29f0fb608722d8c6170b610936268824c8ffb12f426d47fb898613723fcc48d09b915ee0db857b09b51fde311864082db054c0fc816d03191fd614285028fe7002415982b505ed1fc63bf84208fdf180c31185d68fdb17e432147eb83f605c40c847e98a5616222acc52f0ab115ee32086230af51f9e0fd80608fcb120421287e38c3a1f8631e85fe8fb306dc3ec84248fbf0edc06f47dd85b210ea2bbc63d0aed1eee2c386330af1174e1fa87bb0ba51f6e2c2859c8adf18dc2b747238e4600223ecc5790c0318cc30046f38de600223ebc7570eba142c3ad47d58f660a5a3e9c23509691f46324861a8f9f119422f87cd80b60bf429f86370b791f2e18783ce8f9308d43e3c38709691f161e483728f871e4c14f47c18b4617de2fc85f68f7f0fbc3dec63b0f7718f42f847b98f2218723dbc4eb0f6b1ec430d47b389da166e2cd86468c1b18cc30647b18c92191a3d7c60908551eb6080829e8f570d6c25247a9870e12da1aec35d0949166e324859a8f4f085c2c6c52f0b191e961ad83808f4714b42c546298776137224bc629092d14c602d803f0a7a18d429845478b66149e02d85270a8d1e861db83ee8f3f052c10a4115822a01823cec4df0f37085c2ecc7750c7d14b629685d88f33081410b4795821e1e523cbc79305311e5614c84dd0f2716743c8c63d0c751e3e11a84b28f1b08fc259478b8c9218223c4c12b08351e1e319859e8f0b000402d851b0c6e14fa3c1c06301be037402880c70a72147e000851d8a3e14723c0c41f0eff16243bec6230c051dee10282148b4b14bc2d247798c7a174a3bbc00105fa147431685be8eeb14a42c347738986136a2c2c63d0b0915fe29e86350afd1dc608b80608edf05540ae80088edb0b041b2430d861a00221dac33f076a0fd23b5c1eb052d) (ReplayFast.packedGroup 6 0x7c44f3c29f13cb16743c884e093c724444f0c77d0c82136a4efc4db0f7211e24eec14509b6176410a49db86da24cc15e87cc93b30ebc4ebc4dd0c7e18042ea89d585821074248836493a7025c080883e93a30d541d589b1936213724e7c50b0716234a4e6c1e710f5272e1ca8904910308e444049c991021b424d9c3af136613624e3c2350416089a3d6c1f10f5927164d487bd137d270e1a3810d0fa103de06280f701b926fe1a081030fa11f3e240847b068e0cfc3e74943875e26ea41ac03b058226fa0f9c34109b218fc32086430b6e17742fb8835090211e41f681df03e6118c4a149c18a1a12ca4dfc3af0682136417585b70c7d26f623184a708f605ec21549a78dc21104375497780760b0426d863f0c8216dc2ea86010bba0b9c175896d084a269c20e898700620ab419e814709220d941b483ab12ed1e561d787949377130c08781f10f8613724dcc4c3136f07c441849b581920e9a4d9c63f0baa0db24d8c63f0baa0d924d7c1e3106126b618a85be9357103c48840e984de03a414c49a9898618a2074c0e90491269e207841c934b16fc208851e9347078c48941dd83ba09cc14b49a18b7e16bc16a499f8ade14fa4cec1f108f6265c26d84e1053e0a5c25f84c1077203ec0e587cc93370f4420040cf8496091c07780ce93330d541b2499783de2656085829e93271a7c13086d08b83118427643bf8b820efa4c8c69f015200224c7c03b05d126361dc84d893170ca419683ec93130abc1558364930f0ca4197847892db10444b64951924625443e6498588be10a209fc035027d260e07d82989303042c291497f806a051c0c3497d830e04940c2417d82fa02fa227c44f033d25ee01b897982d606124bbc08d0eed21a6434834892eb043c14c497383e20a5a0f2c1e5030d25c60f381f10d8d25be32485be92db04d420f496b806e042c0604107820e0fd24b4c1090531259e092816a92cb00ec0c14963805a02fa4b0c329065e11fa4afc317062a0db24aec52f0175256e42789599072168c14c4957856e0ae4252495586520cb41f949538ac205aa4a8c2af05560da24a7c0fb04de0a624a6c1dd04da0a5a1d3c355074e0f4c1cd494b81d603b42774949865e0cb42754947855e0ac424b492f89920f5c4974945899209dc23384ec8057037c1b68049057600aa492c09d1249250e1eb8546928309c4481493f8296086a49ec38d097123ce1ca88f2927707c408788009273158c0b5493788c6129c2754935881e107a499c355074e0d9a498c46108f524be13c84ee925b025c05d492b8f6a11ea3edc7db042924a6138885881cf108430386050b1a14b410c84951079035e06b80e691cb1c34472492787161c42492c79904e2247a399c0050e65248e01680bc924300ec31e480190021e6248fc7db0531247641c80ba923709cc13a852292331df421049178ada14bc4874915871a1bd2489c10f053d239e37288e69223050420f490f8416061c0988227010e02f2486c4270895242e08781010d3d236e0f8810f11b60a72421c7e1083d18961a0847f0c4e187c312852f10851f8e3f1847a87cf0f9c1c049098bee1892483c09707620d9a482c235096d240e26488f091b7168c2fb859f0b6e153446d4901845610ea3f2c1e706821f9247fc2c1084123f622e847a8b37132413882970b3623c247dc339080923e61a1833b11d923de2fb83f491eb0e34479c441096d23c6253846309d923be2db861e825704ac2524785800a1e1221cc44108711cbe002872e91db0f4c1eb87cc91d700ec0c348e9806a060a025c1e5009606da467c005119d239e00380050c41239600380050c45238e054862a91c3027410b48df8882212a2a7c5b90a9d237619f87cc908716dc2fb884291b7043c42148cf800e17aa449c49f0701210e01d8341107e0bac1b183f4904b078c14b472b82060ec439588428f0b001c3794733800e1842397c0070c5506560ca87848e570d042a688928e4f079c24045478656151c16b471f828220a238dc1eb09011c1e2c380c08dbf05040c346c988da10da358c3b70212037234ac6b50d5e1e1233bc49b06e5135629385ec874713541d1424d841e0a2c1264649840e082428f407f808201fa31bc4e109b60eb41de84bf0b7d18d624d83748c67128c1bb4631828a1a22317c2b306ed146607585188623130c41242b586660ad216bc32b05ad0b5619582d485af0ab416b42d5855a0b52003c00706210016002831080131c9c004462d8cee0022315c72f0011188e38380088c431b7c00446138e560022308c6950011183e39980088bf31ac400445eb8d9200222f4c71b0011166638f800886170c2c00442b7856e0022180c30100110ace159800885730ae400445258b3214922cbc5990b2d15d62cc85748acb16642b2453b8b3214ea17ec5eb05f9016e2f5805a800317ac00045cd8bd617322efc5eb0bd112a631684a886b318b41ac45638c5a158a2d7c62d0b5d16f631b85bc8a3718dc28d45378c6e14da29ec6350a79169e31a86128adb169c2b6457d8b4e15f22dbc6330b6d15162fc85448b87188c2e145dd8c4618822dcc6230b7111463248450873719241cd44a98c5612a22e8c6310951173e31784a888a3183c22845c38c2211421cdc5dd073515162ef839a86b3173c1ac45418ba20d6217ec5c305f9016e2a2805a8a7b)) (q (ReplayFast.packedGroup 6 0x8d405e8a490dfe1e3c22386f50f921bec42a86050a5a0b0425a86f314f91f2605e856b0f921b62540c275150915ae541823b0d562a0437886710ad607c437a803b12412a1e10e821501321922542c53f0a46146c324808b042d24860a2863d0ace16143f08807918e08522b5c56b0df602f449086fd150608ec3558a810de2290c40386fe92432a043788a8304761aac0f886710ad61bec05e810f053e16743f089210dea290c52586fe924307c4087829f0b3e15a44904a838ad61bec05e87c6950315ac37d80bd14ff08e43e34a7b875e1fa23fbc7f709c1227e11d8a488ad719c42b58a7b0fd3027444f86450c7e16342ea87e8913f027440984dd11c2123444f4a7d86da29ee1d7838b0df929e6142837b0a0915ae05e856b096108a6114880c8ad729e433882390de208ec355856b0dfe05142068781105d15ae22086f5028a15aa53cc0bd096920760a28425103a278253bc14502fd29d62b681f10076245c31e86d894e709cc13a87cc94df111c50e4a6983c21f3452dc4bf09b528761c984b6937b119c23087cc8f7f1efc26e47bd8f7a137241ac0330321203e1a0880e8f43040c3d047b7888610f2379ca1d0caf021c4e3427b89ba07ce48e8642817b02f441a86fa817b02f4378850d0e0612f428886fd04720e1c25b827b0dea0d040f984430dfe0ad423184a70f4a203c1e887b683e702f437885110dfa14343818239070e12dc13d86f50ce21aac01d86ab0dea0d6c38184bd0cae112c0f983a5076e0dc41b9868f01560b444fb86f30def0c0c182841709ae129213dc4bd0de208e432b86f710ca110435586ff081a118c2538a5b0bfa18043d8861f04f520d605e86f10a221bf42868703097a08e433888350d5626f443286f514bf0d0443d49bd8ce202f437882390a221bf41d7850d0e0612f426e88350d5619042ee863f0c0218e43c581d7137a1bfc206887510aa203c20e82d30dea0ce415d838d088e0bd24dec44302e612dc0c5838d0262214c37a48358a221bf42868703097a26f425b838d1069152610b8549043915ae2b58a1a817b02f43388a5f0dfa043c534838d070e1bd437d8341075e1f44535c7bd09c129a608784b7120a08ec36c86ab03e2051414f88310b3a123c2c2821494bf02f4285838b0e0612dc48284bd0ffa08ec36c863f0d5618040a288c713b902f633884ab017a1c0c28586fd021e29ac37f8a690d5607c414f859d0b421f842ee840d08f6279c41384650766297a534c6ff088e1bd415a840d14d21bec3d2835b07a2295c2f887e10f22107427082bb074a0dc2534c34110aa1f442fb8604817b12f405e826b12ee1aac22186ff13370fe4478497783e212b65318296817b12b414884e30a2629a425e80bd056a110c21a86ab14de08ba05ec4ab095a12f405e822f0406128c10583810db20f444ee86ab08861bfc23184a709d60fe640287fc817b19c425584ad09c612f4148851314d21bd44bb86fb0f4a0d6c1fc83f706e20dcc04380270de605bc0ba86ab0dfe00ec0f88463094e02f4297899a92ef25dc35584430dfe29c63fe855310a925de25e897694df080c10589dd0db129ae22084430dea1aac1a081f114d621ea536c4d90f7a0fb2535c48b097a1c0c28686f103e2120430e87e10f22107c48884e1028a1b141db86d904c21a3a43ac4a708c621d2534c8f3088e1bfc40386aa9093043c4244a67938e04c420f8a658aa61382531c59d10db1e443fe4807872a10340f888070c02107c0a286d9046a21b4285870314c3118c4f748078b3e18fc30f847b0902117423183390e06142c27084db074a12ec204850301ea201a52fc6570dee1074488841f0d8a04c400c81450db2271c04382610d1e04241db84e10c8a16942ac89ff053529761d784e094b7244420f86c5028a096c36c4a59881a278a52bc34107e514f629e8a558a6a013a529c37d0875293e2628a4e85c70b8c214878b0b6929461ad8370949f131c3e642bf91da151c15f82e2949b105425248dd868e2372525c1451051292622184b2948f140428183d104d60fcc3e0829c948b111c425447f868211fa521c39310e1290608781f1147f0d0401d8481147b189c51dc52f017d28e63048428946f079c4754a358722280a519c2c101cd28c60a5821c945f181c2b688ea81cf0274073495d820225741b34a2d892e160a515c391096928a628687c6944f0f44505490987620d040848908944b08f43e34a2384461f1a510c0270571287e09889c6943b05740aa86f292130fd448484808b7316e42fa4a1b83e223aa50cc38706e91e1e3c3829e942f08cc1134a1581fe0a6244bc447112d284e2ee85a0942307ac14d8a0f8f26136a506c2610d8d282e1c387a49413142c43f4a0781321ffc14f80110e0d281600c883c940708e425a4a01847621fa401c5850ef213ca073c14501ce124c2488803043127fe06e80df01de014429b853e93fb1dfc41749fb847a21fa073c14501cd25764ae85da8cef009c16846358c6a0c8c33b49f9812a085a4fbc211056527d61f187a493e7097434749f18f6a11e24dec50d0a221c0c37e84bd075e26f441ac8350de926f625e84410dfe103426c86390c7e19043c586010bba26f420f49ef8ffa27b63dc847a933b051441785890b0a1dd42ee859d0c7e26724f5c23510fd266e313864d08fe13ac19c899a93d3) (q (ReplayFast.packedGroup 6 0x3e0a281f10e3a197414b859d0b3e16142b48215043a18f453b820704121f54007851b08ce254a5aac4410e6d224e449843e969f0cd419b8b4e96a709c414c4b5194161d125a4c30706120cd417f8337098612f45a48784969f0a142834b4d9036107a2ccc15d0b312d2e0f1813d03612d263c48754968f0ccc19a8a0a968b1dfc3bd4b438476062a5a0c1451036292a3f1c7e315f92cfe1c584b685130a240304b3d875e279a468c44111a12cee37586ef16272c4c4144b39828a1baa59bc147058e109259ac5890eea1df431f88328f6712f43d98972839307240e08180910b02741d784d90c8a18fc2c685d511092cce31f84930c02107a598c3a50c052cbe11c89f091871e2c3d88875126e0b4c4614b2d813a1a1249cc93912352cae3608ac50d792ca61e48400964f07c43544b2583e21aea591c02905652a8e55182169643025408087fe963f08fc5244b1d8daa142c36b4b1b8cce142c3304b198e2e142c3884b178d02142c3434a8d8dde2a343744b158b0a1e4440982168f970c143e5409f813e1922589c4630fc50d0e1608342962305243244b0f840a24fa2bdc1410af513ae27781cb09d52c2e58589b6961b16345434b0b828a123c10a87750b3e2122584c79109b5073e117812f039e0a3a55ac957061a0c2c26b4a358a2228d2534c1430266147a2adc55b0225257642b88528747034c1d147e5812e25721a1c1410fc900e601c834293430ab44d049f9888627e24edc1f514d10abe15789da8f9f25843e74aa192aa2a8247cc32d11f126f619789bc91bb0ca446e48ed865a23b23eec2370fb9268619689a09443127c51045a9855616a234ac6530d2927e611d8ab4803b08dc00e49d1898227424dac20513f1132e26589b4919707fc465481784762ac2263c23b102d0e9e26383a68a8f00c42a346c9882a1b22467c6cd119d1e1637c87848e5f1d443974985852e0a7c13681110a4516ce1aa83570a4a16cc2e282d5130925761dd895c960f0574113434386860434174854f8a9e02fa582c5d909c12c0e1e083c7000d2b661ad875a808301043154369813a0b041b449f185022b62278c9f109e1232e0ad88ca95b3083c11747dd84021f723f5c1910316054c31547dd82e611143f587dc93430f4c4d047eb894205cc2228ad8857f076c23d41fb868212f426c8a6d0c7e190432183d70b6e17742fb847907ea1184233810d057d00763f5817103f62c0c00e818a835306a40dc4b0380ba011c3f54289841e05c4144822e94430dc4510837296030e1c3734aff845e128c1c04afd829620a2426c7a906b60e1c22182b50cef282c1f38303073a21e433b83708ba7040c1d885d3012e2132402c80512052bee18282d095f305740044ab5956a12da57bc34302220fd257ac3870cfd2bce25e84ea95a7095c5694af1829621cc4144aef8906136a4e7c3a5139d2bb6057862c947328e423c4aeb8f8e19fa574cae90946089a574c15502ba0ada535c3b7021229aa569cad309b52b9e1ad8ae586ea0dcc15d83a514ca1072571c37506e60c8c1684ae186822b7a3e8c10f0fa22a242f848438916210a56fc103076e29ae53583f495bb05c4146822e95b727844144191831600740c845e18422178256cc22f0322011445646ab894e118c355847b04d6186c117878b02c6235a56bc3af08f61ee63dc84d88d5712f43554ad582aa05743164ad3898602f253ac447072a29d2568c55913fd2b3e13086ce959b025c1dd88828f1b111c3c64acb876e19a2564c70f03d61b3a563c71303d61b4a562ca8b10512b0e108862295830b6417b4abf87ae13ba55dc4bd15752af625388d8927b111c49e4abb89b215462538aba8a030cdc19a85008173154405c4abb88c6247e31c878b11ad0abe15782ab06d510d621a82b4831f247c10e4079831601e40c74ab98146025433f44fb949205cc27d4ab7876e1efa559c4bd1131205e22184b7156a2924559881702e6294e52984fb8942105411784fb08e92ad60b9837d0f6d2ace22184b706fa05cc22188af0f6e10ec24c84a1082e08bc4ab81d500820182399c5850f22204c10a469b8d361cca558c443096d2a4e2228a92955f0da4556c49108392aae0b1818895530d041f649a5881e2692380c0bd0e01223e44787fc88970eb42254aa782962a9610a8aa3891e136a2d4c5170b520b22550c1bf07ea0fbc03a80f30a452a7e2b18522953b0f8c1c04a9b838206f42154a998276053c324851b011f023c10b44218926108254bc13b0a3d2a560a2842495270b6421e406f80de01c42404a918b1a2a1243cc35b10f128062858a00951f110c22382b4951b142c2584a8b8aa61ff2544c7910ef20ebc3fc8888950701740234a7d8b1a04ec10a4a758482144425c4433847a10ca520c10f12570ebc1f74915815a1f12477c92b09d91fd6046809b0a351e3e1d587cc8de7120447782ea8d8b021c05b46ab91e2118c495456b8f22159a225c4c109b910ce28684b4817b02f42b586d9046a12d448a86f30ad61b6405e82350f1e082c16e844b14821bc42198a410de21bcc355856b0db229d437e8341139a096c3624433897612f438182850fea10cc1174a75948222043784a418ce21bcc355856b0db202f411a84b514821bf453a83910c0e191437d84db0582122c20e47c986820edc3fb46f583ce1fda379c56b0db2) (ReplayFast.packedGroup 6 0x245e24284890f4f2bbc5728645010e1e9a46dc14b028a1a9a318c23b0c61235e46b88da92030074243848316320f9c38748db94f61ae246bc483136d18c6450850d0906122431888b593ba1ab2318c8a10a16120c24484050d6a1abc32986bb10622bbc0fa81eb03c218e432286a70b1e16942c68217042a026404a863102762a1407488af84b21c02456c0f314ad22ae1e887be914308ec415489989062262144ca5b12a1003e00782888fbb003c3ee488d801e2c0a08ac00f0229001600780049103003c45a4007801e001a435c00f1159215e00788aa80c3003c0304771801e1dc2415c01d080a1b0240eca7b0eb91d462438483075e1402166c043059a2b02386c145083d157e15d8378803b007420286bf094e1d942af84150e7e121c244870d003a157c244875b15b20e0c3a887db810e02543e286a28f6f18fc3fe455f803a1d842af87010f6e1c543fe86450b1a1e6404a86a304be1b54244879e8f6f043c5318b528abf00742538765080a1afc0b9855f0ec2083c4f8822f0e2a09ac33eca6312e9157e00e8761003a101435f82370e2a043c2af83a514f62b643ad87b7010e0ddc15d84850fda1ff220ac173088a0e2416c83df0876105420b872f0cfa18aa3eac01f040206223dbc01d080a1afc11b87150f4b043c3cec4890f0108ae1b8802706e508060078200803b08ac253801d070e0e2c3ac86b70ebd0076115838b0f3a110c11d822b09c629241c689f902e6144c00e8a528f3b08ac202848709061aec1c386b907cf027419ac3af110508ae253833504561d6420286bd0476121c242886507ce1cf23c4c23909710cd6202833508aa08ac40b87558d721acc24384890e1b19741b44335880a205c11586b9090e121419a874507cf0da4160888c873b1df420e433589c612c419a84b684571d54253840506b6138c11582dd0e1a1af415a823b14161f1c1ce83f707cd1c363aa83a5080a120c24488170f120f2438686888f13205c27184a7080a08ac3aa83a5080a129c35a86af0ca607ec35d4781923a162c10b475590f2021c2448751842e1d362ec87fc866b08e4289422b8e9a1d1419a87a9066608ac359474d8d7a1cf43a4c23b14dd0cd63a287a906660cd43594745888611043594335866a0b644804737890a120c0a286e5010e107c38ecb3110f11c3604a879c8df3058c2c4852b03051b962428489028a1e0410c46cd847212da35bc09d075e228234dc48512211156220838b096e08ae115800f07160b641ef8441087a10ec22a84170572001433ec2cd06960bd232ec5db0b1a23822e3c8571435169e01389f6886f051421b459990f21d622afc4830f7e13742738796886f043c0f884890fb60a7a202c4830912277219bc5a70b8d0cd620b849f05b20e143d283e7073a2882199c23b096d0cc62b1891a864f07d44ca42a588c2170a0c9c11102a307d414f4107868e041a02fc08b01321492007c751001e10143a6400f80be1b94198870d001e05443aa400f881a0cc4007865d064e12f43fe84a708c62b14530863913be052c3c587b100ea2a6c49b88f101e615fa02fc05f066605542cc405f86660cc4386824f0df2130c02f8443088e1d3439b81930eaa118c4ef834111021d220c9c3310e1a05462868b4e80bf082c198870d0666090425984b700be089c152819300360e3402340018002157c0a84333801e1ada198cb4909b618fc300800f0d6e0cc4119869b0e9a103420e8751168e1d1416088650e6d0cc636687510dca10dc37c84c309b619142d28333066a0cdc33e87490a16141c198826b105519f637284370df2130c26d86390b1e081432285a501d219042ee858d15b604ec0a7871d0cba0c9c413867d1226195e0f08a84866710dc37c875504e20cca21bc4370cae09ac10787550d361d342538463001e1adc3fe86390ea21e2c11d872b90d6235a366c74d0d3710143a84657886e0cca202c00f0d6e05cc22188ae86671d5425e800f0d6e0ccc19b87fd0c721ec4478874d02e61edc3a8433186620cd4203840507220e9433e87e90e8918961de84e0813f027c10e4309953e05aa007c00f0ea10c1e53486490126085a007c00f0dca0bfe0a282e1966a2a945998214801f0b843a686250e1a07c4007865d064e0c1c18482ff081a29843aa850b0e9210dc37c84c313c62b6c26d887b0d9a04c40a386450c820d1c19f82610b4a15642ee869b08f60edc08484650536195c4ff4437866a0cdc3c442e18c4a1c34183830905fe0b84366826104aa1a6c37c84c309b619142d287ad0cf90b860a086250e1a07c419983371692136c4f189cd0c8a18fc205856d0c0210fc21b842502c611040c082e10e6d189612d820b001e14343aa84bd0a221d2411e8333066e1b340f386ab13c627343a6840b06822d5421b400f8faa1d24395870d03e2003c3728333066a0cdc50587450fa60e3439b867d0076236c087826b0c4a141c3aa84e914ae08d440e47d5801e27ac372472b8cfa280c1c682ff060e0c2400786e504ba1a6c3ea874906660cd439b872b16a1207648b85fa8fab003c4fd86e48a030b044d8400f801e1c345018333066a282c3a2867d071a28cc39b400f866a0cdc00787550a0e140413584bb0c7b283c4b9400f801e01c6231801383e227ba007c1f10e3a197419384bd103a24844ee887b001e004c32480711235)))) (q (q (ReplayFast.packedGroup 6 0x12f41d784dd0c8a16940ee858d0a460c1c04147978f2e185a011c02305a123260f184ac916b12f44c689bc873b175c245839c91672b8c01483748f3b0eec3ce86450c2d22b6247848b1699226612a815f02ae2ad2445c1f114bd22060f886aa8fb707c42cd479d8b4a16343ed808f8f3a082404747db83ba1f0c14c87db053d21360f785229057054c44081889013055457c47ef82aa0574391462f810e089a207c2b70c5d092e036855a833f163c24b82490496103c136899f033d1f6e0f7891a8f8703e408285228f3b29a404f476d84ea285204fc09f04291d4607f83ee810712f41d784dd0c8a163431c87b1042a08740418207014a146c28f853f12360f5c451473782aa0574315470d844e057457146c9846a2252273c10f09060ebc3ca84e70f7d1ade05789568c6304ec28d45d1839620b22e7c4cd099e001a255c471051a1422184c02f06110b361d787fa803b00741668684880b133445942cd859a12ac202445585e20ad2202c01d080a08e411487ef1405101600e82390f8e280c1c5838d0d0219fc33c83af08aa175c3be889f116e1012255c2cd003a1434114801d059a08e428885cf070e12aa2e7c5cf059912ae340867f11ea12aa2e7c50d047212dc221801d0d0e19ac545870c8b6304243e18898859b007416686848913232c0ff88090c550b5e0368184859b0b3416b823b09121f1c00e867f0b62111c33c8a090ea21a022d8c7c7003a19fc25c838b071a1a04255c7510cf11226271801d090a122458b85b1088e12ac33c8aef0ea2191433f858d06b6085c0438ae48b63007411d87a90cfe1d4443286788b03128457744ff93da136a23fc1f108fd1156243876c859b007416684550d0912a6221838b0665128616087ec88ab00742638228859b00741668684880b121447f438584e21c0216bc01d080a19aa166c2cd003a1214244866b0452115433c88b7042a1cdc33f858905822462166c01d0452144c34388df0cf219cc340866b091207c445b82150b121dd42ee859f08fe13944b942298d0e129c34141f7869a1cba00ec229091200743ad81f711c100761b0801d045212243ed821703ef1dd431f8aee803b007411487610d6e1d6a00ec229003a17443b282290906122456d8aef0296191436a858d042e025401cc25f0d4500762e8863104521d841148427052220ac0bc801d0906122416684a90b9e1cfc2c085b105ae0d0443d8aef13be00e432281c10b1a1e7c0fb42cd82e60d6c1c282d9088a2a4c1c0843b0d920f9427f84a1082e255c16680048ba308a42e887650e2a1d8408786650e5a1d3c241879d010e0264045884d0e7e0d0445683b307522b6c09d888b13bd22b624188a18f7a216a426c35b090a0e1457247a594fa19122e8c2290e2a1d8411484270cca1cb400e84890ba21e9404c808b0a4a04ec41a4847800a001c0044839800e0aca386c4850e1920d659a8214905708a420286be8fb71d6c56c83830fb51e9e268820f09491d5651d86448cbb08443154631845200743b443e787162a72114c01d04520f9c25a86310eaa1974423887f0fde1c423aac65d0c6208a41f384b50f8e1d543d387ef850a29e424e84cd045e0dec28381d308e51e9e35b870e8eab007435b875c8e3b1d0422386c08dcb21543f783688cbb08a41f384b30886110437284050ea918c611483e7096a1c741c386310716121c24487570cba1e9a318c38d0c611e9e1b487568e3b08a41f384b310561c7422386e5106a043c241834114f61d0c390865f0f4e1d6241ac8390e7120ae11483e70966110c38ec8d70dcb08a41f387c6886f1b9458c43e7886e08a400e83e70a1a20ac58c89010a1a120c537871d056a1c241a0838706b6282c1e884fd0bc2188c53683a5045520ae00e84830912247441a882b0fad20d621b8229123a120c0878a7b0e861c8432f88350eb2219439c83410f4d20d60878483088605cc57788310c8a075c41a8a3a8f4f2b6c43d8aef029e04ec0fa81e10c8a190c2d2858d0bee0a644568a8487cf10dc114801d090e120c3d387170a221b9442683e70eb92136537884c8f4f007424184890f4e1d74415c82311c11e9e14884850912144c1c887a68e3b0e1c40b46e58a2214343b144378906122421b882b0a16277435d443794f620ac28686e50906122438e84ab116a120c08788d7086e1acc1a0891715de277c24d86450c8611742d285f70532228452b471d90561434114871d04521ea446b48a184d6232238ec7a90e1d1b96114801d0e3a2c6c37288a10a1a142c58c86bb12a31d1c392899c91432c6c39887530d821d8c288899d0e2d1b9600e87d7143a1104372850b0e6e1aea38ec48709060f9c45084ab08821b94286871d12a21ab238ec48509121e9c46b46e5803a120c360875d0ece1b9452580870e392286114801d143a1d744e088d70e1d08a611d823904522474243848911421ab435c88e10b1614b41b486b3072a20e435d48a19142027437248a1847208a448e870f07162c2c3ab485183d6244a318c38b0e7508a648e8485091208e4114870f0d5a23842c4877d0e1908a631884b1123a228424384830912101435c88e10b161dd4296863f06d21acc41c86bb07c608a417883ff074a137241cc48911c2162c41c885084530f8c1c0849b045125462448b410e2524761c3891c8f4f0d6c3d3491d86b6) (ReplayFast.packedGroup 6 0x81c470474d813a0eac460809d07561374322863f0b1a17544708811026700643244071897a166c11a80710cc61d2c39486eb0d060274099874d0f6625cc41784610b3a050c3c8898d0ffd04ce0f8827304ea04ca401c037007621a23dac9490f6a2582395c2610d4d166e4b1859b0d7a1cac4f042c38fd20ee404e88030586267a4f0c6a90d7a118c25e86b50d5e194c2718b2b13de1ff40a7813b03ea078431c86450f62163454088f08e57118c25e820b09b618e43c587b111e209ac395459b92c6166c331874b0e5212f43c98881133a1baa4cfc79114b61ffa440c6a104ae098405e86d304e223223c7c1010f1d166e0f8859b017a083c44047938f5a1e4c314496392c619aa4c4c1f103ba25cc14f82750ab5258e038868286630cc40b448f991021a0a44ac01b031120960b880608f5f17843154797844e021c050c2c109b618fc2ea8601155d024635982c10cfa136c098863f138e17543008087155d00061608629077618fc33e85d50c021074248841106d6028404880010a3e1f0c508476d955a0daa3a8c1eb08f519f616089e108490ab615682b10851155e1d584dc88d3050458943d38e6e1afa19dc141135625b40c081b1034200b44cf42bd95ae19c20dac1b502b205540ae85ea836b1a9c0af876c81a3298c271829106c2020c06886e90d020af40da876b0da10af613886fd04ae1a7c48584bd04f70eec04b827a836b09540da82710df90abe14b859d0f222b4a14ac10b0a7d06d6130879682fb283c4124111811a0a52068c29109c60d8404180d10dda0344271829106c2020c0da866f022208ec0be86a8836b0344271829106c2020c3378a3b09c60a441b0808301a209c436c820f04d608bc088866f02fa1aa40b986eb02c6043c20683af097a185c3df863909d21eba0ccc8e30d4503460cc80d1022208d411986bf02fb043c1d786170c8a1694297817d12250666342823501a30444098819901a106be12c86a2833312f40cc40d18d0a12f4088813101a206663ca82710e020834113808713f503461d781110262138c148864f0cea185c31c863f0c8618bc3d885d50bee19e457b89c7010e24cc06880bd04e2228c1d786170c721ec425e827107a6190c2fb8af70c7e17541b682bd0cf903461d786170c8617dc3a8863f0baa19142ac85a50cf6193c0988245041a089c043825504ae2224336866906ae042435880d101be155c0d7854304e60a6a088c3af097a138c148836114fa020c54e811104e21c040cc8aa5047e095c26e86690c86042443285f710b619e20ccc4e305220d8453e8111075e12f40418a9d021e08d456083f5033201d4157419994820ebc08783f512aa09d413984bd08d21374322863f0b4a14bc2be85d51226258c4c481e3123614fc299884f017e025c04d87f5007e0cec47c896f033206d2234c10f04e21c041d7846904aa1a9c432885b0d951db60ab85f88c5f0e3444a446983e229e2157c4dd0f26244a088c3af097a138c148836114fa020c54e8a3b0c9e2a9433d823f09ba18e4322863f0c8621943d885a50baa17dc33c84ed02220a5c3b6845d0382082c4fc868308d22b5431782ae860f026c1834aa594fa020c54e866b075e2a9413880bd0c2e19142d282570cd2042414f81e315af09543364aa5875e020c53e8a9d11fe19a413086170cda1e442ce8824953b0ebc54e826b04e202f41078aa5047608bc0b1817315761baa560c3af097a1ef2552c66f164e29e254ec4bd0f2a19ba53ec0830dda29f454c8685075e185c32285a510a12a6613886d504aa1c0253eca3b0d0927ee54489fa94f30ebc25e84d915ae190c27485f7148128ee25e879493ff006c059499b84161cdc11345d38682174a4b7c00d0a7914c629880c092b70ac415584228f831f0414c49518b3a0a5a041c0830ce61c4453d870e924b071c215491f8e2623d438448df8b1a20ba46bc71311be1c2233ec4ed147613ba05cc0b915650d663248359092d020e04189ff0cfe1d5c33e8271017a083c13584bd0a2626dc35c823b045e227c0b1891f0eb11e5e34f890b0f1f0eec3cb4307806a0302041c9ff010602f4264827114f22494466895b021603ec2c187750e8e1c9433087b10c7e1fec4a2898d0756235a041c9ff12a209ac13a8273060e020c289820f0f1e08ec44f822f0ebe058c48fc463123e1ff23c7c6610e4a1d1c35d8b2502671e3c09981430ffa19142d2858d132e2a123ffc585162a085c1d5896e8f1f12f404e882f0ffe1dd4085863f0c2e263452d878e860f27fc4a8826b04ea09cc53d80838a2619ec33a864f0d020ebc10786170c8a16944cd866b03260c1c041499b8476227c117868302c62aea183c143060d25464ff8a7912b629e428989510d7612f444f899b0ebd2546330895094f31a0425e83af0c2e18e432287b10b4a13b4478897308ba1a0c4fc866a94ef16ac1644a5f82962c82529c8e1162220ba4adc10f013a256a527c44302e62d0a51dc3d713792876223833293ff1d6c3b08a7b0d0927ee2a5884e93d729a4324821486370c6c21249b1960a1e7a426c5a50b1a0a7c047884c813f14fc2918a99013d04de09b851a8e370d0438d491d90ca1b8248cc8650d2d1d461eb87508223044414e807507e906360ad818c922f192409b8214920313642a98a9491ff04241db879691af26f452784ec860f)) (q (ReplayFast.packedGroup 6 0xe244494013807602fc19385630a8d003e271829101360074253800f0dda1bac00986a9113e12a428940918a020ee40364013813607c4250800f0136007411484830f261a3400980d100f30964361400f8136129c24384850906138c148820b01221d9431486bf02e608cc1178737001e0a3c0ea8a930b021cfa007c23302e6003c03c84450e7e14041dd81108c53026c0f8862909431c0413882970b3a1e44577413584aa1b52048c09b0906138c1488235026a12842d988f50121128609a82350416026c25384830d7a21942c3873c826b026c11a848304521284314870104e21e4c47a81350d2e098406886ca826b08a411a803b026918a612b82290136120c009879301a2139612a868a8027026c2728012894308a404d84a709061e4c44042298c521e5c00e866f0d0a08d42718229090a120c380827109420344130866c8c531e5c00e866f0d0a08d42718229090a120c12b84a08b6712a42898b1e894319a42508628845308a434288f50cf115161aa854489f70b143b644f3847613ea234c1e708d10b5e01682d6864b121c2d9421f843e22620e7c211039d0b5e032896e80470c9401140938126082410b4105820a0a7a04dc2d701361e5c3fe8001097a18e432287b10b4a228c276829901da119c0a843d983f2018216bc27504e6026c00086850ffa05463a786650e5a191431f85a50b1a1754470882f02a200642794151840e054214ec10b03ea0a7204dc79701361e3c06880010dda1b54106c2610d45026e04d827104d605e400086ed0e020834119885f024a1d92088c2570d4503460f584ac8137000406886be807f026c01f80be81a31e5c38381f1097a000406883e90e5a19943a782d702220f6216bc74f05ad092e016824a8f2f0004342470788c627bc0f881248de70f0c1d14647872a21c223bc23f0cdd0cc632388cc80db0b04557841d011a026c4d24001800201b214ac0fb052901b623b8331097a01b406887fd0c7219143d885a50b1a252438384ed11460a6423380ed0de51c1e13982750de712a433187290dd620bc470814f027605463248a850a8e0542198c33100d911de036823b00da0cc403680d10e0e1a0a198c179024b118c25e87fd158a29844ef863903ea0784194878b0f622364276802f024a0cc2066c56302d10006000806d01a2033437980bd04e21324036823f01a21e3c26d86390c8a18fc3d885a50b6e13b414b829908ee1e5c3ce87b30f6b0e5450e47b384c21a5a3cec2c1014202d4175479785222b1c383c38b15611bce38380bc8b372c2432540cd819a166c22389ca8b37083411f84bd0b0e12a439e40cd84aa08fc43286f2800301b4068859b017a1c1c13884c900da08fc109817901a20fa432786750cf6136c3418639019a23cc3d88679128a0002383c9410c961e44326c4c909b5166e11f82550b3623cc336864d0d051bce53886cb0c9b07ac530459b8cf229c425486828b0f1e5c098867c8acb1f6c4d384b08ab7274c2c38928826b07c409a427b820209ea2a3c0fb13010c9e4be8978826b01c42cf829680e315342b4890e80db01c403681350a8e1aa419386b50d5e194c25e87fd0c7219143d885a50b1a13b414c88e1105e119c07d810b040e053c542432784ea09cc3fe86450b4a1634470882f040e08240a783270d29151e06884bd046a23cc0484135897a07c43da81348a3b25cc2ce8585028a20ba0a1c6450c7e19042b685d50bba06140a1848087b323bc14e846701f6042c1ec8557116904460f885a10bba12042ce87e112da2cdc2cf8569097a23bc23383d909b20eac4c6846101a20fa408885c50b7a15942e4897b06910f660f880d107d2191431f86410b4a15b42ea86010bba0a744b6848101f6042c0a1830903090ac615582b1083904d61ec8976822312f40f888ef08ce118401d82c10a3a1bcc09a833d068a151c26c83ab0b7e1f3428f80fb0221151e322863f0b4a16dc14e82e701f6151a28ec95d14350f6603683d900e11146322863f0c8215b42ea86010bba25fc0c2896d090200dc401853f07720b143fa851b06ae0daa1ecc0d107d2109c16bc1f1097a136c32285a5053e265c31f86010baa15b413a827312da21ec0a18185005e24e20a1c02d016a257c401406d8cf601b433540cd897a18e432287b10b4a13b445182970532119c07681f50ab501b64bb864f04ea09cc0f884bd00e203441f483d90cea1e7403683b913ce156c039887a80db19d42138143014a024c03683ab05ae16143c88a5b13d616fa036c0d107d211443ce827504e207c425e84dd0c7219143c885a50ada0b5c009829f06aa13a4036839b12fa147406641438cea12f4213859b07560b5c2c2899f0286087216bc0d107d2114413981f10b3a159c16b8013053e118403685bd12fa254a2cdc4dd0c8a163445b821c85af16742b382d7053d11463ce84bd131216743c884dd14b60eac53943d987b208d433743d984e209ac25e866f017a083c117816304ae07c433486290c8a15b40bf8141057906760858997006e1c1a038c59b01a20fa425e80710ca61abc35a86bd08c608d4354866b013a0f64478864d0c9616942c68791162a0a5c14c88cd131a0eac0f080fb03390f6625e827304ea29840fa891b0a4e17b43a687fd0c721ec41ec8936833b07d429f856f03d6276c2de86390c8a104c228858d033a) (q (ReplayFast.packedGroup 6 0x12f44db408380021ed40414229840a12f400e84db0c72163c3d882431069020e04181dd83aa00741098291097a0774380826304e208140d582290d6a194c53184db129e0a5c14e863903c214fc2c787b1106a15bc121c82109da04ec22741dd84521ad432986af04e61a2412c86a701a3090c068408389ce00043da84bd09b618fc30086450ada15f42d286550dc607543548b270f5a265c0ee8a61052e1a344b6827104ea020c250833b0d85139e2b584e70e0200041ca8897099209c4292863d0e561a22292c4c90a4a07522b5c4e70e0209c406844e780020e5412b84e709ca07ac53086a108822412273c25503aa0004080856b09ce1ed4353456b83d6298c14f454989921496507892880f3139403c868c89cb095c27244ad899203141eb881f04910c1e0f58a5e831f02bc315408d907e0c1c04685248307003c3ad409b87560d5444140018306000404d87610e9e199439681d5031e1c0413885490eb612b447f86ed0d46156e11980ad1335152625e879503a90fe6056842c831f0754000809b0ec2043c25e818f03e7283c14c418f83060754000809b0ec2043c3a786650e5a09ac0c786ed04861b540f981ae831f083c11987af02ba063c3ad80af044d060e000809b0ec21cfc0ea86bf0076043c3aa87fc813700040ea872d0cca1d3c04d8701030612b4376800f0eb6138c14883f8895b09c45318b53129e0a5c085858103c21ff40a7813b152219121fcc23306b60e0c4cd8915015e09943d7862b02de0a3c541882a8307026c38080010d7e060c376881903df081441a41838002026c380827103aa232436a873f0076060c3ad8549053216742cf87910a9a185c1d2835b07061b141b941838002026c380827103aa232436a873f0ab6083204dc18300021d3c332872d03aa138c0f786ed07f2184c351856b0eca026c3ad8383095a16cc36a44ad8ffa052c256864503b218a42d289828137007404d43f98002060c0f786ed0e9e199439681d504861b540d7827303a90fce0a5888e84e7040404a80bb10da152a121c27304ea1ff40a586450c5216942c6829f150e151a0f7c001097a07540f7800f0eb62b641c1891504aa1a8c36a8101142107be119820f000209ac3d7818f0eb62b641c180af0e19063e25e81d504f604420c1c1d500021afc0c188c90daa171c3768819031e06ba0c1c20f00021cfc0ea86bf00761d3c332872d052209ac13985c704861bb440c822f07e6058c0f781831236159c2c283f88b8f000435f81d509ce04422a4c1010419002605780088853104c21443f9950e29a40458548839f058c55e408384e222ba000c001070e12f40e781d509c608a42e383f901060ad440b86bb141e25d21fcc1cf0b0200040e785c704520e1c25e801d03aa138c1fc84ef07a2282c15a881711b616cc30986888b8f08a42e381d48c531ff40f48645161a148a0f9c09503e62aca2e3c3870c520e1c2c0813b029e171a33bc6bb0ebe08ec42f46298d66205c092873c8c2704042fcca630531171e1398275097a007409287fd0c72191431f87b10b1a18044a482b10b722a1433188170ca516e60fa834510f516063fe8435966620d21f9c787030e151c2b38585150d0e16194832b0709063e0808095031d0e161f985b905d1087e1b8822b0565073e1c2800103aa138c1488387024a073c2c086eb102e1aa20e7c35b070e12f427182910b8e12a4354843504d6073c48a8a1102021a220e7c23504161a9c10f80af0bf206d420b817504aa073a21ac2350f8e0e1c482820b06b608bc0ba84350bf2282c1fb822a8b8f0d6c1c386bd056a1bac11d8a0b04161f1c1e8870d07ee02bc52887fd0c260aec31c863f0bc21ec4300826b083a121445144d3815a2ba448a442d95d21c321c2c3850dc200040ea84e305220e1c1ad8581122a139c34b438583aa134c25e800109c60e1c27383850d1a1bac21681410d8616cc44586e88b670d6c1e48a5104560acc16889f704b21bda216c42d03a90e16000835b070e075427182910b0224540f8842d0ffa0504322868b0b4a09541c282968b030e1c36444e794c61eb2269c4a70e0d020e1c3835b0ced0006269801d000208a435c81250eb2007427182910952020a269c1d50b8e134c37386e909ce0002269c4d309c60a442c084a7001e16cc3ac45818b02134a2e3c4d30b02129c1c585c7001e1b9a2e3c23f1562003c3ac458180021b9c00084e3052216cc383875889a70754269800f0dce1ae425e81410d9e098434e855f941e1eb2269c4d3090a003c39c86b90b8e107a269c0010e721ae4216c42d143507560ea8684894309cc49c433d810e157a114c145094107560ea833d09a608a433544d389a619ba2b5c01d0e0d134e0bc88b7094312f44ee8493111d10b62b587fc867b19bc00e800115e907560ea82350d09087e10f822683ab0754007867f0d0a19ac1c38229824a205c3414125894e04920eac1d5001e19fc3428683097a138c14882290d921a041c9888b0cf108a60f884bd0416138c47983910cf227bc43d84db08ba11842338339067a0d1431c86450b1e16941148327844e0d6c45942298cf619d4327820b052202b405786690c5a05d420b822f087e0d6c135837f094a0a6c07a80f908021f341d2888d09a619c40e780c90262224412441d5884e082c47c4031806200bc21640bf85b2) (ReplayFast.packedGroup 6 0x1642092c59f0c7e09c208fc303060a0d2c23981bb03a2047c1378701049a035407180e10801047e18983030e9e199405f809d024a1a8c06a8101049a047c38081f510010496189874f0cca027400783cb080203d408f81f5053e20042ce870104fe161412c859114a61b5208fc09d001e148c41684c3119a20043a68775009318fc4ed402187c61d3c33280bf013a0b0c3f480a90b3a152c30e83a507761a8c0a18021023e11b4397835f07461c04261826d02a2012208fc6650e9e0b0c30e845d0eca059404e82c30a96050c3f483b9075602a400e800f023e20b409287cc804302fc04e81430fd20eac22e8303060a00840b2c1bf08f50086010815114b5050e07580ba824b12fc2098124823f1fa41dc83ab013a1254470858b0eea02ec296863f01f60a2205fc01304d61bb405f84bb0a160f8c5008507164e117427f40bf80261bb4135829c80f309ec0f5807881671bb453d876081371fa41dc809d013502a63f483b9013a042c0fa809b940e0a7c4cf859c8093296c04e87e901360ee405940218e5a19943a7872f06261f32009c26b001e06cc010849d0976004c381826d04de1da40078229046a08bc0b18048802706cc380826f04da008425d849d04d602a400980bf046a08bc0b1811f001e1aec35a8653021e0ebc3df84dd0c7e190c2ea85f71386216c2a186b30bce0ebc11a88f507ba1af4499840d010e299a05fc76112861afa009c3e9015206cc380826f04da008425d833b0e5a19943a786bf03e2004c26d816308a1004e0d9870104da09bc010833b0e5a19943a780a90d7e133c266872f0626090c25d87930d460f2c0f883e307d2136c32286410b4a14bc2ee829f01ea050c009845d09ea23ec23e40138eca07c43a78665017e004c39f414384da07c426d86450b4a0a7c2a38563052a1e4c1378143064205943fa819c8487159c2b487910b3e075452d8242867708d450440a9804209ac054849d04662b742f084bb0676113c4e3827b06a1113e0bc8809036a043c0f58b3c86a3021c4fd899086770a4428a876108ae043c1d788aa815328043a7826b004212741198add0bc205e40d9870104da13342678291140201843d786650e5e018c1e9800b0626089c04380a90332099408089a9077606ac5688644864319142b684ff10f6050c22f89670a3109c652d820d01671f344ed8994804306cc135870104da09bc010800f0ed21c0426180b304531d8c08783af09ba1efc32185f70ec60ebc11a87530cce0a44317874115ee149c2f683dd05822742059c00f04161da411a822f02c61c04261804987d2003c3a98b3f009207c40594049801e161c38e402183661c04137826d04d6012414e8021041608d41178163023f130c4a181f10e8e02ce26d86450b4a050c14f402180921c0414e8229035608d41058361052206d44e38261010e02cc485811f001600840d486bb0d6a1a2454487d1138a152c1a385308353000c4328add00c207fc03f835106420c140d4422980920a7438084c30522099411486bb0e56043c1d787bf03d613741e886410a12177447e4229846a082c2f0895704e205744e340498e02130c00786650e9e113c3518101012e26a41dd86450c8616942ac85f701be037402480c904521d8419d83f507ba01ac26a422984160fa411484d30f5a1afc0ac886104662b74030847303fe114c22c81b8889f1c042618291089e1d8408783af0f7e0f4428a8504889f1c04130844e833b067404d87cc889f130c114c6d507d2134c22e81eb09fd06ce13581b3065a1d3c1148747021e095c34c8097067508a600782290ea509c605489568367113c08084e5089e0a4c087810b01f60404007826b0a4a091413881b31059149626882570d4906ce0e181cb04d6139c4f681d514b608342e2853b036615dc30e847a836706cc0d88015009d06960d285028943072c23d444f84f6113c14f859d0f222cf426d84bb04d6003c25044e78e5a1c9414e873089a722e43b044a184ae1a9434f829d0d45113e0f5827b09c90e3e3688b1d101909ee13d848d0fc90cee54485f112550a76285880c84e713041d5854484e31994333866116362292114c50b114908361dc84e083ab13042ab4133826620ba09ac4bd129104961028a2d0f31044606880a5814a052410e40d1922e147a041c3ab133100060ea808300021d8408785f90106075439686650e9e049404180d10daa00043b0811111fe0832088c0831532034604181d500021d8408784bd02222842000c08303aa1cb4332874f00021bb406886d5026a184c35182590e020754041874f14c60a5c14c872d0cca03440f082950ade08a209ac08303aa1cb4332874f0002049637680d10daa09c438082590106075413986a28003020c00086d503aa049438082610a921a8a092c083026a000604187fd0c8a16940008183071e075408888c905321afc080823309a61a8a088c20b01061ff432285a503aa09ac138870102221afc43081250ec904460f1829f020204420c1c083030509d6115837104c70b2c41c4243932e1f320eecab3012a22fa041c00103ba111c27180830522144c42541dd83ba138c04182910a2600040ea824314860e4c16e82630e021f4c2b286a884c7138c13180d904ae01e43548b2702822cea131c4e30522144c3e986e9164e1bac34685b10e0d090e00787570d72))))) (q (q (q (ReplayFast.packedGroup 6 0xa440f5829f0b3a1e4427083a5076e1d841c183e307fe100c03e811c82670d044588a46824b002c5228739047e21fc09b875681f7279442840e380161a7434986510d321a2c07081eb10a21a342d0823f0bba29bc45486968137052c5a28afc80db026c005806d0d4e1b3c11d87a90d4e110c369840d151e08ec1c3835b0f8e282c57284fd015617842f5409b80da038c07d86a911b603ec35486530d5e1ad40f5809a81f7002c35c8257046a1c0405984c30d7607ac41840e380da03ec11d8a6f0266049407186e1026f2144509871a824b01b411d812501f504ce03680fb047602cc39287470cc207ac09986e90296026e59a809a826708ec092ca6f041602b457483870e1903ee036800b05222b24500875701c620c437384c304ae1c02036c6d50d7e138c07d86ed0296049403684bb09a204cc38041258296002c3ad872d0e9e19941d283c9079a0f1439987610e5e16742f8810f024a11344898299136213840f481d9105a03bc079848f0926125431c86450c7e0e6c1f8858d0c022a1c4d6842280db1afc36a80fb0dda038c36a80fb0dda052c03681ef0e0104ce411877a80db03ec376800b00d9026e0a58aa7150e19142d2857d053e0a5c0d881c30a8d01b614587610daa1d6c396874f01b20d6c1c183e309a601b404d845d023e1f8c07a8765080212ac23681f700c1049610284c309b620c431c864503d207642c785a50b1a03a43cc877b0a7e0264045813681c307ac42888310b3a123c26085850f22085c04c80e0823f279c14f859d0b421e442ee84db14b611f42608317077d03ee005855b0eb5038652d84db09c2123c1d980e081c721440f5859d10621614247879e81c316fc10b808b01a1034e1c189f4819b052c56d40b38a1628aa038c14f152d01b61f086f28017003c03680710ec6043c00582990b3a1e44007806d14ba1d8a038c06d001e002c03886ef0166147436040b380da003c3b4838b0e621d4c333833301660332038c06d001e1da41c587310ea6199c0058235120a02cc06686c103e225cc2ce859f0f2201c43a088f30ece1c7c26d84e109860eec272870280e300ec03840cd82f212a438e88550ecd030e19c8478817f0b044e8841d0916124426d8815012102ce00586070c02169431f80b28153038c14c406d84f601b2046c06110ae11c428140798296214a036c0bf00da01e453d809d0e4a1d1c330808d0b3a16143bc8791105e23841068495140a267a046ca7b0cc21d1c392800b05320a5c07d81e1019a151c3ba85d511c21254099883c80f3002c374810f075e279414c406d817e034c036807901a601b4005829901ea273c3f440798b3a161446680bd09a20a2c14e406d8a16002c04686eb01861aa44b9859d0ef21f843c881d5041a01e436e86550dc601b2046c6dd0caa1b8c1f480a90b3a167c2d087e10f2215342b485dd03aa083452d85bd0b8a172407086a9164e023420684e1083a12041b1896b0691023601d897d030a02340b3829481c31ed442a86e081531b7432a86e300160a6414b80fb164e02a43da863f0dc2180442a40d38dda1a8c332872d0e9e02741f4800f01a616742c28791105e23341068701133e1344145814904b20e3a069c72d00160a6414b876b01f6078436a80e10eea233445740bf817e034c08f833b0d3e242c1d789e8823f002c19d82570e02130c3ca817d1325042e2a782e681a702fc0698689047e002c48c833b0d3e242c1d787c110b5034e05f800b04ae1c0426187950676264c0f582ae817f002c35182570e02130c13086d503d618ea059c299052e03ec054c20d03aa276a04dc1eb0da901e632386e0807f0d541b34021828205fa009c3b101b9002e00780130042199c3a986ef0e62026c007802100261bbc3b487310ea6199c054800b133a1b02005c7e907721c0c107809d003a1cc43a9866704d608ec2f0885f045e1d9c0b1840d0c1e002c4cf860b0a9610ac0a185d08043008401f8a7b0e8e1c943308079013709b4137810a80f3008401f8a7b0fd20eec34f80130e02083c059807904b21b4203cc02114f619843928747015209ac00781eb013603ec41681cb038601e43f1867680f304f45a587bb105d00fe00980210dd20ebc087865500f2130c4a184dd0c8a190c2d2852f0bee244c0c98aa110b614cc01f884e80f31c0400980210dd20ebc087807913cd008605f801d04d6008424d84bb09a21c04136826f119a08142c18775128e18fc26e83a501a6038631f81d50cca1d3c09240d38a160f8c1c5884107ce141c1ff843108a90086135829d0041030e285889e81431b9424680a08043003c13583e909ce02fc332874f0042267435f402184d60fa4269845d07c61d3c332800f09ce05e4010873f071210543b280d3061e11bc22c811f018609bc380824d01c2035208fc0bf013a06fc1368701049a0384351810107760a7c071cb150b39038607080e3118a0182061c0bf0186042e4668775019b18fc0ea8124818702fc1f4800f0e0220b413f824d021607d42c8859501860a7c2d785df0b460b541ed82730199034e1f180210e7e0e2420a811f0eca05e422e874f0cca02fc00982910e5e11cc1cb83df037601740e981d1039a0b4c066826f0e02093406983a1023a09a420082f105e605b40c687f2819b007400781250eea183447088cd0926081c13f842f019a) (ReplayFast.packedGroup 6 0x92407884ee81df117c21440e5840a1e7a071c00101b71d74005868681af031c2d440d3844a1b6c0438131166a087205dc277048e071427640b7874a0aec05ac38714a100860f3802081531e2c3d88abd10ea23c449b816305a609ac1e88afe80db05bc41540558ee61bc2014c1410d59008e05680b5113a02b405a8879015a082c02a822700462c8c165820b00aa02b4113835b01a5008e056820b00aa089c014826104ae02d412e802305a20c0c06b80a902c201b41468771016d015611a868504ba1c5411986bf00aa095c3b089b90e0102d61ad826104ae0f341e283c904ba02b4380820b01c6133405a84a508320ae406d80e50d7e1b5405d876481cb271c0148a1881c70e9442388e50e5e001400388cf046a271c27081610c8229bc2ee871b0bd1036e1058233160d034e2e7812a8177130c52c40b78e2a0f4c34287610e021b5426189ae816b133452640a9815a082c119822701ca05740aa840e80db049c094822e80af082c118822e80ab0d6c1c18914809313440d2824c802b08ec3e340118092005438084c30ca61abc35a805500ae01b40d5838706b6136c322863f0b4a163429785590c02253c05486890202216414f826d03ea14fc04f85370d520cec48286bb15c20edc0da8745138e1af4043840d15b6037c05b841d00220c7402840a98986136c32285a5129e163432986af0d6a1cac35482050f3208540438099011604ec3e2851f0d7626140c98656802b0a2c26880490ca61abc35a805500da0a7435d810f04aa1aa412c8689012a0edc05484e113ce00543224049816a02ec02b805504761f1c3d48a8f141613f42f083d1070e0d6c38080b300da130c069890b00921efc1d283b704561842024c90b0d3e1c943a386610091034e11d87c70f522a3c50584fd0bc20e1c1ad8a6f0166087c1d28137010e22cc1ba8ae30046007c07281a9045a232c1ec81888177015402b806d04760a2c2f0820f10be02cc1c3835b0f4e288416d82590f95012607d8095009102d602a805700da08ec53780b3070e0d6c3e387a9151e282c1e884f709fa17840b6891d0dd218841a0822b14d60e943468a6d04b2130c380405780aa01b400586b900ae021c03486e715720264045805500161ae403680690dce1a7412c87010986015400586b9047601b45008757021e03ec135826d04de1784391815b016a01840ad87210cbe1d0c03181ff0a7e293c28d875902762b6a05ac10f047607e40b8818900661d5426d406982b2271a02bc06d00aa002c35c805714021d5c08780bb0a9616143c88aa280af002c37382550e02098434e8101001608fc19d88650eae1ce41db885b0be21e443fd405580aa0a4428a806d0d7e038c376800b0eb6015c07a81010d46096438084c30242021c05a83c901a60e0c1f182d306f22ca415d833905da136c39f863f0b6e0b9202bc05700da1afc07186ed01f60a64380859d0b0a1e445518095035d015e036800b0eb6015c07a8101021e0a4c351876104b21c04261838307c62ca419c887a80af01b435f805501c61bb414880db09a2133c26687010a2a1cbc25d800b0eb6015c04383830c6900560df80950b1a156410e82170fbe1ac4103801500d203bc54240db80aa0a4428a806d0d7e19943a7872d01c61bb408e809500921c0427180da80931e64137813710021dd41de83ad0091036e07186ed03560914332874f0e5a036c322809509b6123c3c040db812a16942c6852f0ab20a7c10e8217016e07840fa820704120044416851701de14d406e80db077a014208ec0e30dda002c351811d0132022c35183e904d61cb43a7866509a6096422e8701023e130c102826d04de07d4092411d84b20484380405580161d6c08e80548243130c02b405580da1afc02a80e30dda03ec38084d10516141412c83e30d461d8404a83b701510156005875b00aa047607a8101021e1a8c3b083c90706234a02ac0e30dda01543518095023a12ec26880570e010476135874f0cca138c4068761076e2c5409b859d03260a7c0f0882d09c203bc32285590d610156005875b01c61bb4396874f0cca015425d84d1099e1334380872f040a09b413783cd10761cfc02b8099011616e429f86311069015e411879880ab002c3ad826b01c61bb4396874f0cca0a442818505101a0f943b082590e02130c136826f023a021c04c808b00ae101422c845308de1d94030805503fe06e40988ada80af1c0410284c30e5a1d3c332872f079a015c0908063024b14fc28d87a509b5048609080d6823b1e6409b88010eea0ecc1d4804881f7130c0f940e380161d6c105823302b2098411386a3010e02bc080862b02de1784135882b0066256405b406d80da04740a8850b01c61a2435380fb0d75038e036811d02a20494263823b14de0ad4285838706b6282c27b84fd0bc205b407181670da205f657086ca82cf03ec0b3416d84161adc3864167860e1ba2071c0e30d3d054608e812500da1f1c11d82350d121a9c18386a8824b01b4005869d0d9e138c09287d701f70edc07d4125801601b408e86b9098e1d6434e86cf024a1b9c04a814b029308742c4877d1051047603686bf00161d6c1ad86a302021b54148811d03d6145414f83830b3a16143c884e1074a0524376809515450526119821f04ca0a2c2f041378ff617643cc411d80161d6c35181010daa)) (q (ReplayFast.packedGroup 6 0xbac37487fd0c8a163414c430585661c44180c25105c90bce17282b304be1c42159c2b30d010bc61058a168463082c1188226824b0c54164812506910b9617282ed8dd20bae004876085cf05d409742e58da20b6e0a582e085b30eec270421b8a52086a004c0090d01076e16084250c0a1804296863f0ff20daa05fcb2306e900260ed80bf00121d5c0058711059e097412d869f0da20eec0ac41db80121d5c005871103b60b3e26182c3849e1c020edc0090eae002c38881db04ba1a7a0edc0090eae002c388823d0776136431f82110baa18044ea873a817f1aec0ed80090eae002c388823d10ca1d8c3ab80bf0e75076e35d80090eae002c388823d08661434142837b117900261c3800905861d8c000871103b611a412d86d083b7000438884bd0cc21d1c12d8a610ffa2b6c36881ed03b618e409c878b0f622af4478893702d203cc54f42c3801210cc38882af0d7610341b087250e8e2414011890d0d3e242c16e81c983e21eb44f3859d0b3e0ef43f087910ad2107431b897f14ed002611a838705961aec00486d104aa264c12d80bd0e22130c2af400984160e1c16586bb096e079c0a081e90e7600ec25a87470012048c0c282c30ace18743258711086e0604393847b097a1ff44478163068a072431c8493090a2cbc184858f01f602f2004c387096e07a40048326859708fc13942c394360ad60c28566856700043b182af82f20042152c14110a50a765178852825b04b411741cf84ee073c117418d83f2063214cc9b50d0103e613780f905310a4e1498710852b1194492429380161a02047c58d109a023c3e1428d871a230c10840bf8cc21d1c3928a8b017d066e1eb894b07dd02ce31680058002183c315800b0e460014310830105660c2c11a802301660f3c05a400580161c8c31583870002183c0058723056e0ae418082b306160c341ba8005010e0e9409b87a70f09049e1d782c103361234046c491024d009e0468026851321c4013427b90c2009a13bc85f004d09ce558802684e3293c013426d880a009a134c745004d0996468802684c710e4013424d902e009a125c89f004d091e3ee802684872c7c013422d89e6009a114c9f9004d08562638026842323d401342099492009a0bbc177004d05d60ba8026840f0b6401341ff88e2009a0fcc417004d05ce0b9802683ef110c01341f3888a009a0f4c441004d076621f802683a710f401341cd8876009a0e1c427083506d62138448835f109c15a419b85820ebc280839d06c903862258a5b0c4a16140704195867a0baa070c08f0b7d009e3b28683004e1d7c0cd86eb035e1af40ca871314ea1cf407086a1036a1d641dd81c30bb617542c6863f10262382070c1af0d7a1a0c0ca87130482009c3af80e104a61bfc0e68a2b0eb107360d786bd0d06065438980270ebe29d439e819b0dd623342c585890a5a1df41608aad06d1070e0cd86eb013a21120dac027146a1d7a0d7c17903990386013875f0a22142c0d740278d0603843898027074a27940da40e183861d640708027074a1d9428687670c2e190c2fb81d3072628740e641d3804e0e9415a873d144e2aa20e8c6430c0a20da0d9c52d110d03860e9876501c21a840d98241039903860e987650472066c375874b0e52198c38980e1036a1b4c2ce81d104b21bfa0d9c027074a066c37580950365074e0cd86eb14f61d643e3876483a3130c5844027804e1d94341819b0dd629ec2cc41cd83361bac35e8b3905c1072e29187cd00e224d2013c0270eb21a0c0e1c19b14f61baa0dcc24110c9063610884a4804f1d941c3819b0dd6009c37f8205010e063438982170eea18fc0dc81bb8a1a280a0dcc64d0ecd063604380010ece066c3758683127606320dac8490329009e3b2819b0dd606d436986830e961ca433180e10e26094c0588027016906d60cd82590162009c05a87648367066c3758713032a2c542ce87ac835300741ac41a5872610ca0cdc765046a066c3af81a50eb228d405981ae834b066c3af82350352069425a41a98a1614443b3800f0e2506960cd838b0ebd066e0d287590336093c12e825b0dfe1a8436984c3076206cc0d4838d0e7a271434141a9943a06a20d9c4c30e52198c35e81b308661d9c4d481e7139a13fc233863908c2163c3d884cb11ba09e425641b38d7a0e34090873c8353275c39e41a5834a0e1c0d441af8ece000438941a98d0608d4537873d04162b841fc86a0834b1af40d28713049e097412d86ff0d421b4c34183b709861c4c3a587290cc6079c0ae86390c7e190457087b10c02177439e83930866120423d8767068e0cfc233846112221a6c49788ed0f9a1244064839a834b1af4000876700461a840f8819d876e04244f3419b8e26002c3414195800200443b3418d80221a0a0bfc56d0b4a0a5c0bf818701d6071c12541858f221f840a0883282db1f843c8883682cf296c10681d50b7d0586264819b054904f609e81e704361eec0db415d876e13820acc6030e3d03162648249104203140638194820b296c22586250f9a276c0824151859e098a003c2c9034215d42d64005800e001415982b706e104ce0db831d084904ae23d848108c60d0421b412984ae1a42093c7ed09b104861a089cc823f025c1dd811f024104962d585ca8243040c2a5892c823f1de43c888d4823b043c09940fb84f2) (q (ReplayFast.packedGroup 6 0x104431c80990116163c3d8851f017603ec0aa407b8d0a1d6c35f80770daa08cc380807b0dda082c13d82850ed2054c04b825d0d45054e54582c1155e17543db407b8eb608140a5814310e601e203bc2330e0208dc0b9868500ee21ac02b82770dda080c12f86a3012a1e6c3b9407786a207cc39f823702e61a1402e88cb0cba08bc142862b0912054c0fc81a300ee01ec23a81d906fe0df412f86a305422b84004436d883e154c3b9435183fa08dc0b987ea864f000400887688623130c27f42f9840a2bc20b3c6ed06221c02088c7910222059a03ec07d10ae141216fc67104ae19a2094c2df049e04a216fc9f30de101ce1f7807307d90a361468638859f00ec51e4233846e05cc4f841b3875e02740d941d1875e02740a281b383a206cc44241d3828e23a2080c76f03a61a1c005875d05e202bc00280ad0d4a040411982910ed2085453785e1081a06bc3e3835b070e09ac1c08363061e294415d841d0c0e18042d2863f0536136c0f584c30dae095438141d38e2e0974352871703a61da421b838283a71a1c57088670e8104460498110822f045c03041c983a621f417c416181f20182063c447018b0b9425c406b8eb60d44367865f0e420b3c3ae84bd03921bec3b986390c8a18fc320878b0f6215f430080170d72090c2068463158a298443a8937083a05844ef814d03da0b7c18a89a10249005e3d8858f097a05040f389cd13c615ec34d89ab12da04cc21289ef092612440358945002e03ec4de8327018a031c1d684e9073507260e4824f0e1d0b3e3ad81c90e1e08f44e082cf06a21b3c1b6844703d2296435c436d83921c3c39c836d0cfe2b8412e869c86db1d6c0e483830e1d07263ad83510d9e00043ae836d0df619fc15786b9028226e40c2838503921ce21c2c2e50fa50db61a886cf04ae1a7433f80010eba0abc35c87ad06d706142ce40c7818e0324196436584de28521a8c35104b61c3a1a8c35104aa1bec26184db0c8a1694130869d0cfe0abc3d686b886a300043ae43338eba0004387411b82360182197c0110cfd0226063808901b9082616485ab041107262b381f111d619fa070c0e1039105fe070817e839703840e5416781c2059a062c0e101890cb6070877681230384048409f81c2027a16bc0e105ad067e070819e864b0384192432b81c215fa194c0e1130907ee07081fa864f038429e42fd81c20bf2174c0e10b750b560708520853303842de429381c214fa02dc0e100b5082607085be82ab03842914143965a1d6a06cc69d11c219a2058c0d9016104d613081058cda002c36340ef87ba03842f285e30b5e16f416a80ee81c303843a740f9864e046c0044045846605540b785e110d60804022818881c3050c3a1832f01c21cd4149829901f204141d7836513161ad42f785f50f62177409a87530a1a11fc38540f98532038439a81430e860cac19480f90d6a08241d7898b0be616dc1b5420984120de214cc209053204141bc42998906050c3a183af0f7a262a149c1430e860a6408283af131617c43c888a705260a6610484b28527050c3a182990cf50386070820910c503860a18743052604141d781e901c2120c3dc898685272174104c29306d903e614986e302861d0c11f80f90411050e3a78387072219ec0a186b506ca0cca0a1c39107121cd401d83890e6a1d3c14986e306a20cb41958329070a0ba40878143144a1c2a1c8c483065e0ca44ef438f83d212da1c4c38901c21d3c14986e3071708d410843898e9e0e4c14986e306a2225c35a83890e1600043a981f10b62008c34c43898e9e0a4c37181a5047a1d4c253821086a30e24082c74f060a0b8c082407d86b201f41a843898e9e0a4c1b687c6870708f41bcc2ed09690db611a86e286d7263c33d4367837e128205dc4c9017503ee26480fa86cb03840fb4049851601221b1c3e90a250d7e1f483ce8013101c0044359880600221a8c3ff00110d3e20480088237046c004434d878600221a5c3c100110d1e1fe8008868b0e0c004433d8712002219dc34d00110c9e1a7800886430f84004431787c60022187c3f700110c361e3800886170d2c00443098792002208bc11700110c1e1fd8008860b144400443018a1e0022179c3910011046608c800885c7142c004429385260bfc35a414382860024196832f0b6a16dc3d885f315e60b8c4aa42e5872a0022149c23b0526007433d82e504110bb61c5800885cb0bac14c874285c7043c3a9850d0e150a660a1800900160ebc385898b0a1a17bc3a987b102690a4e00e80e1865e0cac19480e082871d3c2858511020b1d4c000870a81f30cbc1958329081a0b0417140e1881a28e2047c143157d002617280090e22023c12d86e8811f0a6417f86ba80130a6435d80090dfa023c07086e909860bca070c293004600043b1408f80121bf414c86bb0e8e1c94330869f05da03842ce894d01f2023c322810480130a6435d87470e4a19843b080090dd20c1434f80e10b3a0c02182c25905c903863c880e086031eb434042938eae0a4c18283010df90c1617684c305321aec179c20513b9086e448821a85d707dc3d442b385821db214cc2eb0e760a6427182b30e221d8400486e9086e090418286fd05e61a7c3e387570776028c160836d0f461e62175c76105320acc27184370e22090449e42998ec60bcc34f83050dfa) (ReplayFast.packedGroup 6 0x8e412686a90076042c08a80fd021a26f4278835b10f22944135821f0b4e05d4117411580760d0452b85fb0be614bc2db8195107d042e1d2804307a20fac5058a5105a60aec08540f58522043c1b182af0d522c9c51f40e1860a0b8c36d80010ddd01d6021880f0c360d6c461404380ea1b6c00086ef0086269c3708a8d01ea2c9c354866f1092167c2d085690bba11ec240845d0672202c0e4404380ea1b6c00086ef00860b8c37080f50d521b7420681150cde002c08780e10d1a0964015812f86d6268a08ac0750db6000437780430dc20b8c07a86a90db226e433740438dc201d436d80010dde03d4354866f00161b9c08a849b09a2133426786d902a2239c4dc8042822b01d437086db00021bbc07a8b27020a19bc354850308ba11ec313861d0b4a1f843d6871f0d1a00ac12c83110db1041636d80010dde09ac14586d9098618ea07ac447055e11dc25b40cd801619ba03ac6cd134e280c11c850d060a1bbc25e840d015217f431c841d09b20aec1d283af14a21b9a00cc4c3052205e4206807509b618e4320878b0f62177400c8463094e13b44a2803104f2011200cc4c3019a2b6c20684db0c7e180420e8019056218e43c580cf0482199c377801d040a04ec24b80ef0eba03d418280d881eb199c26d863f0c020ac4206841d0c721e2c56d801901de1d74537874115c21a1a066c17900ea026612f802a80eb103426180cd08c60fcc04c888f14c200944ef8655038e09e409c807500ef01dc0b440cd8986033437740d588c60112067c6a3019e0354078c3050705035606786a3048203540788a290d4903c626184db0c721e2c078826b0416073a078c09905d50356120869d024e2462067c6a30d1a091413380cf01a903be20682c1058a0c9206cc2f30969035610280d50eea18fc3b940d58d4a143400a80d8819f06ac102801d0ca20a440bc87fd0c7219042c787b10bba03ec4a2804508c6085205fc095146102e616f866e81170e4c13a407f8296109203dc35b068a0dca03bc56302a9011623d804508f1018e1ad80be80bf136c4618638808b01d41954043861a0dc201fc393071d00ae02f86c70cda00ac353804312e204143678045021e0d8c01f89e700460edc345405f8daa08e402f86cf00c60974361807714de0bfc353407780c60974361804500861b5428686d7097a1b2c1a082ff10f60b844ef86a703ae04c4231827080c71b5402f86cf0086143436b8239008a19b434583b702fa1b541c98a6f071e1a9c23189ef158a05ec55d405f80861b5428686d7097a08e402283af09ba18e402f86cb071a02a4108405f824e0112021c6d500861b1c11c805f0d96217436a405f808a049c36786d5008629fc3634043808619b401586a703e201140878a3e808719b401586a70daa002c36786cb0726010c25a4053860a280a022c6d5008a272411c86d480930bcc50140458daa1b1c00086d705c619b408286cf05e612d401586a7008708d401f40418212216a01fc2ff0d8500ae00082af0dad007e1728288802f1ff431c86450c7e15f430080168027007c009876902c60094031401380261afc412801e802701dc01c80630d7e0a140978237003e05c402284e302de1a143d7804107a601ec3ad83af09c20ebc39686390c8a18fc321878b0ab217542fb802b010e0664444803f02061e844df848700260ed407880ee805718fc2ea86450ab209743518097020600aa01cc6bf003e01dc09780630d0a010c01c404586020112021c17100c208dc14287af0086097c12880530d461c042618049117a0aa41e8831701ea2ada024c301054e226c08183b700fe190c19c88f680871bb40b781710daa010c180804904a6026c38040498daa1bb4351815d0c7e180457e40438daa08dc14286ed117a0aa41f2811501aa1a8c0248042808b046c154403980c6007c0b1803880871c0404a82f880731da4012c5510ff9007e35f807700c6011400f875b00720094342826b050a0a0438086ed0ed20cc44814039808a007c37681430d7e01dc11b812f00c600e432e81b5032100e632e820f0e02010c0c4815b05f21b52012c237045d007e02286bf00ee04bc031801f050a1da425e82810e02166c045401f80be1b5437682370d0a27c438084c3045e1274251865d02b60624019801b003e010c01283750e7e033c1bd80390ed2142422e834113bd00e601c80950171033e1838347055102664028772811709ac14289030ed1017e3768361003a08dc34286650e5a10344f88701040a130c0b385fd0c0e18042c784970b1a18fc58784df012a02640458399035215042aa805f032e033a0b3cafd0dd901161e9807704161afc11b812f03120114113807b11c627fa022c0770d7e04bc0318237031601140da40b9820602e2097c6bf040201da03dc18f05e101de38a83270d09018e3428063064e1c52031c6bf048e018c39f40258cba18cc012889480c71afc03b823302e601ec0ec8063041609ec1788285050602bc55a835b03f204bc0c6845b034d018e03b86d504661c0411b81730d0a1bb40a5806304ee128c32e82030faa0ddc043816683b31afc03d82330e0208dc0b9813103b2015c13b85e10dda128c32e8b23004a0ddc101c3a50a521dea0f9c6390ff9076609886bf0d0a0f4c031c233050a21ac03186ed0e02081400e87690cca1cb41b687fd02ce)))) (q (q (ReplayFast.packedGroup 6 0x2364b288eb0117077c0b54053883e10740a681390b510016057800515d90106351808b004e008c02086890282031441486070b4a11a435280530a1a0b8c34888490cd1014e02086890116009c01180c500a61a5c0a088290c0218fc30385a5011a12d4172866913461dcc094405380821a2404580270046050406288290c02187c0f382dd1152243402980410d120b8c23486a4818b19a404680c504221a5a062c0410d12022c01380230282079c15a88ea817b07a4062408d846a009c045c04105fe1a22020c0410482022a020c08b00820c141bc4041811a1a5c067868f024e1a7410a8281041e010435281cf0c12203a046c2dd1231022e34880010d4a0abc3344075828205b2034c2c1013a052c0348369092a12443f8893e80d3052c2ed85d70b1a1df4210893e80bf19e4005873880830e1c0dd402382f60234011804100d604d402f8023008201ac005866880bf017c011804100d604241d7800b024e27a40598679127a19aa020c2350046017c02080e300d205ec03a833280d3008c02080e302f619ca020c069010e008c02f850d0116023405e867f026a19a403681090cd607c41d786750c9e0b3432286410c8616942ac85dd0bee0a6c358804104de032433c87cf042102f6011805f0016043c35c8acf0d3a0edc4f4408b8046017c05e82af011502f605e867e80d305ec046802301ae037c03486b881bf008c02f867f137201b206ec1f1109220c4421859c81af0234005805f046a271c15e8131059a130c31f89d90c0219e44148210819b0b1c07740b38212045a046c02300be19cc045c70f00eb05f408f86908047017c011817b02fa19cc34880cd02ce1c0426184db0c7e180403a8131044220a401f4075938e05ec011808b0e120e4c011817b01161c2405786230246088c02f817d0d220edc339810302ce1c0425b844700ea1ab2045c02302f605f4348867315c2017a03ac087098619641b082dd007e136c56d840d0c8a18fc0a385590c02037c06e841d063a035a011c05f0002008c0b387010d0e000408089b90d81008e105805f02fa059c380829100460abc565808c8047017c0968023016603f403a835b070e1294266808b02af2434482412d86b6288c02f80b301fa05f443c838706be0c8c1ba40fd899e0d72059c2350f8e126403a805f004602cc35b8387016a08d4096890509fa282c17781ae8167127c1b98377072612bc113815f15f6070a03ac2910166057c0ab8074816708d410589c7015e03f40598175045e1eac27c87c681cb08d406c405f846a017c171837880bf039402f806d82ce1c0202fc05f0002040436084c302fa1a1c2af86a480bf05a404383050e2e08d4506869100be26a41dd86390c7e175430082ed097a0acc054891e80bf082c25e8305066601b417980af06b6255c02f818c82d308d44e3813102be055c0be816901c6130c56d82f3056e00fc5714169860a1a4433983050e2e12f43fe863f0c02107c2128491057605a41798acd0e1d05a638b8ac5097a0e3c384867d06660adc1ba406d897601b43528101086e1a1c2af86c080db12ec24d849d09320c14000870f05e601b40b483a506960c3426c88e50c7e116c300819506ea089405782e70c45065615d836f143e10920b4c49b093a0dcc10f8371045608940cb819502ea05a20cbc30305a208d41c7419582ce135a036c2f30976126c02f402b80da00aa0b4c169005501a6034802a832306ac4b8418b83fa00aa0abc1570055057e0af802a83130964015417d84c200aa0bdc25b005505be01b81e482d310640d1416784aa00aa0adc4c50b81054603586e68287079c23d411d865207840aa40e585da1f4a03cc0790efe039208bc9e703e208ec33541158902070423c410b804e1bb2011c023005503f60fc82b881c3090405ec865024e19e2011c0e104aa02f407e8023074a26ea011c02301fa03840f8819d0cd103f607080fd020b004433540fd81c2095405e825b074a0abc130808d847e29bc04640e184b619cc12a80bd01c21ab411f80fd04c21a4207eca6f019903861ad825b074a0d8c33987050cb203840d582610d22040c570870901fa0e7c26184d90c7e18044b686450ab2082c11a89c7094a00fc04386b7081604b456d80df083a215c0a3831d0f0503f6339869115c21c2408184c3074a136431f860112da19142ac865906c20d7c1898235138e00fc043840d15b6037420e814701ad03860ab815f04b601d2066cae10e11023633986690cf2130c08488a080eb18b4002862280e713ac039829280a70bb4258402780ea0bb401386ef00021b6c029807580ea1b9c093810a80eb0e1c03a8387004e0384377407d875e1362021c2c1097a023428040278cde010c0dd802680870bb4021838d0dc1010e0938b00804f1b6c066807500861b6c15786a9004e03f426889b90db1009e02182dd0db60abc00584b1121a2c9c373810504da009c25d84cf11ce136c43d830d0c8a0ce42d2886f069d009e02182dd0db60abc00584b1121a2c9c082826d0d521b9c03e850311ce11740ff8027061a0cec23d834f0c4e045c2d287ad0d1903361c380cd0dcd01f6190834b00f9042e370838d008503f6354810f164e0b3c08e40f584a200aa070c00114061b6a03ac0e1008619bc07a86db0a1a1bbc36e8655097a049c373807503f60ea41d983a50682) (q (ReplayFast.packedGroup 6 0x52c3cf85890efa256c29580430d7228dc39c404382961e7c2c4877d00ba0c6c49a807f0a56027403483ab058e1acc174816f14aa04f200cc06f0015002603380d702220cf407c800906b201541858119003203ac397401b80461a12005c00b0006006c0bc80430022042c009810d01c9010e342810d01b1002e001801b017e002c342810d05da21da00dc01b0d7e006c3568099004e0044335401b8086000c02c80b10036043434287ad0b3a1e440c2877300d9006e07281f10d0a1eb42ce85a10f2217743b9847b0e02117400d4059800602fc02180c703c605041dd80750dea18743a884e10c8a18fc2be8601009606c409989ab054a1c7c0e28349066e11aa021c0ab0d5a19ac008805900861aa2055c00305fe042c06980ab008602fa055c00b0155034e02080b0818f000c0058685016b008c058c2ff021502ae0a081e30156181c3228832815716940bf829e80f70c1412080c6808f08dc03d8101022208dc08d81711176011a054c2390522048a023c067008d01ee100810102220aa2030c7750c02201a02ec14b0fcd01560828060808f040400c4043814201ea001c0030e2900ae0a2881b1529000e00180550db6047c17f824d0d5900a623189de8037038c05a81128007047c0018a1d0d5a015417f86da8007015436d804302f21c2420680550db6007408f8029017e196411d84b50006128c561820f04561bc41d284c30ee62b9456d86390c8a190404380ab02961e2c2ac85dd0ce603dc0958ae11536035421b4003823e00a405f840d15ce06bc38480550db6021c0a4814b0036047c11d8029017e12d402a80030c45006e01480bf01a6047c11d84b50156006c3398ae1086e1aac01281d71555000e11d80030bc200ac05880471416017407e80d1022d015608f8029017e19cc09286ad046a0b2c50e820b0e1210b40508ae100aa12f43fe80a90c710496011811f024a1c7c23486010c7e1f4c0738436824b008c0c8867307161c2401d82b50dbd047e0148387017d039e3b9815d0251036611d80d881230e4c22384b080870bfc35640298ce6024415d802900861b6c3568a330e120744172809d028a039c525841f03d2081c205849305ee073410c80330df1039e01480430d5a1b6c0a289fc812300a402186ad01ce1b6a041c45d04c9010e33980290db6010c3848083013a054a041c0430e12049c02ac23b0245010e02180290db629ec339404385ca2872014c11f0086235c011811f0086090c356819100520a7433940438ce61c1432c80430252033c26180550c7e175430081250582107404184910121010e02181258e12047c1c540438ce6174c21b83bb0085047e092811f00460e3444b86ad14ba18fc300871e824b047c1728125112e1ab2092c12508d2008a092c11f05ca10dc3e9411f823e1c2411a8127024710dc1bc411f823e1c2409188550c02187c4078926824708fc42a85fd097a02a208fc1570d5a0bb401183430e1101060be804082330d3402040ab8156010208bc4e3051d006628280188227140c00c411186020062086c2e300310416143801882030a1400c40fd89fa0062077c50d003103ae266801881c7134400c4073833601ca06ec2ab0411036e105827a817f02fc38740118002006417f801081a3062402040cf84ae010205fc001003202fc17f832e81831c6c2ff861c817f000400c832f0eb6000400c815105c602fc0a080dd0cfd02fe33f800100321d6c1578023004e0bfc08240b585160062057c1e3030a2542056c23d0421007e182801e814b02fc085407b816a01ea033c31700310166356800b0d71003e00786450b1a029433a864f012603440f580ad0b3a0a5c14f80eb0c3a01641b3815480b3003c32286750c9e15f40f580ad0b3a0a7c033814b036d003e0f5864f0cea02b42ce8297053e03ac0078a5b09c21dcc10681d505b20b541d7855d0b26044c02c827e815b161408840a1815a010204cc0990d5a0004082801881331afc04c86b9047a097412780410e02130c05086b3034a0064078835b051a0572050c6bf04ba01040788ae10cd5026635f80a1013203c435640a18142030435986bf075e138431c823d04ba093c0208701098619ac5668353071a084421988c3015d03061a080990d5a09740208adf0cd502863568099801619aa037c099008100e6086806f0181006600c871701b6028400c80cf01de1b0401c83630029006600c80a101fa1d04093875c80331da407786c1046e0bac07e87410ed2028407786c10d0e033c570801901c503f63b480a101de1b043438237019e1bbc537881c81c71c0c05bc253008102860508768816b0c2402040a18d0e03bc360823b01421c5c07182f314de09340d780b501421c5c07182f301de1b04126840d010e2b9a05ac40d019e1bbc05a848f042e16243ba877d0c7e107405b84e0816b103406c84db0c7e180420e8a0b05760c3c05a40a181de1b0411d80cf0dde0c1406c80c70eba1d04125809d014103be06782ff0ddd037e1dd80a30435035e08c8040819f1a1c067876901ae03c438b40d78ed2040436080230282033c0f38667001606142ce85670c3a265c4b9829f0f5a286c09f87270a32049418c87d8819f1da401181010d82033c0978716819f1da406280af847a057431f8601015d031612e8040815f008c08086c101e22b843a0871f0421) (ReplayFast.packedGroup 6 0x4c00b8701001a093c085400d85fe004a003c0050002000c003800d097a005400c803f047a042a006c007001a001425e84db0c72191431f86410c861ec42be856d0c0217742fb801503d200440a081e7139a012c34d891112da26ac0a181b112b604cc21283390816117423382bb04c6058c0c0802d0066005c17d81a105da15bc1db88ed00e5004600284bd000e0004001801100f600aa008c011000d005600284bd09b619042ee863f0c0218e43d8878b000e00040018463081a129c38f8adb14c224dc0188afd13be0ab415f841d03da06b408583150b860264476807a800f003416e80050e5a199425e84db0c8a18fc320857d0c02177400a8361002605040f3801712da050c2bd81b1135610940998467009a001a00ac005097a003426d86410bba18fc30086450afa18e4332872d05ba1d6c009814103ce005c4e6804b166e25b40a181b1026624d423381a10ae215cc28f85cd00b60bf406583a7069100360028001000612f400a800d00f600ac234801e80570264085814b0032136c35c864511be19aa010c1f30009005600284bd0002000c006801500320314085401982962b6c0054015801a00140008003002a11a400c80ad021500660f3800508d20fcc4f7840b010500560068011800a00040018011047a219404c4011800a12f4085814b15b6004435c8a7b0cd50046000800303de08cc380400d800a0004001872d0cca004c00b8054801708e401f4009860a0122002c005001605ec0858011001a0024002800b012a0edc09b80f50e010046008800b000a042c00a868501de01bc00c8aea802b001411c86848023002400683b70016001414880110cfe193c335868501de024427086790c82190c1a085dd0bee041c1f681150fee0fd4076832a8023001400880090cd61a140778127127a19e2008c66b04821a12006c00b00de0012005c00d03ce050400580050522002400a83b702ba061444887f70c72191431f861d067e163c2be8601028606c4158841f126a25b40e2848b092211ac30a86190ade0a642cb81a1019209241cd83d504f90036007800b000a004404c82430025002e0048005001e002c0068015800a0314007400b8022031404c801502061034127870100261e34010815d076e2b842618adf15b618e4322863f0cb60cfc09c878b0ab217543008089083a002c029402195c21c6200ac6850f1a19e4093801500d500460778012801f0b6c085400d876e299438f4005800a000a005c0cd120d00160078011001a0024084800b005607ac01b823f004202fc0ae83b70c8a169414d826b01b61784206800514cd00de3e4873e8057003c008800902120034005817903d62cf405f8013047e29ba010c3611212017a008c003001a002c0bc80090022004c11f8021014229bc067870103d61dcc26186450c8216942ee871b0cf2043c178829b026209ac56d80da804308fc05f812710ca017a008c003001f003400581790012042c008814b0026003c06087490cf1003e006810b0006004400780be801b000c006800b002205e4085801b8046004a006c0090016000c010801b021600341db8109033a13840f081f50c8a18fc32185a50b1a18042fb89690562193c34280b3013e29bc079867906820fc2006c01b0216000c004802106c219d4327800d01a21c02010c01b021602fc1d78a5d0c8a18fc320858d0ab2175430085dd0562209c01081090146037c27d87df029e014429c80930c9e01c2010c0bf0036042c068870114ba19042ee88270c7e180415886450b1a169417080930c9e0d94038811c8017002c01086ad0022026435440218016000c0108009076e043c4f440218016000c004812f00220104085400b801619aa006c2e1029e04ec00e820509861dcc31c86450b1e16942c680e90326085c05380850102067a005c67300160024058821300361a140a08235018219e401f8a590e3e130c30080b90c7e0572005c66b0ce602fc00482ff021607c400d8141075e061405784e113d2067437a85670c8a03fc19f8021030e15f40e382d7036d00260058047001600ac00686bf007a0024127870109862964005810100ae05d40c78231068a018a004c00d001200ac01e80370d7e0d84085803b014900f6006802b06c2002401b86bf001605ec40c810b012a087401dc5890efa292c35f872d0216206404a87e7043a0eb41de85890a561df454a896d126a0a642b0808d01ba074c045897e806f1a14006c00d00570024005811100561afc3ad83bb006e1a1404b803b0282076c39f8101049e015c38084c302b205dc033833d02c100ee004802b0eb600dc0bd800a806f1afc01ac019021500ae054800a8033051406f40098016031400483610032042c01e86bf0e5a1994342814b03ce017403089210af200dc01d8035036e0c7c02785390b561924164802a807b0024006c00b02220122004c00b018a002c085800d0d7e1d6c3428a3300121cfa006c10b0032002c088800d007a1ae404e806904721acc05b82e50e0212e417c8268807b003408580190016044401e81e70472248405b803b0e021ce404d80bc807b042c0068019001604440a5882f0b121df438f803d05ca07a43c4403d8296231c021400d82160064005867f0cd6079c0a5843512420184456898d0af206dc032800d009e14e4299803d00f2015605b87008087))) (q (ReplayFast.packedGroup 4 0xc00380f50e02005c01a80050012060c001800702f5005e1dd80170216028c09b4017800e006a004c0050022001c004801582f6042a004c2ff0011004600080028013001400080030012004a007c005097a003c04c86af0ca61ae4335810b00fa027400e86390c8a19040d989b3066a1ec429785dd029e04ec162835506ae023c01c832d0d2a056c0df8930801f00140c18003000e062c00980230216003c008823304e21c0409881ee80230d0400a400f801e06e439c400f803a001425e80e100fa027431c86450c7e19044d983350f6214bc30085dd05560b141aa83571246023c01c89bd03960594276400d80de001e00280010006003400382db0031001e00284bd0022048400780050002000c00880070cb61c6400b82c2803303c40854011801a00140008003001e026425e8011060a090c20684a700421e2c3d88031157a23c449b829501e62b6c530813903da01da008c005001e02640068001000608f400880e70c721e2c3d88005097a082c0e7826b11e20baa008c00f013200340028001000600441a0812700d600540fb80db02e60a8c3f78b42802b001425e80288023001425e800f013200340008003047a001c39c807d0c721e2c3d8820b039e09ac14188f104e607dc0b9822906fa08b40e6400d800a0004001872d0cca) (q (ReplayFast.packedGroup 3 0xbc0de87b10bba17dc0cd8044801700140088013002e002c33586b3001a2b84001400d800a0034008401784720baa00ac38706b621e41ba83a505762402004c003000e002400a8023004e07440048007002a008c013814500060ebc00284bd024e240433c807d02da0aec31f861d0c02292c20f81e908160e34132820708ba030c17a40158012001c06386850006002400381d1002900261b0800f0007005c00480070eb6008c013801d000a060c00183050cbe006435c80f50df608143b986390c82163c3d885dd017603ec02284630495006600480170eb6001c05a4017800e00140048183000601bc00280090306) (ReplayFast.packedGroup 2 0x7001200043ad8023004e000c007867f028a003400181dd0009000600280110016001c0bd810b000205140068003097a0edc10d80870029002e3428007000a00440bd810b0002051400681dd000500060038005002205ec085801d00020034001800b08c612f41db8ab314c2009431c86410c86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296097 : (runProg 6 (evenMask 217) (s2296097,get4 s2296097 0) p2296097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h50 h52 h56 h58 h60 h62 h64 h75 h91 h94 h107 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u54 := (R u62 (R u56 (R u50 Z2764 50) 56) 62)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2296097 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1225,Z2483,Z3778⟩,⟨(R u1 Z392 1),(R u91 Z1580 91),(R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64),(R Z3953 u76 76)⟩,⟨Z770,(R u101 Z1890 101),(R Z3258 u123 123),(R Z4062 u60 60)⟩,⟨(R Z993 u52 52),(R (R u107 Z2217 107) u123 123),Z3547,(R Z993 u52 52)⟩⟩,⟨⟨(R u65 Z66 65),(R u94 Z1325 94),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3829⟩,⟨Z458,(R u94 Z1636 94),(R u121 Z2943 121),Z3975⟩,⟨(R (R Z809 u76 76) u79 79),(R u101 Z1934 101),Z3324,Z4085⟩,⟨(R Z1049 u5 5),(R u101 Z2311 101),Z3617,(R Z1049 u5 5)⟩⟩,⟨⟨Z179,Z1438,Z2681,Z3877⟩,⟨(R (R Z572 u28 28) u44 44),(R u50 Z1726 50),(R u62 (R u57 Z3111 57) 62),Z3998⟩,⟨(R u50 Z877 50),(R u56 Z2028 56),Z3385,Z4113⟩,⟨(R u7 Z1139 7),Z2356,Z3666,(R u7 Z1139 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u94 Z1543 94),(R u56 Z2808 56),Z3925⟩,⟨(R u94 Z681 94),Z1831,(R (R u62 (R (R (R Z3184 u30 30) u54 54) u58 58) 62) u64 64),Z4022⟩,⟨(R Z913 u114 114),Z2117,Z3500,(R Z4150 u60 60)⟩,⟨(R u56 Z1191 56),Z2411,Z3746,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u57 Z1245 57),Z2487,Z3784⟩,⟨Z441,(R u91 Z1590 91),(R u57 Z2922 57),Z3960⟩,⟨Z774,(R u101 Z1896 101),(R Z3263 u123 123),Z4067⟩,⟨Z1017,(R u107 Z2254 107),Z3568,Z1017⟩⟩,⟨⟨(R u65 Z71 65),(R u91 (R u75 Z1373 75) 91),(R Z2615 u52 52),Z3833⟩,⟨Z483,Z1657,(R (R (R Z3024 u27 27) u43 43) u60 60),Z3981⟩,⟨(R u65 Z845 65),(R u37 (R u7 Z1962 7) 37),Z3333,Z4093⟩,⟨(R Z1075 u69 69),(R u62 Z2332 62),Z3632,(R Z1075 u69 69)⟩⟩,⟨⟨Z247,(R Z1470 u30 30),(R (R Z2694 u114 114) u120 120),Z3881⟩,⟨Z609,Z1734,(R u57 Z3118 57),Z4004⟩,⟨Z881,Z2033,Z3412,Z4119⟩,⟨(R u7 Z1148 7),Z2368,Z3690,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z337 7),(R (R u94 Z1552 94) u126 126),Z2817,(R Z3939 u76 76)⟩,⟨(R u7 Z707 7),(R (R Z1843 u44 44) u52 52),Z3231,Z4027⟩,⟨(R Z938 u27 27),(R (R Z2141 u44 44) u58 58),Z3510,(R Z4166 u60 60)⟩,⟨Z1196,Z2435,Z3755,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 (R u91 Z1276 91) 121),(R u57 (R u50 Z2497 50) 57),Z3806⟩,⟨Z447,Z1606,(R u57 Z2926 57),Z3965⟩,⟨Z778,(R u101 (R Z1904 u69 69) 101),Z3309,Z4072⟩,⟨Z1021,Z2261,Z3609,Z1021⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u91 Z1421 91),Z2626,Z3857⟩,⟨(R (R Z487 u73 73) u76 76),(R u37 (R u1 Z1678 1) 37),(R (R Z3099 u122 122) u123 123),Z3986⟩,⟨Z864,(R u101 (R u71 Z1988 71) 101),Z3351,Z4101⟩,⟨(R (R Z1098 u30 30) u54 54),Z2342,Z3647,(R (R Z1098 u30 30) u54 54)⟩⟩,⟨⟨(R Z270 u5 5),(R u94 Z1528 94),(R Z2722 u54 54),Z3897⟩,⟨(R Z625 u5 5),(R Z1761 u114 114),(R u121 Z3144 121),Z4010⟩,⟨Z885,(R Z2058 u120 120),Z3437,(R Z4127 u60 60)⟩,⟨(R u71 Z1171 71),Z2382,Z3706,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1557,Z2850,(R Z3944 u76 76)⟩,⟨(R u7 Z720 7),Z1850,(R Z3235 u64 64),Z4050⟩,⟨(R u91 Z948 91),(R Z2164 u122 122),Z3521,(R u91 Z948 91)⟩,⟨(R u56 Z1200 56),(R Z2459 u64 64),Z3759,(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1312 u28 28) u58 58),(R u121 Z2532 121),Z3825⟩,⟨Z454,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2939 121),Z3969⟩,⟨Z800,(R u37 Z1909 37),Z3318,Z4079⟩,⟨Z1030,(R u37 Z2281 37),Z3613,Z1030⟩⟩,⟨⟨Z159,(R u91 Z1427 91),(R Z2642 u123 123),Z3873⟩,⟨(R (R Z568 u11 11) u44 44),(R u101 (R u65 Z1704 65) 101),(R Z3103 u123 123),Z3990⟩,⟨(R u50 Z871 50),Z2011,Z3375,Z4105⟩,⟨Z1125,(R u62 Z2346 62),Z3656,Z1125⟩⟩,⟨⟨(R u7 Z305 7),(R u94 Z1534 94),(R u101 Z2742 101),Z3909⟩,⟨Z652,(R u107 Z1799 107),(R (R u62 (R (R Z3179 u54 54) u58 58) 62) u64 64),Z4018⟩,⟨Z901,(R Z2086 u43 43),Z3458,Z4135⟩,⟨Z1184,(R Z2404 u43 43),Z3713,Z1184⟩⟩,⟨⟨(R u71 Z366 71),Z1569,(R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64),(R Z3948 u76 76)⟩,⟨Z761,Z1869,Z3241,Z4055⟩,⟨Z970,(R Z2169 u122 122),Z3530,Z970⟩,⟨Z1209,Z2471,Z3763,Z1209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1235,Z2484,Z3780⟩,⟨(R u1 Z395 1),(R u91 Z1584 91),(R u57 Z2919 57),(R Z3955 u76 76)⟩,⟨Z771,(R u101 Z1891 101),(R Z3259 u123 123),Z4064⟩,⟨(R (R Z994 u28 28) u52 52),(R u107 Z2250 107),Z3563,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z68 65),(R u94 Z1326 94),(R (R (R u50 Z2566 50) u54 54) u58 58),Z3830⟩,⟨Z459,Z1641,(R u121 Z2944 121),(R Z3977 u60 60)⟩,⟨Z811,(R u101 Z1936 101),Z3325,Z4086⟩,⟨Z1056,Z2325,Z3618,Z1056⟩⟩,⟨⟨Z183,(R Z1446 u76 76),Z2682,Z3878⟩,⟨Z599,Z1727,(R u62 (R u57 Z3112 57) 62),Z3999⟩,⟨Z878,Z2029,Z3386,Z4114⟩,⟨(R u7 Z1143 7),Z2359,Z3668,(R u7 Z1143 7)⟩⟩,⟨⟨Z334,(R (R u94 Z1548 94) u126 126),(R u56 Z2811 56),Z3929⟩,⟨(R u94 Z688 94),(R (R Z1839 u44 44) u52 52),Z3211,Z4023⟩,⟨Z917,Z2135,Z3501,Z4152⟩,⟨Z1193,(R u107 Z2414 107),Z3752,Z1193⟩⟩⟩,⟨⟨⟨Z35,(R u121 (R u91 Z1265 91) 121),Z2488,Z3786⟩,⟨Z443,(R u91 Z1592 91),(R u57 Z2923 57),Z3961⟩,⟨Z775,(R u101 Z1898 101),Z3296,Z4068⟩,⟨Z1018,(R u107 Z2255 107),Z3569,Z1018⟩⟩,⟨⟨Z87,(R u91 (R u75 Z1375 75) 91),(R Z2616 u52 52),Z3853⟩,⟨Z484,(R u37 (R u1 Z1666 1) 37),Z3095,Z3983⟩,⟨(R u65 Z847 65),(R u37 (R u7 Z1971 7) 37),Z3335,Z4094⟩,⟨Z1076,(R u62 Z2335 62),Z3635,Z1076⟩⟩,⟨⟨Z261,(R Z1472 u30 30),(R (R Z2696 u114 114) u120 120),Z3882⟩,⟨Z612,Z1749,(R u57 Z3124 57),Z4005⟩,⟨(R u50 Z882 50),Z2048,Z3433,Z4122⟩,⟨(R u7 Z1149 7),Z2370,Z3691,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z338 7),Z1553,Z2832,(R Z3940 u76 76)⟩,⟨(R u7 Z713 7),(R (R Z1844 u44 44) u52 52),(R Z3232 u64 64),Z4029⟩,⟨(R Z943 u27 27),(R Z2142 u58 58),Z3512,(R Z943 u27 27)⟩,⟨(R u56 Z1197 56),Z2439,Z3756,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1288,(R u57 Z2499 57),Z3818⟩,⟨Z450,Z1614,(R u57 Z2927 57),Z3966⟩,⟨Z780,Z1905,(R (R Z3314 u120 120) u126 126),Z4074⟩,⟨Z1022,Z2263,Z3610,Z1022⟩⟩,⟨⟨Z141,(R u91 Z1422 91),Z2627,Z3861⟩,⟨(R (R Z488 u73 73) u76 76),(R u101 (R u65 Z1692 65) 101),(R (R Z3100 u122 122) u123 123),Z3987⟩,⟨Z866,(R u101 (R u71 Z1997 71) 101),Z3353,Z4102⟩,⟨(R (R Z1100 u30 30) u54 54),(R u62 Z2343 62),Z3651,(R (R Z1100 u30 30) u54 54)⟩⟩,⟨⟨Z285,(R u94 Z1529 94),(R u101 Z2729 101),Z3899⟩,⟨Z635,Z1765,(R u121 Z3149 121),Z4012⟩,⟨Z891,Z2064,Z3439,Z4130⟩,⟨(R u71 Z1174 71),Z2385,Z3708,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z343 7),Z1562,(R Z2855 u120 120),(R Z3945 u76 76)⟩,⟨(R u7 Z725 7),Z1851,(R Z3236 u64 64),Z4052⟩,⟨(R u91 Z952 91),(R Z2166 u122 122),Z3524,(R u91 Z952 91)⟩,⟨(R u56 Z1201 56),(R (R Z2460 u44 44) u64 64),Z3760,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1313 u30 30) u58 58),(R Z2537 u114 114),Z3826⟩,⟨Z455,(R (R Z1630 u30 30) u64 64),(R u121 Z2940 121),Z3970⟩,⟨Z804,(R u37 Z1910 37),Z3319,Z4080⟩,⟨Z1032,Z2299,Z3614,Z1032⟩⟩,⟨⟨Z161,(R u91 Z1429 91),(R Z2644 u123 123),Z3874⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z1712,Z3105,Z3992⟩,⟨(R u50 Z873 50),Z2022,Z3380,Z4107⟩,⟨Z1129,(R u62 Z2348 62),Z3661,Z1129⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 Z1537 94),(R u101 Z2746 101),Z3915⟩,⟨(R Z673 u30 30),(R Z1814 u67 67),(R (R u62 (R (R (R Z3180 u30 30) u54 54) u58 58) 62) u64 64),Z4019⟩,⟨Z902,(R u121 (R u107 Z2093 107) 121),Z3469,(R Z4137 u60 60)⟩,⟨(R u56 Z1186 56),(R Z2407 u43 43),Z3715,(R u56 Z1186 56)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1574 u27 27),(R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64),(R Z3949 u76 76)⟩,⟨Z764,Z1870,Z3246,Z4056⟩,⟨Z971,(R u107 (R u75 Z2203 75) 107),Z3531,Z971⟩,⟨Z1213,Z2473,Z3764,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z1242 57),Z2485,Z3782⟩,⟨(R u1 Z396 1),(R u91 Z1586 91),(R u57 Z2920 57),(R (R Z3957 u60 60) u76 76)⟩,⟨Z772,(R u101 Z1892 101),(R Z3260 u123 123),Z4065⟩,⟨(R (R Z995 u28 28) u52 52),(R u107 Z2251 107),Z3564,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z69 65),(R u94 Z1331 94),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3831⟩,⟨Z460,(R u94 Z1647 94),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3979⟩,⟨(R u1 Z814 1),(R u101 Z1938 101),Z3327,Z4089⟩,⟨(R Z1072 u69 69),Z2329,Z3619,(R Z1072 u69 69)⟩⟩,⟨⟨Z186,Z1447,Z2683,Z3879⟩,⟨Z602,(R u50 Z1729 50),(R u57 Z3116 57),Z4001⟩,⟨(R u50 Z879 50),(R u56 Z2030 56),Z3388,Z4115⟩,⟨(R u7 Z1145 7),Z2362,Z3670,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z335 7),(R (R u94 Z1550 94) u126 126),(R u56 Z2813 56),(R Z3933 u60 60)⟩,⟨(R u94 Z694 94),(R Z1840 u44 44),Z3229,Z4024⟩,⟨Z921,(R (R Z2138 u44 44) u58 58),Z3506,(R Z4159 u60 60)⟩,⟨Z1194,(R u107 Z2420 107),Z3753,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z1268 121),(R u57 (R u50 Z2490 50) 57),Z3787⟩,⟨Z444,(R u91 Z1597 91),(R u57 Z2924 57),Z3962⟩,⟨Z776,(R u101 Z1899 101),Z3297,Z4069⟩,⟨Z1019,(R u107 Z2257 107),Z3570,Z1019⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u91 (R u75 Z1381 75) 91),(R Z2618 u52 52),Z3854⟩,⟨Z485,(R u37 (R u1 Z1672 1) 37),Z3096,Z3984⟩,⟨(R u65 Z853 65),(R u37 (R u7 Z1973 7) 37),Z3337,(R Z4097 u60 60)⟩,⟨Z1077,(R u62 Z2339 62),Z3641,Z1077⟩⟩,⟨⟨Z264,Z1499,Z2700,Z3886⟩,⟨(R Z620 u5 5),Z1751,(R u121 Z3142 121),Z4007⟩,⟨(R u50 Z883 50),Z2052,Z3434,Z4123⟩,⟨(R u71 Z1165 71),Z2373,Z3694,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1555,Z2843,(R Z3941 u76 76)⟩,⟨(R u7 Z714 7),Z1845,(R Z3233 u64 64),(R Z4031 u60 60)⟩,⟨Z944,(R (R Z2143 u44 44) u58 58),Z3515,Z944⟩,⟨(R u56 Z1198 56),(R (R Z2456 u44 44) u64 64),Z3757,(R u56 Z1198 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2525 121),Z3820⟩,⟨Z452,(R (R Z1627 u28 28) u30 30),(R u57 Z2928 57),Z3967⟩,⟨Z798,(R u37 Z1906 37),(R (R Z3316 u120 120) u126 126),(R Z4076 u60 60)⟩,⟨Z1025,Z2266,Z3611,Z1025⟩⟩,⟨⟨Z155,(R u91 Z1424 91),Z2630,Z3866⟩,⟨Z557,(R u101 (R u65 Z1698 65) 101),(R (R Z3101 u122 122) u123 123),Z3988⟩,⟨(R u50 Z868 50),(R u101 (R u71 Z1999 71) 101),Z3372,Z4103⟩,⟨(R (R Z1101 u30 30) u54 54),Z2344,Z3652,(R (R Z1101 u30 30) u54 54)⟩⟩,⟨⟨Z287,(R u94 Z1531 94),(R u101 Z2738 101),Z3903⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R Z1787 u43 43),(R u121 Z3150 121),(R Z4014 u60 60)⟩,⟨Z892,(R u57 Z2070 57),Z3445,Z4131⟩,⟨(R u71 Z1175 71),Z2386,Z3710,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z344 7),Z1563,(R Z2856 u120 120),(R Z3946 u76 76)⟩,⟨Z758,Z1865,Z3239,Z4053⟩,⟨(R u91 Z958 91),(R Z2167 u122 122),Z3525,(R u91 Z958 91)⟩,⟨(R u56 Z1202 56),(R (R Z2461 u44 44) u64 64),Z3761,(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),Z3827⟩,⟨Z456,(R (R Z1631 u28 28) u64 64),(R u121 Z2941 121),Z3971⟩,⟨(R (R Z805 u76 76) u79 79),(R u37 Z1912 37),Z3321,Z4082⟩,⟨(R Z1044 u5 5),(R u101 Z2304 101),Z3615,(R Z1044 u5 5)⟩⟩,⟨⟨Z163,Z1433,(R Z2645 u123 123),Z3875⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z1723,(R u62 (R u57 Z3106 57) 62),Z3994⟩,⟨Z875,(R u56 Z2023 56),Z3382,Z4109⟩,⟨(R u7 Z1135 7),(R u62 Z2349 62),Z3663,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1538 94),Z2806,Z3918⟩,⟨(R Z675 u30 30),Z1818,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),Z4020⟩,⟨Z904,(R u121 Z2096 121),Z3472,Z4139⟩,⟨Z1187,(R Z2408 u43 43),Z3733,Z1187⟩⟩,⟨⟨(R u71 Z369 71),(R Z1578 u27 27),(R (R u56 (R Z2883 u54 54) 56) u64 64),(R Z3950 u76 76)⟩,⟨Z765,(R u37 (R Z1888 u5 5) 37),Z3247,Z4058⟩,⟨Z982,(R u107 (R u75 Z2205 75) 107),Z3534,Z982⟩,⟨Z1219,Z2474,Z3775,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z1244 57),Z2486,Z3783⟩,⟨Z440,Z1588,(R u57 Z2921 57),(R Z3959 u76 76)⟩,⟨Z773,(R u101 Z1895 101),(R Z3262 u123 123),Z4066⟩,⟨(R (R Z996 u28 28) u52 52),(R u107 Z2252 107),Z3566,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1338 u122 122),Z2594,Z3832⟩,⟨Z462,(R u94 Z1648 94),(R u57 Z3010 57),Z3980⟩,⟨(R u65 Z840 65),Z1958,Z3328,Z4090⟩,⟨(R Z1073 u69 69),Z2330,Z3620,(R Z1073 u69 69)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R Z1469 u30 30),Z2693,Z3880⟩,⟨Z605,(R u50 Z1732 50),(R u57 Z3117 57),Z4002⟩,⟨(R u50 Z880 50),(R u56 Z2031 56),Z3390,Z4118⟩,⟨(R u7 Z1146 7),Z2366,Z3689,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z336 7),(R (R u94 Z1551 94) u126 126),(R u56 Z2815 56),Z3937⟩,⟨Z700,(R (R Z1842 u44 44) u52 52),Z3230,Z4025⟩,⟨Z924,(R (R Z2140 u44 44) u58 58),Z3509,Z4161⟩,⟨(R u56 Z1195 56),(R Z2432 u79 79),Z3754,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 (R u91 Z1274 91) 121),(R u57 (R u50 Z2493 50) 57),Z3801⟩,⟨Z446,(R Z1603 u79 79),(R u57 Z2925 57),Z3964⟩,⟨Z777,(R u101 Z1901 101),Z3300,Z4070⟩,⟨Z1020,Z2260,Z3589,Z1020⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u91 Z1389 91) u123 123),Z2620,Z3855⟩,⟨Z486,(R u37 (R u1 Z1677 1) 37),Z3097,Z3985⟩,⟨Z859,(R u37 (R u7 Z1974 7) 37),Z3339,(R Z4098 u60 60)⟩,⟨Z1088,(R u62 Z2341 62),Z3645,Z1088⟩⟩,⟨⟨(R Z269 u5 5),(R u94 Z1527 94),(R u37 Z2716 37),(R Z3895 u76 76)⟩,⟨(R Z621 u5 5),Z1753,(R u121 Z3143 121),Z4008⟩,⟨(R u50 Z884 50),Z2055,Z3436,(R Z4126 u60 60)⟩,⟨(R u71 Z1169 71),(R Z2379 u126 126),Z3701,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1556,Z2847,(R Z3942 u76 76)⟩,⟨(R u7 Z719 7),Z1847,(R Z3234 u64 64),Z4033⟩,⟨(R u91 Z945 91),Z2161,Z3519,(R u91 Z945 91)⟩,⟨Z1199,(R (R Z2458 u44 44) u64 64),Z3758,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z2529 121),Z3823⟩,⟨Z453,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u57 Z2929 57) u58 58),Z3968⟩,⟨Z799,(R u37 Z1907 37),Z3317,Z4078⟩,⟨Z1028,Z2276,Z3612,Z1028⟩⟩,⟨⟨Z158,(R u91 Z1425 91),(R Z2641 u123 123),Z3868⟩,⟨(R (R Z567 u11 11) u28 28),(R u101 (R u65 Z1703 65) 101),(R (R Z3102 u122 122) u123 123),Z3989⟩,⟨Z869,(R u101 (R u71 Z2000 71) 101),Z3373,Z4104⟩,⟨(R (R Z1102 u30 30) u54 54),(R u62 Z2345 62),Z3654,(R (R Z1102 u30 30) u54 54)⟩⟩,⟨⟨Z293,(R u94 Z1532 94),(R u101 Z2740 101),Z3907⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R Z1791 u43 43),(R Z3155 u126 126),Z4016⟩,⟨Z895,(R u57 Z2074 57),Z3446,Z4133⟩,⟨Z1182,Z2392,Z3712,Z1182⟩⟩,⟨⟨(R u71 Z365 71),Z1568,(R u56 Z2869 56),(R Z3947 u76 76)⟩,⟨Z759,Z1868,Z3240,Z4054⟩,⟨(R u91 Z961 91),(R Z2168 u122 122),Z3528,(R u91 Z961 91)⟩,⟨Z1203,Z2464,Z3762,Z1203⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u94 Z1319 94),(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),Z3828⟩,⟨Z457,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2942 121),Z3973⟩,⟨(R (R Z807 u76 76) u79 79),(R u37 Z1914 37),Z3322,Z4084⟩,⟨(R Z1046 u5 5),(R u101 Z2310 101),Z3616,(R Z1046 u5 5)⟩⟩,⟨⟨Z164,Z1435,(R Z2646 u123 123),Z3876⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u50 Z1724 50),(R u62 (R u57 Z3110 57) 62),(R Z3996 u60 60)⟩,⟨Z876,(R u56 Z2025 56),Z3384,(R Z4111 u60 60)⟩,⟨(R u7 Z1137 7),Z2351,Z3665,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z322 71),(R u94 Z1540 94),(R u56 Z2807 56),Z3921⟩,⟨(R Z678 u30 30),Z1819,(R u62 (R (R (R Z3183 u30 30) u54 54) u58 58) 62),Z4021⟩,⟨Z907,(R u121 (R u107 Z2102 107) 121),Z3495,Z4148⟩,⟨(R u56 Z1189 56),(R u107 Z2409 107),Z3739,(R u56 Z1189 56)⟩⟩,⟨⟨Z386,(R Z1579 u27 27),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3951 u76 76)⟩,⟨Z768,(R u101 Z1889 101),Z3251,Z4060⟩,⟨(R (R Z992 u28 28) u52 52),(R u107 (R u75 Z2214 75) 107),Z3545,(R (R Z992 u28 28) u52 52)⟩,⟨Z1220,Z2482,Z3776,Z1220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296097 ok2296097)
