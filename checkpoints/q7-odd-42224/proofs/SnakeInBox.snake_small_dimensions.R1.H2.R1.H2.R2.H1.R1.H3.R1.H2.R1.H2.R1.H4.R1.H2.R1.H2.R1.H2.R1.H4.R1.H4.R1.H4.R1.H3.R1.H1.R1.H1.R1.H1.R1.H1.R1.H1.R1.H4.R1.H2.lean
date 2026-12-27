import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2479660 : Store4 := (node (node (node (node (node (lf 1335429) (lf 100617327796375) (lf 1062977070777794724) (lf 126459138850916)) (node (lf 117108525670533) (lf 117111747289221) (lf 59380607877168) (lf 117108525670533)) (node (lf 106113677910169) (lf 117112149942421) (lf 9445881518900173848766) (lf 106113677910169)) (node (lf 129204227498147) (lf 139103322218701) (lf 139648446742556) (lf 129204227498147))) (node (node (lf 13490004101) (lf 1126004372998013082) (lf 7047258185) (lf 13490004101)) (node (lf 1253401) (lf 128107668971721) (lf 1859763) (lf 1253401)) (node (lf 12013838499) (lf 9076798002144061571222) (lf 3195211) (lf 12013838499)) (node (lf 16040468655) (lf 123710025162911) (lf 116560312827956) (lf 16040468655))) (node (node (lf 11678236816) (lf 105015911309487) (lf 68726792478821) (lf 11678236816)) (node (lf 87421711769747) (lf 14027432133) (lf 8523833403) (lf 87421711769747)) (node (lf 15369347237) (lf 6376104027) (lf 1490998) (lf 15369347237)) (node (lf 1466419) (lf 141302345474209) (lf 109963645616186) (lf 1466419))) (node (node (lf 46732801155093) (lf 141300197744801) (lf 1067481769849749676) (lf 46732801155093)) (node (lf 12819112095) (lf 1728595) (lf 1153060609606910172) (lf 12819112095)) (node (lf 11208532105) (lf 53332555767837) (lf 109961363914776) (lf 11208532105)) (node (lf 3557179412) (lf 15772442787) (lf 117661166649416) (lf 3557179412)))) (node (node (node (lf 11074084997) (lf 855784546461073558) (lf 6980165730) (lf 11074084997)) (node (lf 7822122132367603810436) (lf 1026932878649892996) (lf 811091) (lf 7822122132367603810436)) (node (lf 106113677893785) (lf 990910679573217476) (lf 141304358772929) (lf 106113677893785)) (node (lf 1053944578930204834) (lf 121510330736797) (lf 105564659515436) (lf 1053944578930204834))) (node (node (lf 13490135177) (lf 69823350956091) (lf 15638257893) (lf 13490135177)) (node (lf 2147688468) (lf 8560262138234951729288) (lf 17114783959) (lf 2147688468)) (node (lf 8338730055520019054755) (lf 123709622509781) (lf 3195229) (lf 8338730055520019054755)) (node (lf 12819226791) (lf 1144037465621479582) (lf 138550545711156) (lf 12819226791))) (node (node (lf 11879587985) (lf 140200551866527) (lf 8389501005) (lf 11879587985)) (node (lf 120409073885339) (lf 15906480325) (lf 16980598971) (lf 120409073885339)) (node (lf 99517413499013) (lf 16846135515) (lf 1736788) (lf 99517413499013)) (node (lf 12282405043) (lf 9445746397716005191840) (lf 126456320278586) (lf 12282405043))) (node (node (lf 99516071190675) (lf 140750441922720) (lf 140203773485287) (lf 99516071190675)) (node (lf 14966579355) (lf 14698586323) (lf 140754468831452) (lf 14966579355)) (node (lf 15637733513) (lf 68725718556701) (lf 139648178307096) (lf 15637733513)) (node (lf 12148162724) (lf 486445941139456068) (lf 139651399532616) (lf 12148162724)))) (node (node (node (lf 13221601413) (lf 1107989974220062870) (lf 9076870067985174806694) (lf 13221601413)) (node (lf 100615985504407) (lf 15436677319) (lf 2056439) (lf 100615985504407)) (node (lf 123708011454621) (lf 990910679573102740) (lf 3187075) (lf 123708011454621)) (node (lf 130303739076749) (lf 9298167940976811278492) (lf 125355869110316) (lf 130303739076749))) (node (node (lf 95118293082253) (lf 106115691405487) (lf 16040960235) (lf 95118293082253)) (node (lf 119307817394327) (lf 1794253) (lf 16577650871) (lf 119307817394327)) (node (lf 160535408902181) (lf 119311441666201) (lf 3162479) (lf 160535408902181)) (node (lf 4362477613) (lf 53332555735073) (lf 109963377180726) (lf 4362477613))) (node (node (lf 10403094675) (lf 9371810785588483047582) (lf 68726792233005) (lf 10403094675)) (node (lf 1286173) (lf 15906480269) (lf 16846250171) (lf 1286173)) (node (lf 15503515811) (lf 14967070875) (lf 1884262) (lf 15503515811)) (node (lf 12550856883) (lf 1859683) (lf 116561118134336) (lf 12550856883))) (node (node (lf 117110136283283) (lf 1613893) (lf 131407344877742) (lf 117110136283283)) (node (lf 1318945) (lf 981902380739747986) (lf 69827176546366) (lf 1318945)) (node (lf 96768164659336) (lf 123709890978005) (lf 102265050841116) (lf 96768164659336)) (node (lf 12148048020) (lf 130307766132963) (lf 138552693194836) (lf 12148048020)))) (node (node (node (lf 7231862348606289805445) (lf 138001528610971) (lf 860263) (lf 7231862348606289805445)) (node (lf 118209782145171) (lf 6979977289) (lf 2056419) (lf 118209782145171)) (node (lf 123708011454609) (lf 712786) (lf 3178789) (lf 123708011454609)) (node (lf 1062944631225090188) (lf 1576312652513886294) (lf 100067638165556) (lf 1062944631225090188))) (node (node (lf 918828892453707908) (lf 106115691372703) (lf 15772442795) (lf 918828892453707908)) (node (lf 972861642219094152) (lf 5436448837) (lf 8389615707) (lf 972861642219094152)) (node (lf 99517413499043) (lf 123709622395033) (lf 1245208) (lf 99517413499043)) (node (lf 12953460909) (lf 123710025212113) (lf 125356540198966) (lf 12953460909))) (node (node (lf 7748434236364146507923) (lf 4362584096) (lf 139104127590605) (lf 7748434236364146507923)) (node (lf 990878240020267148) (lf 123709085556881) (lf 8389607532) (lf 990878240020267148)) (node (lf 127005875298467) (lf 1810525) (lf 94568200896536) (lf 127005875298467)) (node (lf 12550824083) (lf 15772459235) (lf 126456722931776) (lf 12550824083))) (node (node (lf 99516071190661) (lf 125908377215173) (lf 60480388137040) (lf 99516071190661)) (node (lf 53330676293657) (lf 50583239688212) (lf 9445881521099734106334) (lf 53330676293657)) (node (lf 127555161325704) (lf 139103053766813) (lf 117658213859356) (lf 127555161325704)) (node (lf 450610) (lf 1062977070778040516) (lf 126458199326806) (lf 450610))))) (node (node (node (node (lf 1335443) (lf 105015642742935) (lf 1892455) (lf 138553766936676)) (node (lf 117110136348821) (lf 125907840311429) (lf 1007715) (lf 117110136348821)) (node (lf 123705863954585) (lf 121510599237829) (lf 9408965512754617893054) (lf 123705863954585)) (node (lf 129205167038635) (lf 123709890863261) (lf 98967589650476) (lf 129205167038635))) (node (node (lf 10268844169) (lf 1126002723126591642) (lf 7047258185) (lf 10268844169)) (node (lf 2147688468) (lf 8560262142083443769540) (lf 1728691) (lf 2147688468)) (node (lf 11476983971) (lf 9076770979996205891734) (lf 3244363) (lf 11476983971)) (node (lf 11745452199) (lf 140202833862815) (lf 117659824472116) (lf 11745452199))) (node (node (lf 10805715085) (lf 105015911309471) (lf 68726792478765) (lf 10805715085)) (node (lf 102815008792731) (lf 14832771277) (lf 17114833147) (lf 102815008792731)) (node (lf 12148056197) (lf 6241869907) (lf 1523770) (lf 12148056197)) (node (lf 3691421747) (lf 141302345441489) (lf 116560715481146) (lf 3691421747))) (node (node (lf 46732801187861) (lf 141300197630113) (lf 1957999) (lf 46732801187861)) (node (lf 14966595743) (lf 5839167571) (lf 140754468946156) (lf 14966595743)) (node (lf 15637733541) (lf 68725987057741) (lf 116558433779736) (lf 15637733541)) (node (lf 29140413874196) (lf 1053968771944571042) (lf 125357748158536) (lf 29140413874196)))) (node (node (node (lf 13221568645) (lf 1107989974220161190) (lf 7382827111) (lf 13221568645)) (node (lf 7822230220957683957892) (lf 1026937276964839556) (lf 811059) (lf 7822230220957683957892)) (node (lf 123705863938201) (lf 990910679573217428) (lf 141304224555201) (lf 123705863938201)) (node (lf 1053944579064422562) (lf 139103053717661) (lf 109962706092076) (lf 1053944579064422562))) (node (node (lf 900803498022609028) (lf 69823350956087) (lf 15638257865) (lf 900803498022609028)) (node (lf 88520954929301) (lf 8560262142083443769480) (lf 17114783927) (lf 88520954929301)) (node (lf 1351717) (lf 119311441764553) (lf 3277149) (lf 1351717)) (node (lf 16040583343) (lf 1144036915530088606) (lf 139650057355316) (lf 16040583343))) (node (node (lf 14027071633) (lf 140200551833775) (lf 8389500973) (lf 14027071633)) (node (lf 981871590655615122) (lf 13758931085) (lf 17114816747) (lf 981871590655615122)) (node (lf 125906229502117) (lf 14832853147) (lf 1753174) (lf 125906229502117)) (node (lf 12550840499) (lf 9445746397716005126304) (lf 138550948364346) (lf 12550840499))) (node (node (lf 117108257235091) (lf 1153027620231053472) (lf 140203773485231) (lf 117108257235091)) (node (lf 12819095703) (lf 14295916691) (lf 2089087) (lf 12819095703)) (node (lf 11879620745) (lf 68725718491165) (lf 94568469331996) (lf 11879620745)) (node (lf 12148162708) (lf 486445941139456036) (lf 117661971955796) (lf 12148162708)))) (node (node (node (lf 11074183301) (lf 9076653868811560468630) (lf 1908841) (lf 11074183301)) (node (lf 118208171548823) (lf 15436792007) (lf 2023651) (lf 118208171548823)) (node (lf 106113677861009) (lf 1761367) (lf 3285391) (lf 106113677861009)) (node (lf 792728653582860428) (lf 1826911) (lf 126455380754476) (lf 792728653582860428))) (node (node (lf 95118293049477) (lf 106115691405471) (lf 15906726059) (lf 95118293049477)) (node (lf 119307280507017) (lf 1925325) (lf 2056315) (lf 119307280507017)) (node (lf 11611185315) (lf 123709622493385) (lf 3252619) (lf 11611185315)) (node (lf 11879702701) (lf 53332622934048) (lf 116560447045686) (lf 11879702701))) (node (node (lf 12013707411) (lf 1581121) (lf 139104127639781) (lf 12013707411)) (node (lf 18143888236565) (lf 1712209) (lf 16846119099) (lf 18143888236565)) (node (lf 12282355879) (lf 14698569883) (lf 2064508) (lf 12282355879)) (node (lf 12282388643) (lf 6913040483) (lf 117660629778496) (lf 12282388643))) (node (node (lf 86321931657349) (lf 55531042054213) (lf 139654017663150) (lf 86321931657349)) (node (lf 35736342732825) (lf 1744981) (lf 69827176415294) (lf 35736342732825)) (node (lf 127555161342116) (lf 139103322218715) (lf 105563585773596) (lf 127555161342116)) (node (lf 1499191) (lf 128108474425541) (lf 139652204838996) (lf 1499191)))) (node (node (node (lf 9731907717) (lf 855786745484361882) (lf 7047274569) (lf 9731907717)) (node (lf 118209782210711) (lf 57179973951556) (lf 2056403) (lf 118209782210711)) (node (lf 8265006124671624773776) (lf 770135) (lf 3227941) (lf 8265006124671624773776)) (node (lf 1062946280693858444) (lf 123710025195735) (lf 102266661453876) (lf 1062946280693858444))) (node (node (lf 1302673) (lf 140200686117047) (lf 9224444023324234498218) (lf 1302673)) (node (lf 972865490711134344) (lf 6241787981) (lf 8389615675) (lf 972865490711134344)) (node (lf 125905692565667) (lf 1008925627905638600) (lf 1277980) (lf 125905692565667)) (node (lf 11879686289) (lf 123710025212065) (lf 126456051843126) (lf 11879686289))) (node (node (lf 1220629) (lf 35738289045536) (lf 139104127590573) (lf 1220629)) (node (lf 990879889489035404) (lf 123709085524113) (lf 8389607516) (lf 990879889489035404)) (node (lf 127005875364007) (lf 68725987057755) (lf 98966247473176) (lf 127005875364007)) (node (lf 6863008549520194945170) (lf 15369789603) (lf 138551351017536) (lf 6863008549520194945170))) (node (node (lf 117108257235077) (lf 117111478853765) (lf 60480388137008) (lf 117108257235077)) (node (lf 88521357631641) (lf 121510599237843) (lf 9445881521099734106302) (lf 88521357631641)) (node (lf 1400875) (lf 123709890928845) (lf 125354795368476) (lf 1400875)) (node (lf 507959) (lf 1062977070778040484) (lf 138552827412566) (lf 507959))))) (node (node (node (node (lf 10872832132) (lf 135802505322663) (lf 60480119693410) (lf 139653278580836)) (node (lf 117110136283269) (lf 125908377182341) (lf 1007699) (lf 117110136283269)) (node (lf 123708011454623) (lf 119311307415701) (lf 141304359002337) (lf 123708011454623)) (node (lf 837765199746654370) (lf 139103322218653) (lf 100067101294636) (lf 837765199746654370))) (node (node (lf 110511187435657) (lf 1564735) (lf 860233) (lf 110511187435657)) (node (lf 204820) (lf 7969930299079227113608) (lf 1126035161941164210) (lf 204820)) (node (lf 15235080355) (lf 9076798002144061472918) (lf 3260747) (lf 15235080355)) (node (lf 12819226795) (lf 140202699579551) (lf 125356405981236) (lf 12819226795))) (node (node (lf 10805715081) (lf 140200551866551) (lf 8389501029) (lf 10805715081)) (node (lf 102814874558611) (lf 15906513101) (lf 16980599019) (lf 102814874558611)) (node (lf 15369412773) (lf 14967087323) (lf 1572928) (lf 15369412773)) (node (lf 3959857203) (lf 141302345441441) (lf 117660227125306) (lf 3959857203))) (node (node (lf 1243039678521868309) (lf 106115624206496) (lf 8523735143) (lf 1243039678521868309)) (node (lf 10671579287) (lf 6107603027) (lf 140754468946140) (lf 10671579287)) (node (lf 11879637129) (lf 68725987057693) (lf 117657945423896) (lf 11879637129)) (node (lf 29140413874196) (lf 1876069) (lf 126457259802696) (lf 29140413874196)))) (node (node (node (lf 10000375941) (lf 1107989974220161174) (lf 9076870068535266394278) (lf 10000375941)) (node (lf 100615582834835) (lf 127008023060679) (lf 679987) (lf 100615582834835)) (node (lf 106113677893777) (lf 972894631594852500) (lf 141304291885280) (lf 106113677893777)) (node (lf 1417261) (lf 139103053652125) (lf 116559775957036) (lf 1417261))) (node (node (lf 147339658625037) (lf 69823216705591) (lf 15638241481) (lf 147339658625037)) (node (lf 119307280507029) (lf 8560262142083443753096) (lf 16577781975) (lf 119307280507029)) (node (lf 55528894341157) (lf 119311441764505) (lf 3211615) (lf 55528894341157)) (node (lf 8781505959783715651750) (lf 1843297) (lf 102266795671606) (lf 8781505959783715651750))) (node (node (lf 7674638256168252833928) (lf 140200551833759) (lf 7315497005) (lf 7674638256168252833928)) (node (lf 981886983952629915) (lf 15906611405) (lf 17114816731) (lf 981886983952629915)) (node (lf 125906229436549) (lf 14967070931) (lf 1835104) (lf 125906229436549)) (node (lf 12148170915) (lf 9445746397715736690848) (lf 139650460008506) (lf 12148170915))) (node (node (lf 99516339626131) (lf 1153027620231053472) (lf 140203773452463) (lf 99516339626131)) (node (lf 14966579351) (lf 14698602707) (lf 69826438225983) (lf 14966579351)) (node (lf 15637815461) (lf 105180088500219139439820828) (lf 98966515908636) (lf 15637815461)) (node (lf 99517749035156) (lf 468429893160960036) (lf 125358553464916) (lf 99517749035156)))) (node (node (node (lf 13221666949) (lf 1531963) (lf 7047274597) (lf 13221666949)) (node (lf 118209782161559) (lf 1646665) (lf 2023635) (lf 118209782161559)) (node (lf 123705863905425) (lf 6308946002) (lf 3326221) (lf 123705863905425)) (node (lf 1062946280693907620) (lf 69825498701911) (lf 138550008840236) (lf 1062946280693907620))) (node (node (lf 112711552966797) (lf 140200686117051) (lf 16846282987) (lf 112711552966797)) (node (lf 720660063086346376) (lf 1925339) (lf 8523849851) (lf 720660063086346376)) (node (lf 12148056227) (lf 123709622493337) (lf 3187075) (lf 12148056227)) (node (lf 106114751783085) (lf 53332622835744) (lf 117659958689846) (lf 106114751783085))) (node (node (lf 14161191059) (lf 35738356162593) (lf 130307900350637) (lf 14161191059)) (node (lf 990879889489084564) (lf 6510223437) (lf 2072701) (lf 990879889489084564)) (node (lf 15503581351) (lf 16846119067) (lf 2080894) (lf 15503581351)) (node (lf 12282388627) (lf 7181475939) (lf 123158187999296) (lf 12282388627))) (node (node (lf 99516339658901) (lf 117111747322053) (lf 139654017630382) (lf 99516339658901)) (node (lf 53328528777241) (lf 50583239802900) (lf 69826371108926) (lf 53328528777241)) (node (lf 127554490237064) (lf 139103053766869) (lf 109961632350236) (lf 127554490237064)) (node (lf 4161200178) (lf 125909316706469) (lf 123159664394326) (lf 4161200178)))) (node (node (node (lf 10268778629) (lf 1126004372998078634) (lf 7047274569) (lf 10268778629)) (node (lf 819742003801809042) (lf 128107668906183) (lf 2056371) (lf 819742003801809042)) (node (lf 11208532131) (lf 9076798002144061571270) (lf 3350935) (lf 11208532131)) (node (lf 11879702695) (lf 140202833862875) (lf 105565196386356) (lf 11879702695))) (node (node (lf 1433745) (lf 140200686117039) (lf 1941613) (lf 1433745)) (node (lf 972865490711117960) (lf 6241755205) (lf 8523833451) (lf 972865490711117960)) (node (lf 12148121765) (lf 1008925627771322520) (lf 1409068) (lf 12148121765)) (node (lf 106114751766673) (lf 123709890961617) (lf 138550679928886) (lf 106114751766673))) (node (node (lf 29139004497941) (lf 4362469408) (lf 130307497500845) (lf 29139004497941)) (node (lf 10805829787) (lf 123159329734856) (lf 68727664902236) (lf 10805829787)) (node (lf 1035927981531652258) (lf 68725718605909) (lf 100065759117336) (lf 1035927981531652258)) (node (lf 1482805) (lf 15772475619) (lf 139650862661696) (lf 1482805))) (node (node (lf 117110136316053) (lf 125907571875973) (lf 60480387940400) (lf 117110136316053)) (node (lf 106113677910173) (lf 119311307530437) (lf 9445881521099733975230) (lf 106113677910173)) (node (lf 102816082665643) (lf 139103322218709) (lf 126454307012636) (lf 102816082665643)) (node (lf 105015642841255) (lf 1044961022799544484) (lf 139652339056726) (lf 105015642841255))))) (node (node (node (node (lf 10000343173) (lf 135801968320663) (lf 60480119693410) (lf 139654889193596)) (node (lf 6641530511650192507012) (lf 954875284611965060) (lf 1007667) (lf 6641530511650192507012)) (node (lf 88521223381137) (lf 121510330671253) (lf 141304359002305) (lf 88521223381137)) (node (lf 1053937981860438178) (lf 139103053717709) (lf 102266124582956) (lf 1053937981860438178))) (node (node (lf 13490069641) (lf 35738356244535) (lf 128108608659657) (lf 13490069641)) (node (lf 262169) (lf 8560226109437932765320) (lf 17114783975) (lf 262169)) (node (lf 15235113123) (lf 9076798001593970114710) (lf 3342667) (lf 15235113123)) (node (lf 16040452267) (lf 1008928926708973726) (lf 126455917625396) (lf 16040452267))) (node (node (lf 11879456905) (lf 140200551866543) (lf 7315693613) (lf 11879456905)) (node (lf 120407060603027) (lf 14832738501) (lf 16980599003) (lf 120407060603027)) (node (lf 15369281669) (lf 14832853203) (lf 1638472) (lf 15369281669)) (node (lf 3959873587) (lf 8302034753247350751392) (lf 125356808634426) (lf 3959873587))) (node (node (lf 86321931657363) (lf 140750441922736) (lf 1648386740300103782) (lf 86321931657363)) (node (lf 12819095707) (lf 14430150867) (lf 139105000063196) (lf 12819095707)) (node (lf 15637815463) (lf 68725718556749) (lf 138548666662936) (lf 15637815463)) (node (lf 3557064724) (lf 59930162520101) (lf 138551887888456) (lf 3557064724)))) (node (node (node (lf 11074117765) (lf 1107986125593821334) (lf 9076843046387410583718) (lf 11074117765)) (node (lf 118207768879251) (lf 14362935495) (lf 67076786634802) (lf 118207768879251)) (node (lf 123705863938193) (lf 990909030104334484) (lf 141304291655872) (lf 123705863938193)) (node (lf 486415151055323148) (lf 8265136760400524181660) (lf 117659287601196) (lf 486415151055323148))) (node (node (lf 86321394720901) (lf 106115691405495) (lf 128108541542600) (lf 86321394720901)) (node (lf 88520954929289) (lf 181426532859980) (lf 16577781943) (lf 88520954929289)) (node (lf 160532187676709) (lf 123709622509721) (lf 3277151) (lf 160532187676709)) (node (lf 1450033) (lf 53332690051105) (lf 105565330604086) (lf 1450033))) (node (node (lf 10134659219) (lf 9371810785588751483038) (lf 68726792429613) (lf 10134659219)) (node (lf 981886983952621714) (lf 14832738445) (lf 17114816699) (lf 981886983952621714)) (node (lf 12282290339) (lf 16846151899) (lf 1867876) (lf 12282290339)) (node (lf 12148170899) (lf 9445746396616225063072) (lf 109964048269376) (lf 12148170899))) (node (node (lf 117108525670547) (lf 140750441808032) (lf 139654017663206) (lf 117108525670547)) (node (lf 14966841503) (lf 14430134419) (lf 69827176546398) (lf 14966841503)) (node (lf 15637717129) (lf 105181121531399715726917660) (lf 100066027552796) (lf 15637717129)) (node (lf 99517749035156) (lf 486445941139210276) (lf 126458065109076) (lf 99517749035156)))) (node (node (node (lf 13221798021) (lf 549473243359494170) (lf 7047274597) (lf 13221798021)) (node (lf 100615985488019) (lf 6979919940) (lf 2023603) (lf 100615985488019)) (node (lf 123708011454617) (lf 6308946002) (lf 3227925) (lf 123708011454617)) (node (lf 1062946280693907596) (lf 69825364451415) (lf 139649520484396) (lf 1062946280693907596))) (node (node (lf 918820095555379332) (lf 106115691372719) (lf 16040943787) (lf 918820095555379332)) (node (lf 972865490711134356) (lf 15705260236) (lf 8389615723) (lf 972865490711134356)) (node (lf 15369281699) (lf 119311307448473) (lf 3219847) (lf 15369281699)) (node (lf 12953460911) (lf 53332488618016) (lf 123157516910646) (lf 12953460911))) (node (node (lf 10403111059) (lf 4362584112) (lf 139104127639725) (lf 10403111059)) (node (lf 990879889489084556) (lf 6510223433) (lf 68727664902236) (lf 990879889489084556)) (node (lf 15503646887) (lf 9224371956933029675162) (lf 85772107743256) (lf 15503646887)) (node (lf 12550824099) (lf 15504023779) (lf 125357211287616) (lf 12550824099))) (node (node (lf 117108525703317) (lf 125907840344261) (lf 7449976881) (lf 117108525703317)) (node (lf 53330676293661) (lf 46734747664404) (lf 141304358756543) (lf 53330676293661)) (node (lf 127555161342088) (lf 121510733455517) (lf 116558702215196) (lf 127555161342088)) (node (lf 4161200178) (lf 130307766132901) (lf 125358687682646) (lf 4161200178)))) (node (node (node (lf 110511187370117) (lf 1126004372998078618) (lf 860261) (lf 110511187370117)) (node (lf 963857191877664914) (lf 128107132035269) (lf 1859795) (lf 963857191877664914)) (node (lf 11476967587) (lf 8191327264458147414166) (lf 3162443) (lf 11476967587)) (node (lf 12819243183) (lf 140202833862871) (lf 109963242962996) (lf 12819243183))) (node (node (lf 1433759) (lf 140200686117023) (lf 8389501035) (lf 1433759)) (node (lf 1269787) (lf 7315628109) (lf 8523833435) (lf 1269787)) (node (lf 11611185285) (lf 1794139) (lf 1474612) (lf 11611185285)) (node (lf 12953460881) (lf 141302345474257) (lf 105565599039546) (lf 12953460881))) (node (node (lf 46731190542357) (lf 141300197744817) (lf 139104127393965) (lf 46731190542357)) (node (lf 10805829783) (lf 123159329734800) (lf 8389492828) (lf 10805829783)) (node (lf 11879637157) (lf 68725987057749) (lf 102264782405656) (lf 11879637157)) (node (lf 3557179428) (lf 15504007331) (lf 116561655005256) (lf 3557179428))) (node (node (lf 99516339626117) (lf 125908377247941) (lf 60480119504944) (lf 99516339626117)) (node (lf 123705863954589) (lf 121510330785941) (lf 9445881521099197104318) (lf 123705863954589)) (node (lf 102815948431523) (lf 123709890928797) (lf 138548935098396) (lf 102815948431523)) (node (lf 105015642841239) (lf 1062975421309026468) (lf 139653010145376) (lf 105015642841239))))))
set_option maxRecDepth 524288 in
private def p2479660 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6e413247bd82fe1ef415b47ad83b21eb415b4689863e0c8425682908a6f0b34164830e809b006c0264535892e1a22299c1d704451476251830e8a2b147428a451b8a66146a28bc5330a2d148629b85208a5314dc29445318a6a14c2369c1d10da51b9619b86e48dc7105c37146c783a21b1a36bc1c70dad04e60e681388db7119436d45c98b9210742e047cf80c218b23e6c3d707f51f2e00d81708f8b10f43e247c980b603523e3c46509e106060c081948f8b0d7c26b450d8c5a150a0cfc3ad0a190126024819e8d6b06ec35a47c389160faa3e0c09904191ece1b487b28f7f05fc10e47bd89a208723ddc01d01751ee6258809b04191ede24e84fc8f6b0b3416781968f2f1e5c27e8153093a082a3d9c0630f091ec604a831e8f5f07443d6c4d10306087226ec4b509b91eae03186228f53008c05a464385c6190a3d3c13f00091df60958624864b08943be431f863e1254192477d838607da110c0610f0907d611281f48437088424e821a86970e543be434986920d2c10f47a589a20ada3d1c3590f0d1e86106820b01221a9a3cfc15304151e76009808a8bcb106421285e4868f0d1c1a2831c8f3700a405e4799847208dc0204675837e19d23cbc4ab09fe13f424e84350416055c238424d849609340204795812a02ea280c023009913fe280849109fd1e4e03187388f230f641fd478f85c60c623c6c00b02e11e2e16b84808dfb008437e47898896137a3c3c4b509b5196603086588f0b1b540f04783826605fc0c9478182fe04a23bfc02702ed1df625a84f28ef700c408380da8ef3055c01481768eef0c8c19282ed07511dd60dc82668ee7018c32cc65903c11dc625d852786ca136a157c527055d1dbe05485808edb072c0f7476b83861da603081e08ecf070c0fc4765892a0c223b1c2e706560c2a33dc20f041a06a433d4761841205840f6475f894607ba3aec1c903d91d6e07880a681530174054475980b602a23abc44509bd1d56248820a8ea701cc3a8c06700091d3e1af82f48e9b121417a474b85ae0a6a32cc48d05e906f60a78658836b06f40da80408e9303d41db473b83621cea3a3c711061d1d1603e81ea8e87020c0f5474184e20a5a39fc05d0c591cf607987188e7703dc12e473985c60bd239bc14503d11cd616583fe8e670b5c1db473189861552291c523055d1cbe24e81e88e5b0254191472b84e610841f7472981f2028a067c057019d1c9e03187268ce309cc338472786c21c9613982f88e4709c417c47218212036a38fc499085a0fea0f1c12b03c51c7604c820e8e37025410647198362097238bc0af02e11c5622f84e88e27053c105471180b60782292c52b0a270abc28985248317068c091818a819f0394067470f84fa0ff2386c48307d51c2637881470e111c2e0e4820e8e1305d41fd83fd0592002c143429985ae0a62383c095041d1c16225861c8deb0dd437a470383a208bc10f4701822606fc13646ff888a136237ec14702e91bee07186f98092010237bc27f06111bd6174830e8de70f5c13c842707f91bc60a3828507f91bbe04880408ddb03c412c46eb85d20c22374c3d907f11b9e03d830c8dcb007c13d82a88a3f01240d080408a23144428f82ae89eb11941ca84f48dc70f4c1f546e1852610ac14746df896a1362074c0e906a20ea236ec2e3062d1b6e1e984068db3121c27946d7845a07da36ac48709b51b4e36380410da3030c121821e8d8f05f436346cf84f20fe2366c46508f11b2e24c84e68d9312c410645218a420aba363c24104391b160e481ea8d8712ac10646c1848e092402046bf8a0a1af61cf84a909f919060e986408d7705fc111468b83a2030c121868a83cb07140f24233846208ca35cc39509e51ade10f82230d43038435046b583660102359c24504191ac603681ea8d5f07ac0f4806d0c311ab626284c7056d1aae0bb811d02f11aa6117820c8d4f054c02046a583b21a8e0eb80048d430694020469f826e05d234ec45b07f504e609c81e88d37055c0ba46998986138234bc06903d91a5614684ad06451a4e25a844f09b11a461b4868f8976136a346c48509b51a2e10686898922087a343c27907f91a160a781d3041d1a0e11d84ab09f51a060e481e8846708cc020467982a619e411b867f892e084233ec14f03a608220cfc19f0cf703840204679846e082233bc1b702a605da33ac1b7008119ce09a81e88cbf127c1ed865f061919c617182f68cdf0da426f466d851a103a335c1cf0cd301a40f54667837204f40b843ed87a60fb2332c45b09c5198e19b806b017119860e581e88cbf01ac002465d85d6016232dc07d092e07aa32cc20b041e03ac04f42fd893e0bf41fe46578716139232ac2e70645194e0e7807103d519461b0864f81ee0eca326c0710c31192e26484a48c930f5c214840c8c8f073c0e680048c8b039402b809c8c870e5418b464183aa001231fc2e7064118f61c584e68c770b9c18e4639887a136231bc06b05d60c2a31ac36909b518ce171863186d20bd2317c07d03e118b60e281e08c5705140f64629844e03dc12c4627838a077a312c1c303bd188e0e181e08c430dd430fc387056d187625d84d88c3704f40f44619826a185e0a180048c2b047c0024613871a0ada308c2790611183e20f84190c011836113860b8362095a304c1e903d601a403c81350009) (q (ReplayFast.packedGroup 6 0x72439b48c389761bfa1b5c44906d6137a3c1c44b09b119b6105866d04111e0608482648edb12143f847438992139a384c2eb00091b060e587428d7701e40f846b5811a083a1f0c4b10e35088e09e876c8333016c09581f0832312c431d40eb81d60904020417f83221e0c0bf81910332075c1f080c30436088c0248181059a035a0ccc17f032204cc0cc419180021aec01a81910e1114ce0a8878087c31ad43c142518992195a0d4c455118506460bf80010d76075c01a8031056e08cc36083e10a66134407386d304a206a40d581910875230e22e82b691831f1c2d348bf89c60b3427248bd839607aa35dc0c909a61a9435d46b181a21ac245dc3850e62139242ec27310b914ce2688532917305f40c948b789a6032410f48b5800a226e0e681ea834b181411585b8825303ac1058129034a093a3c0c1d707be04cc3c04881893e0fe23e5c35f0f0d1ef60a388808e13075c3de46fd8dfa1c2209dc455027506ee0dd87ca8403125c1004885885a2212447c4ab111d1cb6258872c8e3b12c438e47358962226a0c0c4d10e6904ee09d81809167036c06a8033018a0012458c4930fb122be03c814303d922b60c18222915709e4186488b88ae138a41ac44b1121106e20d883506312206216827d11162204200482382ae12bc411486b837e21aa44fc45b0335221e11781d104151f2e09f87ca8cdb12c4072440f885612bc0ab828d0cda103c0df81b7113d0a76193829d064119b60ab842b110e19b237ec42d0df9221e250849302ae10ac44348a9885a0fe2374c279085a1ba2453c081114b01bc00248238852208a451c4c508a6138a450c2250fcd08062518201064d227e25080478f321ee4020402b808e00ac0ba424183a2054c120820a913b0e34274401b837e006c0bc4483883606f62328482800f0004003883b002a05e41fe819d07ae0572001c0030379200e401832691370bbc04c83269133031406c482f872a20ba18ac485062903ae10780eb04150a1e00a8286825b111c09686e2912f075404f475f85d618643af489587120ddc15b4893861a0c2c163828891230d9426f488f82a6092c105400982e600240bb41bd83a606f2389c1d30e25223624f830e901f203c18c488b804209f4153488988961b7a072c05701c9221e1058177004e1e62442c0211107051c0bc4881858a0b7a43fc43d0dbd21f60f881eb026a20260a1880890f70014339c1cd0ce521e603f887a88fb118c23e463180be18c233fc4c90cfd205e2b786b18d6221e40e68005102e21ee0a181f090f315bc35881e903d604d440b48778ba606c42c748758bb206c42c94873845a1f92038c30b00e20012438c22f04cd21be22286e290db07543cc8041012e0832435c02702f10396072809e90d30e7426684fc82b3074c0ac820e90cf074c002404782e6011c0ba486580c601742b14527896a149a38ec1d50e39218e0a38861826e001237cc6050bd217cc39385aa8cff072c10f42098cfe0822241c395080a120c27740dd81ba1be239ac4d3056d06a60d281a902510b46168873489af1d3426b4441896e110426c485f825a1eda42ec2f709120fa242dc49b061d08460df81b70f320104048821090b302343314655812a12c4196865490af0d9402e878490ab04b422781df10a7121c26c481f895e207a3b9c3610ee5214604880ba909f055c257820a909b00a40bc484b821a03f402040e3847612ac134826701c6147a421c84309b121264078314888712dc22184d88e9f111436f422186be0882346c35f0d1a1d3a423c48d0631211603b8310901b161c2b8813d10190d6e1ad84b909b5210e24183e88f6f1f0c0ef40e381be038c3db48418256079a41fc271061d20f621f84b709b120ee003801302e913de04a872d063e128c27b820c8db7105436d483986be137a3dbc7b704190276027809c906f1f1c2418404829304f409c814903e2073c3bbc07900090c8e18f83230eee128c07787b8829307a40a481390cd200121dac2d70769096e0d8825a906b1224202483387ba1292005c07b061a002c05c483186ea0c2a373c27b0dcd20be18b84850d7120b6263837509c91f763ee8586905706fc1374829888e161a413c28500261002412c071010a0012411c3d7081d1efe19b830c8247068c091418783ae1efa091c123030d208609e86608d530744354481f8f32082c106815b0ddd207613c83fd093e0c3240dc39509dd20662b586b10009205e17c856e902b0be42ba481381320bbc34a481186d21e1a1eac3d507d1203e2448408901b07a40f881cf039a0be2292c22d09e10db6292836c8d8708ec361480b86ce112426b4809839e0012403c1f90a81201607a80a290070e4c27948018fba16223ffc7e10b051ff607980a28a571ff429542f980fe001215cc2bb05720be23fec2f5057a0bda295c5130a560dba3fbc7f707311fee2d585070b391fe622d84e68fef0b941a082f48d971b2c1ff47f5845213ca3f9c2290fc91fc623284ee8fdf131422984e68fdb11643f5c453056d1fa626082290d711f9e26086b8829b053438747e589821f1a0a5c14b03d106860d084708fc70f4c20447e188be1f2622b82b6817f02fc3e447df888e1caa358c1cf0d611f7627284e9098a131c22f82b68fb706c424047d987fa0fec16482868faf126c18547d5804601023e9c22f0fa3) (ReplayFast.packedGroup 6 0x492300c029012a02ec1068209094619040a983210df622121fac42d0052025405d81d109921c6c33d8049009622140bc82ad01160fd402a84a48bf302b414883230cf90de61ca84f2803302b41bc80190a9d0ece04a801f0d0a239200cc0290bca10b40178005076601cc14980188bcb023403380b887671d4c00f4379815a0a4419183790bee180424185e286f30de422d850f0c250de605682910646143c1bc80770716211418587d705d2138422988da86f317942fc8379076617ba1bcc50f06f2120c3f485c086f3132447e88bf09c60de43f545f98bc217e443b8465118d184e33284e9098a131c30945758afa120c2ba4323812a0c8a36cc17f00091ae603b838b0fae23f2353c6b90bdd192e1b08738803f12c404a83230d1602e400f8290824b0744258809505ce232c00281250c95007e00f86408d1712c404a80b9016e011433d45d587161f5c27340ad815a15522e8c41d101d093e0968596823724142d140e181c2046c12744ed8c3207a2205c4c109e102b6056854c803309f400c87bc852f13b420540ad852e02b21d7c7870bf50a5e362867302b103ee03c81ec815b02b42a240e9803a01cc35340ad81d202b407d83af0eda0a5a1d7c331066e17ac2f785f1072a12d43f8429781f603a40568291052e0cec27983950db217ec03b8787075e233412c85c5044a1d7434582e0852f0a5c2e883930ba903ee07d876d812a19f218bc3950eda0c5a33ec4f3072a152a07dc0e901f60cdc2a440fb81d203ec33e86d9872a0a5c2a5467d81f60e541c980ad0522152c2e8c4b1064e1a1425187530ba103ee07480fb052e13ca32ec2290a85195e20e88488b931b640f044f38636152a14bc32d0aee03dc46682590b86089438d40fb815a0a4407485d5067601dc1c5875d0cae03ec0ea865d01820b8411284f3098220bc2e240fb80ee1d7414b80b501e203ec46682e10b8a08944174297803a001433e8685044a1254279830f098209c42e085c9052d195e264850f0cad1d76011810701691756258832d0d0a1d4c2e881d10baa170a392c7cb0bf51a9e05a85dd81f623a2074c0e9066224021d9c6430bf10b86353820881d30bcc19d8095096202b42ee80e900b60ecc0e882e10452166c3b9857087670bcc05685dd01d2016c19d80950962083411282e185220b8417a83610ada078412c83af0db10b861708485100503a605685dd05e60cec04a84b1052203a425181d503a60744193839307660d840028571003a08a437640e985e60cec04a84b1041a083c0a78225015a0a440748005003a1bb637680b48d73169c3b9857c8bbb0bcc19d80950bba019c03988670962083c0a780048bbb0bcc19d8095052217440ea81d3000a007405a80f1020e03ec020815311d608222eac4c10fe90ece1d980f11205174604a84b1041e23ec074814f120509462bb85270be102ce1bc80d4815b12bc05981570e16023430c84af02ae1c2c056875c82b301a43bb40b3816616742ee85d502b215cc128834a8b130d843c9434b9212174a128c157095e02541968331041e17442e786fd06c2018c39285d682b302cc2ea85dd02b2174c12885bf09821ae2128c0b30baa17740ac85d3072a055c25781d1041608942878251066e1b742e8415982ae12bc04a832d06621c74478820f02b217442e780050dfa01cc00e85d7016a01240b8812b027e1f7c2c442518ba6175419d82510696176a059c0b30a99034e0e284c10452233431680d3042d02ce05985ab11c6168c484c3950629241632185a091c7055c2578095065a0cc438e820f02b216842cf80050dfa238c2d2841304e50c5618a86b88167155448280b3120f152c3f485428d730e540ab84af0d7213bc11284630416128420840b3895e055c0e888cb041602cc1128257035e05c409581df090e1ae42a5490582ae12bc04a871d11e2083c0ac8225038209640f080f100b6240e05a801d000924063c7854a91ff1dcc3e5857e91fb143c27246d387520c9a0acc4af02b1086626484e282b7030c25781d10da6010410c815b041523ee05881070cf503a6177809900b203a439a412982ae07241ef8135025120ce2628832874b1c041d284fc8e97161c02081bb0009002e04a832d0016001237ec4a102ae1bf4320427384e61d2a47cc01507f923de0ab88e30c82083a47ac15704210e961d2804091e7055c108817691270074014889291e3055c10448ef804602ea476c11302020102475c22504b11a760a0869c8fab02dc05e80930fa923a6083804091cf11b4208484587162112472c07300091a7e12687a0805f053c34f4019828e00bc00c411b807a046a012c025020e02f2471c01d02ae082410780091076012405a46fd88521bf2370c01d0f7602e4024801302e1104620886e10819038e28384c301c500260ab80090c81238621483d70de2190425248df884a107c2f1489585e6188444a48dd85de129246dc27f056d23661c384590d31235e13f845d08011ace0e886b28d0709ec18840e381c61a0a142c2850009234617388d085030a0418846a388521a8a46ac309002a0c2a351c3d710c61bf4015405380a61a8a1a7c34f0949234e130820c91a30cac30848cf84f20c4244ac5f1112a15fa466c22904b1232e0e8820e8a4b130429248c981f21c6238dc4b103a21c6a463c2d708fd1aee0a186ba918b))) (q (q (ReplayFast.packedGroup 6 0xabc28a844b005903161b3845080a3133c26884d30bfe165c2c082b702fe0e0c01a80c501ae014417c402d805a063a2c9c4ab0e25114622884de8ad709740d8856b0c6a1214318456b904219cc40c88790ad515f625c86568af704f40f740c1913200d406043238cd619cc2bd8075064515ee2b886170cc115d6005854886bb07241f041f7838e07da17ac2bf06d90b961ae82e505e910e621c830a8a1b020406d4477908e07da038c8d500e110e646a88a487c709e421686870aea207218ac07b0d050aae00b800484af126c26884d311b60c22121c00b0b4108a63f084e683cf0e241bb80c081c317ec04a856680170384290800a81c314fc12b81e701c2090c02d86c50d35038611480e084af0494121c0a50015085e36481e903d619cc04c821580260012093c439024e0f8a0f3c00b034b03cc05341298cfe072c26486610c2a22f2005c47703f6002c2a040eb902e166205fc2150b05002e23b800b03ce03ac094825901e2069429d83850a8613040e2862d017e085a10ac4130832107c10a415b82ae12bc24c849d0e0e1042094c0eb0a7211dc094825681d706940f384770c16002c29c825304ae096418a80f10556090c1c2853d02fe1544257815702b603ac0dd8750848713240e8856b0af615f429986c70486010425781570376007c10742ab88ee15ca0f3c53903ce11dc12b812900c61432094c1b10252182429f412989d6094c2c385830fe607242c988af02520aac36246b9895e23ca34ec4af0d3903ae0e880ea8d3f12ac34f44bd896a12f21d2c4a9074904a625781288d6712bc470469d885223da003c147000d13de25884f68c0312bc47a409783aa025a2ddc3370dcd169e08987a88b0b12c430044bf89561aca008c2cb00210c562128419082613240d78315097e1fe40a0838106e617bc15b44bf8826183c3bc88de862b06bc43a87790b1508562d285a707ae1a720f3c1a508ee14e4264821504ae06bc0d8831500c6079c0f0812b090e1f1c29e86c7097e154412181570082008c0b84315862a14fa2bdc1d1109e1614264857d0db615ea2c2c38507020dcc2b587af056d15ee2bd87f90ad511de35d822b0a81026e04d8040814703cc02f80a2834b154c23b86b9034a148603080a4834b08ac27586bb0dbe2224290843d088a16142dd81a502821b4621487cc8d77089411484be8a431e1c1ae883d096a202c00583ad0fe21484296878f07311ae623b82291022222435c880d0b351ae629f88890a57208429e4477896a11da25fc53912021c6c2a144bd897a12fc242852a8d5f12c4383458f8c36163a353c3810e2919a62bf806d0cd11a6e0fd8540818b05fc45940c18f4a031204bc09701820162049c09301751a5e01180bc82b71dec0ad80d48cfb0514330465786ba136a14bc657083a0a5a30ac013043a014430a45598abe20842ac466985f215fa005c4eb04a6002a300c2ef01320c821c6c38d0c01002e005854c8a5714ac3a6466583e220240f5400b8016198e07c80a681c303842b8865383921aba309c4e509921f72304c1c90c35002e00585388c03116427345f98992139223bc4f104ae11dc36f45ef88ae060c0ca45e5871a176622f84e68aeb01ec32f400b801615522b9c465106d13ce0e7869689db0ba4418442183e2194c30c44178ece15021dac5750af10ebe2da84830b610e56210844705ae1f6a128c0f10769002e005825106f316741a5c6730cd61aec00243238c3207c2005c76700150946128800a836706cc45c400b8016150212dc0f704b50c560e58608855701a4002427d80d60fd2139c27d080103160ec80c5115a0ada128c22b03f5049602d88bc8023004414440b3819202ca070c22b045216b205cc1330f4d02b621182728017002c2aa401f811a0012005c01f00160724334801d10f5007e056800b003e0724276401f80d2023405c400b8a9a02b4005801f0556176c07085270ae503862ec84b5015a03842e983950fe103862588124803f02b418a800b003e03841bc85fb0a4e15e2070c00b003e02b4128849501c201dc185835909e60e541d740e18016007c07042518016007c05680e104a202441a5802306450d2e128809100ee02f4083832380820904483425180ee02e405b875d003a190433d40e180321c942f5401f815a12c404a801f0646049434282910052105c070856d0a4e16a2070c8ff04a1002e056800b01c20aae155834a81c3176407083170ba5175e34280b9082f198c1fac07b000903862ec80ad0962007c1918125052212c405680e10096175a1d9c42910c61a6a18ac2ab0a960e5405682ab0629002e056800b055624242a542ab82ae12bc04a871d11e21a143708004855317b42d287730af5049600f80670765046e014802584f210b4154400b804a002a039c12d0b1d009600c84b10a9500661ca831a801700640058551082e06f42a5400b804a02542fc802900321a1400586a700970f4c20b8408804b17e40148019015a17941d986b90236152c1ca87e9004a1b742e14025805217940e8824109921b44020802500e61b6436e85ef005f04b42c64019815a00642fc81250526153c014842d005e0aac154827d000a190404680bb009619ea092c029015a025400f868501c215ec00585a50ee617b2005c09505ce198c00540e18052025405d860101c201241fa88850cc6) (ReplayFast.packedGroup 6 0x1274187856b0b360014232804f041e14942cc43558fda0ffa1a7c4c70fd90d361a6834e86a70d4c1aa84a4899f0d7c26743cd85b604641e64427828a13ca184c345069a0c2218ec42707ae1b3a146c28d063915361c084e88a030df427243ad8226140218ac33706290cee1d6833a867b0eb419e4391875a0e421c7c3ad071d143e1d6850e85bf0eb416f42dd875a0b721d4c3ad07510e9e1d683a6879b0f342a643c7878e15321e5c3cb0a990f261e4854c879f0f3c2a64115822a153208cc1190a9903fe07f854c8207040c2a64105820a15321cdc39b0a990dce1b9854c87830f042a6437186e2153208bc1170a990ca6194854c878b0f142a6432f865e153219cc3390a990efe1df854c877b0ef42a642d985b215321e1c3c30a990b6e16d854c87770eec2a643b9877215321d0c3a10a990e8e1d1854c873b0e742a6439f873e15321bdc37b0a990e061c0854c86ff0dfc2a6410b82161532087c10f0a990e161c2854c866b0cd42a6437d86fa1532282c5050a991426284854c822304442a6450b8a161532199c3330a99046e19b811a826304c40ef45e58c7a17943e4465f84f20cdc32f421391da054c38b867881ab084c35b80d48d6b075435a47a9895e221a26bc44f06d2135a3d3c82503d91c3e216870e8d2f044c34b47a5845a1f1a3b0c1c90cf2169c47687990ec202d21f1c42b00521ae208dc27907c6046c09b814705260014173806b06191e561ed80048f2709e440e82fd061d1e4618281ec8ef7127c1ff469586561a5224ac4c910e208bc3818269036e037217fc4530dd10bee251849505f60bfc3bd80bd00461e063cc87a08ef7125425188ed022608dc3d04653866e194a3bcc8ed01751dde1ef84af03a612922ebc5d705221952318c4470c6108ce119821e8edb114c34c475184be19d43a6c09104111cb60e081f88e53099410f80c30ce905d60ab81748a0306fc280472585ce12b425246d38f0219b218ec32b06391546258872d012a0cbc369440388ca106a0d0c4030341049e201812681af100c06b415582aa1542326c64d0aa11b46368855082eb05d42a841cb8806072a0adc15b0aa11c6e42785508e2b208c2a843b588060ed21d9c3b30aa11c1e41985508c0318042a846498c92154237ec6fd0aa1002600485508df723c42a846b38d66154235cc6b90aa11a7634e8550882310442a846a38d461542207c40f0aa11bce20188c08a6714cc2a846e7903e154236ec8130aa11b6637985508d2b1a542a8415182a21542146c28d0aa111b6236855088d311a42a843df87be15420abc1570aa1129e2538550895b12b42a8442988521542215c42b0aa112be2578550884f109c2a84471880611c20aec40302b91036206855088df100c237460f8806183a23ac40308e90f761ee855087af0f5c2a8429388060a4a217c403085d0a4620182908d9308943e346c78cae09a40df8232850301ec14046c1805202541d8867911d91afe26487d30d8e23b2181c303060e02f235ec22f03a2087235dc35f0ead1ac62228890816323b4058867882370cdc08d43b186621e520ebc1d7045e0ec438146a78cea099234dc22f0f011a0e00e88828cff0b9c196830a8cd3017c4024661800a050c04281f08a1b09bc13482390ce91206227884287cf00cc28643b1829e19b21a1c6f5056d0a6e16b84250535085e225883d09b2137c24084b90762085a0bac029085605d215fc4d9057e0db41f38343091d175e014832d096202542eb4273885a09ca00dc1470035195e1378267022608ca329c3e3085a1bc4430464d823a104231ac27910820ffa318c41f10bd185e1f48615891607822ffc4ed056d17d6340864d0d8911fe15382d308fd16de2ad858f90fa19cc412457d911a0ffa2b5c05b1081148615882b508c105560aa88e68a2b020c28e81ea899f136c25d85870b8e115622784de886f0ba41bb843688a3113c30e4437899a0d5a203c54107071d9c29f43678a860be6360853a8577089430542af88aa1e4214ec1d50f8109561c9831a844f0174402421785760db2109c0d9008603520fdc4870dfd028e02f8632805b028c01641cb864e0a7414841a7838607142d6402d805a0146290853e805b00b4329853a805b15040fd80510f1e00b2072c419080d00b600582af0e6200b403082250142095428286bf0ed607842da81c1038a12ac2e2886909f6087410f843701ca0adc10986a70245063e11385bc805b1e3c01640d7886e069c238402d831e089c129802d01ae168c2da81cb0af203cc12e860910ed072e00581c9039617d407c825d0362163a0e5c5051175035e016818f0a7e089411380d700161cc435f85b70d6215bc02f8728805b063c113802d044a16a42fd85bd095207243648713013218640f6805b0ffa19a20c7c53f0a860954016818f044a0be40e585fb0a0a22fc27184e5043a10cc10b42f9844a00b40c786bd0a0a0abe016855284ab198c2a6421786e60ada0c7c4c3099e172a016c521005a14fa0bdc35909b5052e225883880a3002c2aa402d80a200b425d81c90dfe13642a7844b029614f206bc1c9042d014601682270a8100b62a1802d0ad6089400580f101e603e429e853b0396014445b821d0306153415b8383006a036c02d80a4805b002c01680c5899e1552016c1cb044a08740bd856b04aa03cc2be8443018a)) (q (ReplayFast.packedGroup 6 0x19d40df87510122011c0a78165016a09f419d400d80120e9414880b1025a09943cc82390476008c0cf817102f2053c1018205085e02d4047800d000a015425283f107e61b2c035833b05a21542006c015001a013416e82c505861b2a1d2c0090d820a4c19b8029016204b41de81af0cea06fc3a880910d3e053c0b380b500b60e942fe85eb0ea61064232857908fe0f7e1b08722874b1a04004825308320e940cf43bd866e1b0401480090162094c132884d02e21e6411d8203082610b40a785a7033e1a0417183a5837a0e063fd85f30ea60d3a171c2e30bf90d3e2c4858085e306f4171c6db0bed0a5e20180088423142c0aa420f8bc61b6c2f441d3868a0e9a0b7c489063105561f086c3033e0cd42f985f10bbe17ac25a82970f8d04b60aa812d02e2084c0fe826482b7181c2f384030bf504b60aa81d303a207540e4849d092e128400486750422040411c809102ce214405a815b02de0ff4096416f802a1902096c75307ea016c0db8675037206bc0458015025a16942c185a10ada05bc26b85070b5104b60db8675037206bc09685ed02de142428384cf0c0505be20c820e825b04b420a858d02de083e1d284fd09f60a4c1d1846308fe0cea0b7c5090a0e1aec2ca415b8cea04040aa8091016a125c108816703720724250800902b600541fe816f03ff16ac127860482df153c36d800882b7125c0df834e82ab125c01e8165042100f6011879904260992004c1570c0200240b8801d0046190437340098c0200f4011816f00121b9a01ec03d06e2186201ec155007a04ac0ab84af03fe1c6c357820f044a08ec046815b02660f7c326846308e60ad4218843505c60bc41c041e58b4a07942e343818d72104c19e84050a5e0ef43a78380877b0b6430342fb83ca1732178c4af0e0e0bec27342e385e21dda16cc4f10e1a1304414415b82ae07fc357871b047612bc107808d044a0554089803d0d72104c19e812b0c0210141f182ab000a004c007813f009a02f4169815b08c611cc15982dd066a11e416c86050816171a16cc2d9088e13c4260858685b317a42f987df0b2d056e08980bd067a055c25783e302b610441e883dd05b2118416e833507860ef427086b908260cf420280a10a5e0386070844507d5038630380e10be216a42e584c105c6071424742d9893e0b0c16c830f067507fe0e981d502aa044c29281ff042a02d2292c1550226180413241558c0212bc37387990942128c0e481d503a61bec1558091012a01040aa852504c914be30185c70e0a1642292c095067a0f8c08b8109015602c418685250df21602292c5490c86168c2bc85e10e4e17da04dc715067a069c34e86fd0e360a3c01181ab0135144e1be84c70dea140414483c507cd13ce216879282070454081804089a70cd41be863689870ce43cd44b3836e23b2256c1470e1d1236014833701790676285819c883b144c297440582ae1ea21fdc1cf11b90ece01485e8875f08bc3698702858f10b4343419d858e0b02023c4b10f321e7c023415d833a05721c0c8c30b990dc6034808d0ec1025e04680670eba025c020434f8c821e021a3c37d09c10cf634e808d07650bde20e8404821f043c0204217842e0972176c3930c9e0e7a168c4b106e60d141768347064e025419e42cb87021382163c79902321432160c26704d2041433a419b8336065402186a08537041408c8040834f12bc0d340d589a6032406a428d86e60e0415b428386a20ea2121c2e906e218420fcc37b06e20ada067c4ad05ce0a32047c1f9011e13242df80cf02560514313859c83f31cc4067835503f2051412141f98e62033c1aa84c90256189c00585c2811f023c35641e384ee22a20e5c71502ae1c7414741a782ae1922047c283019e04ac1aa84c9011e168431385c2811f1cc40678147099212cc248849d011e166c0d38429085a07e20d3c34f045a12641fc827104ee0a6c2cf408f869e08b439880cf028e04dc002812b06aa132425984910936127424c81a700c2023c1fc82cb058e189c02d856b0e42157a047c12b085210b416081e30fe221cc1c983af0aba023c0e541e38c4a16b20d3c34f019e1cc426484b30922127424c81e3091a069c17b827105820fe20f1c1e3019d0b0621481630d92082a141c145019d08b6285854c819f131c24c87ed07f610a439780cf098e131415b84990fda0ffc13b8731050613242cd84b3092212740fcc59f0de6089411685990e26083420180050132168a067c4c7098a0adc24c845907fe09c41aa84c9019e078424681c505ee170a067c49908b20ffc16382d109e60d5426384c90922127402d81f9038a069c2b5889d01b2036c06788d283f3016c24c845907fe0b1c160827705a213cc1aa87310986131c26486d10522149444e80d901b6212c07e850b019e04241d4833d0cf20c7c0fc83ae8a4b15ac29283ad0b5e1b5c2b745af892212743c0452590ca14922b7c56f00c616ca2b5c5c300c615c2292c5770ed2155a279c52509321cc426384c5099212cc24882b708b20ffc38f86d10506173c27987c7044a100c38985d3053a0012292c3550e62131c26284c900160adc2e184590fe61b42279c5bf0f4a16ba1aac4c5098e236c24c83550fda0fe2043c0d1010d0d5626284c711b612641aa8429028e04dc0b18145098a188426284c711b61cc426484910936) (ReplayFast.packedGroup 6 0x3a4002403d8ca215b4002801d03c2016c12880b4807300242a2402f8d160cbc04a82ef012e016439a80e706a20a0c25f80cc803f1dcc2a4400d83aa003434f85548027075435782ef02a6025a006c41900461554006805b03c2122c204400d811a0754255820d044a1bb2004c00d001205ac0b080af04090026006803900120254258871d04be1a1410a4009801a00f413e808d003e085400f803d04fa02340068009028e0012004c03d0d2e16bc05e810901e202dc006827d011a007c155802f00260024149803902c619d40bb842f054a0b4c16f82b105660014065813f009a0d3c28383b706c20d7c2bf404d846e11bc0d6818903a208ca00fc013007a0024149803902c619d401782f3001a000408f8121026e007c02680b70d2e08dc44781ad08de0acc14582df0549013601c81630cea05dc0068135026e04cc017803d04fa023420982f3001204ac055879d04ca1a6c112823b06060b64039401f801a04dc01c81630cea0a540bb4013807a004c00f81170a19007e017803902c619d40bb800d022e02f413e808d05e604d43ce869b026e016c209800902560284285850903ca0f4c0704013801a00f408b80bd0026007c13e403d8072058c33a8177082600bc004800d012201340ea808d0d6a19e412f82090d86124c248805b00ce0894117847501620ce4217814107ee061421d803d02b605940aa403d8a1600f2058c039012201340468209045e089412f81d50d860dc4058802f05e60024129850d02aa067c27a83808123003409a8137026602c401c81630cea05dc004842f06720994112823b045e0c0c0aa84f500e7093c2d5404d816200e40b1867502ee0024006800502e2051c02682a1085d00e6006815302be23b41078038809b003c026403984be016c01c8073001208940ac822f0476003409582fa80e70034009814f00e60dc40024073845e08ec11280090b561f942cd403d851a138201cc00d02a623b40af8264805f00bc33b88ed023a00e401e800503aa023412f80bb0d8602440398208812317cc0048225045e0e92039c00d02be1b0c00483e104da17ac0968047042100f601780390cee23b40068009028e004c007825f016e024404a8675008205dc02682030e020f0c168833a8073047433b88ed001a00242eb829700720aac01e8143028e004c007813f04be0b140488675008205dc0268203040e1c0403982dd05620acc16183a708e2216c281407382ce168c03985f682cf17442c585e30bd21a4c0b3411d801a0474355867502c708e43a6403d852e001201cc0090bae0a4c14b867711da0cdc3728851000a19d4355402f80120034209816d04261b04216829305a200bc19b885900720a94169803d04ea058c002800d02560024099829f044a08bc16d8303088e165c16cc46505b10c0e30287e50b8d0b6e37186cd0c090a7e089826482c71e6416f800505861d94389403d80121b041498337054a216408b82db0f3200f41df876502c509d611d84ab02c71c4c002403990b20cdc21686c1001a058c0b6841304e20aac320829f04ea047c0998303007208ec2c940398d820024006812b0072044c47685af0f3206b4231821d07da18142fb85c7062b130440d4039891a01dc01c83ad02e10c0e0048117058a21441818077079e0f1c01c850907560eb415a8799008211bc0d6402f8012003410986c1085a0b440b185eb0bda00bc006812b00121b8c43784470be2163435f81330b860014071808d0be62284104402f8012003410986c1085a0b4408b8047011a18640028133005d0b461498143002e004c09f802f066e0c541628697054a0b0c16f402f8bda00bc2d04213801a058c004831707660b4410943b38012075404682090d86089411785f3074b1f942e1434f895608ec3cb826d074e045a18bc317052e084e004800d0426001218bc009001a0b460a3842e858b045c19a80bc852f0234035825e852b10bc004427d8cf21de212fc67911da02d2109c137085d0586006816100461e641044169876a16020acc4190ae5011e01483390175003600680470a1904b620c81bd02b21d4c2f9834f0b55011e2598212807b09b44288674801b0024096800d007a054c4768047052602dc0a7816904be09f42fe4047812a23bc023427d80b61b0c284850709ee02342fd80050d1a01ec2f5425f801a00f40a9812d11da05a412f827d0d860ecc05d425f8ba200220b4c03d02a60b140b4420f840609920b4c4eb0012003401e8153016e23b40a7812d01761eec014802302d21e643d0825f000a01ac458820e84bf0a5c14a800d007a054c476812d05a202ec428825e85a300a401180470bc10a562758009001a00f40a980b711da053c096829505a202ec3dd802302d21e6402387a1000a124c03587d905c50b4601e8153058b23b413ec09104bf080c35340b791da1a5c37780b6840b008c0b8c79904c900f63a8803d02e1059e0b385e7062e142a0b3c15b00ab120c285400d81620024006832f0a120ce419a850b00aa09941128799045e008c0b88179029e080c20980b500b6056c0aa875302ca177c20185f282cb18cc2b9858082ab17f43f285c480ab003428583350672142419780b1025a002433a81bf0ea2097c04887a102ce059405a81550926016c02a88f911610156004820f05c619c414b8604801b02c409683a5001a)))) (q (q (ReplayFast.packedGroup 6 0x24a006c549005a101c0068538801f05e40ca816d001e00da14fc56310ae168214bc13900090a560b8889c83f7198c0fd81e1049a1104068802d03be0a5425c844509be0db415e80b4852b110415f84da84bf12e4016835b09b60d0405285490636097c2a5428d873e1552145c2f50c390a0e19281a284fb12743aa416182fa058204cc0db0a7500be01782a680b302641738353069a0164182858483270ddc29d418b832605f40c5816084eb1fb41a340978736025c1ab426386f61bda12fc05b00ba093c0584169873605a20f2c05f00ba16820e0c103065e1f520dbc1b704c906ce0e08806827f04fc0d94083810614ea060c1e50181096e173832b1155042e085853a80ef01dc29d42518a761c2421c420183120ada0adc7310402056a116c171045901ae13c865300d60bac3df41238e2a0a3c189800b0245011e38a842907ae1acc3788046840f081c276424f86fe14ea126c05d0a750446088853a84970af41b64203841e080c412424385ce1a5209bc17d026d066620f872b033221720aac2b7087a0e740aa42298f220ff2111c00b0b6908563e283fe80f3072432380790ab9084e0be826e8423131410040c181aa03020a4c1490a7904de09b853c831b06342904109831a0422107c2230a7908362ec853c840f144c29e40c1818214f20cdc19b0a7908162f2853c840714cc29e4201911614f20ffc3e70a7907f6114853c83cf15ec29e41b3836614f20f2c1e70a79072e157853c817302e429e41bd8bde14f20ddc6090a7906e646b853c82ff05fc29e41a9835214f209dc13b0a79061e0c3853c836b1dd429e41ad8c3614f20d5c7ad0a79068e3e8853c832f06d429e41958f6a14f20c9c6670a7900c6018853c8307060c29e418988ae14f20c2c18d08c100ce019853c82fb06e429e4179832e14f201ac0350a7905de22e853c82e3117c29e416d832a14f20b5c45b0a7904fe09f853c827b04f429e4169865e0f220b3c1ab08e1058e196816282cb05f429e416385ce18dc46a800481df03bc32b4161832614f205dc0bb009e02f20afc49f0b76197a039c01f00e5056e14684e482ab06c438c860b01e208941e584ff05a611f20a7c3330c2104e609c853c808f0b9c1758709051e218c023414186fa139a09bc42d0282213209ac1410a7904a6212878a824f0b9420e87f68247072c0ab86a281d3229c2b640e38a1609a2046c73f0a8501560ce80e30012074424a822f080a132435e8703011a19b4093813502460acc15a84530fde0f641ac838f029e1ba40b480550ad203a42f440558a8e01542a54127845e132435e80e3080a04a40ce81270c1e053c1718137037a07fa09bc495045e132407184050c1e067435e8127029e02340dc826501e20bc409b414f845e07442648703092a023425887b9053a0d4c06541378c1200242d5876f0ad104d63fc81b90282227c16781d1045e17bc1a482b682670ca431d410f8ace158c2ad85570716145207fc0ff021d04b609b80468243119418a411f889a11e2046c08d045e0744394411d8032168a08ac50b022e1b1a084c49907ba138c45f846081df12cc36340e981ea1cca073c3650e910386285837d098a1392042c3370e8a128c323827b010a0c32066c1050a3e099a05bc77b0e8d02d6222841f108502c61738329061502be1998242807300a401c4069897618e403440ab8a0a236204bc6450d1102561f483d507a6119a048c4b70972148a046c6bd03a2098c42581a3075d007e0ab842b003d01ce25781570dfa082a034c6270c5a1a3c095805b06b215f2033c505070a1a62026c4d108a618f2023c3db058d00f61ba86ea807310b40bc402f855a0cac14940238cda14d200bc0170f19007e11c87990cea1dfa00ec61d0b35004e14482c909cd00363c7800b8a96025425886850072007c112802306620cb4005829102ae1c74357870b0aea00140e0801d001a16ac2a580950962008c198800b0522055c38586850e3a001401c801f044a00f435781c1003a0034126824b037603a42b6825b0b0500360f0805b0dd9002e2a58023065a011c00f81d50e3a054c017806900b6055c04a84b1009a0c9c1c982250072004c00585c90019002e2d0800b0b55004e023854b003e075438e8153005e01a40ab801300460cb401c84eb001a1524033856c808f152c04a84b10d0a00142a5809500460cb401e8039003a0234074807301e203dc05a857700b601e400580470ad902362a58023065a007c01c824b0aea1552039c03911d6007a033c03d06c200e42a5800b012a12c4026832705da1552026c54b00460cb425182ef096202543428005115e1abc0a980e9003a00f400f82250072096407880f7016a15dc2b6805b0016011e2aa862d097e15c2011c01f004603c447580388047007c2a5809501761eec01480230c821abc0a9815700ce010201ec01f0a9612c404a832f007a1904357815302ae013433d8041008e019e07782910f6101360118115017500f62a5832f003e12c404a87bb0dc204540fe867a803f152c258809507c2128c00f832f0c820c843dd83a1022a0b8200fc54b012a1bec025801f0a96025437d85d70412054c1f084a106ba00a41d885dd0c8212b4154401f8072152c04a86fb06ba175c104815307c20704258829d0d0a151c1488201072600f400285a101d2007c2bb403d807a) (q (ReplayFast.packedGroup 6 0x17d42de40f38a8a02d4079873d01e604042a280b5006a02f42d4812f0a9e093c0418447083e226c0f7812b02860fbc384883e81e7151405a8035017a16a40978101028203cc12c81f30306063a05ec545016a040405e873d0202151401a854f0a7e093c0418103066608cc18841038202151401a854f017a14fc179810308460be411e4103889e136425c84550886092c24040bd834a04bc01a81410a7d02d629c80bd0a7e154c08083350a9e02d437f875704e2121c1ac8711062102f6080833500fa1d7c449830b017a07e408183c10776036c0ca865b040d050604181e6820315140a087310202056c0bf80d5051a0aec102415b828204040ad423d88a21702115c6310a7d05060a081790a8905062a7855302fe1524189800b028105fe4808548828308ac1228406808305fc0a08040846709c405a410b821601d4261422d9186157a115c3690ead087e39881010a01083e11e84e483b705fc0a0820f01310756004822f0346008c14d41058352027e28681550352002406081050536054c33c820b04fa07540ed828d013d075e0e88241018604340df8264834303040d4811102aa09b433a81d7040a07ec24e80db03421c6a10ec1110352057c1344197844a068a067c26f04d205b40cb408184760b9c3b180cf0102131c3bb800482d30dcc08b816880a7142c0468211045a0ada00fc01f00a5030e11980c3008107261c98248831b04340204119823220aa068c18d01a1060e112822b039105fe062817f04390506062818302810876061821e841f00c4020420181b608120a6c4a1029a191a0e4c0c5041d06ce1468204831f063c2e5412f82ca07240d94095893a139c21e818907de0f5415b812f067e1464298851105aa025423c41fd886206120b8c08104f614720b2c0350a7d05760408895013105060b2821c81a713cc16383d911290006000883b02ba1a0a03dc7670b51008e0e881530046090201ec553050e14fc2a7803d0aea094c318821b0402034c11d84e509d220b42628171056d00f601a85390aea0df419a854f0c6201ec0a080d3099200f20a0c33506fa09d424d824c80f715d401a853909a60cd41be800500f60a040a085fe807b1d0c0fe8187087a0ba4276803d044a016c138828b0c4607842dc84870f8e1dda145c41f0c2d034e069854284eb01dc27681fc828313140c48140840313240ec8219105a0802107c275041d0a1e2c78574850b020c0f54275830e2092139c307050d097e14680d5040d090e14680d5026505ae0b6816b0081076e0608155040903b600081da819f090c07680ce8027004406c80150025093619a8077049e0c2a106c0770cfd04fe03780810009035e09f820d01ae0872106c0c5027e0832076c0ed042d092623181fa848f01fc036800482cf081c0b38204848b01d443e40d181a20e3a11fc0d10721022606880888117034404540cb81a2032a06cc0d90a7508f61c2853a81fb03f429d4031806214ea019c0330a750206040853a80ff01fc29d410d821a14ea083c1070a7508ee1c5853a80df01bc29d406d80da14ea03ac0750a7508d61c4853a8193032429d40c3818614ea063c0c70a75086e275850e833f13ac0cf421789d60ea2106c5030aa9081e27c8554840b13f42aa41ff89f615520fdc4ff0aa9075e1d18554835314242aa419b88d215520cac46b0aa9060e123855482ff09242aa416d847e15520b5c23d0aa90586236855482bf08d42aa41558476155209fc2450aa904c6283855481ff129c2aa40f1899a155206dc4cb0aa903562548554818312ac2aa40b7865618fa059c1c3026101660ea80588157023c13a40a98012075a049c13d02c100e60a28038809301240cd408d86e6024a035c14704e5019e258829c80a7072438d404d904a14da01dc15f00d500d6026803b006a182c046404d805a00d411280a701e203cc29d80a9016e0134029865d0aa9014e331802d0a920dfc01a85050156019c3b68154809b15241aa853b009a0e3415b80b3116e020402940b78076154a054c035007602362a9802d0a9202841aa800e8077198c016808d01b6097c07f81df025600d42a4803b084a02a406081a90e8202da060c02d027d02a606d853b005a152401d833f01aa000441e80c101fe1c440548542827f06c410b40ff907a121c36a84d908920db206dc05d014903560168549007600d406882e9067e20f406d844906da1e1c36a80d50aa9036e17486df09b2155424380d5873a10dc3a380c705090306145868e81531a9406a408d8a8e00b42a4803b006a0ccc30888cf093e016c31a81e1087a214a01dc35906fe09343c24035806a18c42a74035807614ec0168549014207742a7866306fe02340e280a9001e05b426382b702e200d414a871101b60f142ea40a983f6154a046c03b0a7600b42a4854f03f6198c1bf808d0b9605fc45380c101520012046c08d0a8502a601981ff027e03fa046c02d0a920284264800e807703cc054400f801e0dd429c803b02d60ac433180a7014a03cc02d81950a7500ee31e8743011a14ea007c00f040a14ec0468538801f08140ec82b703121d0c0a0853b01ee060c0c4825d04b206bc112800f043606ac01d80ca83b30e1c106419589da0ccc10341798a9200b429c416d898a062431e800c820314142aa40c183b20302049c50b098e139201bc6750202) (ReplayFast.packedGroup 6 0x1bc421388b48023000c1eb84290de205141fe86470db200ac13f81ed04520544180827300e1003e10e859a801b0f94001c003001a004401e4003809a15242a2800f0012000a007c4170006003c06340038a720104001822700610106020804d0a9101062db80310006007e07a80a68007013400185490062003c006801f09aa08ec01e821b1001007e02080030096007a020c0030092007e006803d0bb5000e0268549001a153c36d800d008200c4007800300fe028400f83130fce0894257817d02ae020200fc01f00fe003401880f30a96015c032c2990a8d000e006854f0db6007c007823b0c2601fc02080a1095e0194189805502fa055c00182610101019600f807f001a00c4079809100ae019402a85c0812301542e24083810603a203fc04d0a92105c03f408184ca03f40bf401f803e154a03fc0330a7d010602080090a71019614c8030808301340208406809b00341798065009a00342a7803112021b6c20780ad0a8d0136006800f0a821b5c20b85430a5614fa024c4450a9d00c603f801f00620444007804d0aa500c60188549009214e402f80a480930124007814880930244024807f001e0202048c07f001e0da4040c09100121eac0404091822e01342d44081822e01342de407f801a00c4032c5750a8901362858212806300342a780310e9e00f2018c01f0a8a003c026858f006101362a9819d082d00c62d4850b06fa20b43ff84e8802312d4008401f803e153a001c4af0346055c001823704721e643a5803100de0262008c6ff0a9d003e0078010803f1d3c00640118aa6019403f850b0022007c2a784470ce606642a480e106fa1404274849b009a061203fc01f01e60a6200fc07f00220194006854f0a82151c36d801e80ff0044048800d0a721b5c2a1812501490196006803d0a89015e19586dd0101012e36f800c801f0034349854e801b012c05a854f0d620034007887d00da01fc14b4041848a0102024c7570a9d01160aa80c102fa031435481d1080a1c0c13280df01ae0d4402b80ca801b14fc022800f001a034420b404580ca012a021c13d02fa06d4137815f02d601240218045012610cc0c5404b8aa6003c00680b50096036409882110e6222fc33480b90a910366098802c8097012c29c40d182aa1d6c0d140c981fe0f740cd840c817f00240d183250b7902e641682b6812b07944024079868a059a025c131042606d4089816a801f153c0258079001e02d2048c34b002101e6008854f009602d42238553107218741b385488097004402580ff001a02d4098873109ca04240ad81ff040e05b40e983fb002e034439281cd0cc101de07e818c80eb00242d9404b8096153a020c5630067020c210402d805a06fc33a816b01fa09a2016c26704de04340b540178ce6091c332401382be031406081d6801f004c2a9400d8a8a003c006873b0169004e2278890801f151400b854f001e003405a801301e605e411d85f5088e0e542a38083005a04ac0f781710c8d00b63e18806802f0d2c00b854f001a18c42ce4017801a004c03a83230d8a183440b4013801a0046115854e801f153c00680b5001e151400888c90acd00463188011088e024404188bd119208b2008c8c90ab5003e05a800d0a9e111c0078631036214fc00880750ebe004c2dd86470e89004e09485468023154c2a484471071003e2a785db10aa0de2006c545030602d42a7802d0022004c00681bb027a01042ae400d80261cc4006800f0a7d004e0508013027a06b403c81f0802714fc20f80f704b2003439881d90026005c316805b056e0dd437a84e70cfe09c421e822302de0fa200bc731044a107c2a181870c42058c111841703a2203c38d4013801a1cc40ec853f01ee107c12c822504ba06bc0c484e706b21ccc00985430c4e04ac20b85470fc605d2009c2b5037a06ac05c4011805a151405a81830a9e107c008801303ba06ec07540138e6205e411d81d90232139c09780f9012900462a7873109aa091429f800d0476076403b820d09ce10f40c487b702560d0c13883e907a20f4c07f803302ae05d42088013051200440b0815d01ba005a016c545016a00b407b8629017e05e41c1813d0192157c097875903dd03262a7841f0fc6080a05fc767017e031e29f813d0c5d02fe0a4800c808304bc0f4402d8a8a02d40c187310a9e010401a802d025e03e42a481410476076405f84e7012b10f40c482b705d2041c1f482710eb21bd2020c18303e6151405a873109aa153c02082f30476076420f80330232003c0a0810f04e20252019c7310476139c0c4843d03b2153c122807700660adc17484ed0dea09c41f48107066e004c14480c701d900ce03b8033056d01062a2800d048a14e2019c0c90082036401986a48307151405a86630aa6019605a854f0a72019435882450a7d024641c854880cb111435d875709b20d8c1b284870122078428b806481a322fc27180d109c90466007855a808301040ed410787a20f4c07f84a48083041c02040cd835204640b580cc82ff082c44b8208819b1cc40d48269019a07ec1dd84e482b7138c45f81fc81e7107c2a740b5816a06a407982c0828703540d940cf82fa033a081c66f0a910406382855e81e702d40b581a9023103360668268819f044413540bd8352045c06740b58202087c0808545016a00d407980bd0b52))) (q (q (ReplayFast.packedGroup 6 0xc15a807880030004002850b00e2023400840138572047a002c01d0009001e24b8080800b14e4000800501b2025429c8001000a036401e88050236016c37a861f00f9001629c800500a21522002c001000a00d402a8007002600642b2873f0b89004e00185a30242166a003c10d047604fc03e40058236188405c40018aa6001c000801f000a02f4042844b0206004a00fc041000d00060038001000602cc00340018012000c00281170672004c0188029098600040454007800e007c2a4801306d21e240234021800612d43f88889027a1a0401083690d22202c26e843f0ab2017c0518126804316cc36b80d70b85007e002801f000e004c010802386d206a43d9868f0ab6166c051815f018a050c2d140218ac616840f2862303c216cc24381c509b2170c2258044803f1e1c003800500260da42b185a103ca1b7c0f08623089607142d9801b83aa170a003c01b0006007c149800500260084003800506f606a419980af007a00c401282a3004e0ee40b581fb056e10c405a4021800a004c25a817b000f0ccc08780df093e0bac003401f800a007c3d180b8803f0ccc1738135015e06a414680d5079a0adc0b58200800f03d40434005800e001400f80850be2004c01880490cd604dc07d813b025a01fc02d83de803f001c00f85fb002616a401085890be1008600180b30009007e0028007003e00242d4801300760302003c0070009007e1988029006e00e2003c01306ca1e2408c40058026007c00385fb000a00c4024813703da006c02d864b0be1007e011800480370124086801b09421e9a002c5530026001c00280bb003e00842ad401f86ca215c0f287390b450016018801306ca007c3c48004803f00f41b2801f0aba156c0e181df09be04ac21e804a800f154c003802381ae004c3b885428037012407e4007800e004c05d801b00432194346401b8cd2156a003c0070026000c1958125017200f40188023010e024c010801b059a0b7c017402380ce161411c81550612085a003c013000e00ac29f4007824a0cac05c803d00260d940188023000e0354043804f016e0c2411f87890065008e29380138026008c08580590b52008c00480e880b3004c011811900820874050404191120462011c01d002601042d480030ace044420c80590be201843b585bd0342119425e862d09e2172c11281d1004609940d781bf08f6030c21e849901e6060202cc24f00fa043409f4041802614fc20b804111120682020c069082d004e009824500260024009804100b2052c03d85bc80b30464009404180761522009c013003b034402040138026007402c801d00d6088429c406b803a0d7c009868f0b3501a6018817d024605cc43581530f3201dc0d140598ace01642d44013880e08bc009802300ee067c2864047837601060188046803b00742a44033824600c40398040803b00cc0378553007a0074034806b0026150a035c10d006200f436f8787087a0d6403580a700da0c3a00ec10d010601f41ac823503260adc05a843d003a13740094005821a00c40be8123013205cc052886b000a054c249886c80fb043401e807c80df043403785a9027e16f43be80d280df01bc018853f089600f426c84df090e0d640f081df0e8e016c09580c701bd01f607c830f00fa1c22037c10d0062048c08980dd056e064c09f80f880db01bc002404d839e01b40f54003809a000c04d802901ed00ae3b980ba8007000c0bc85450056013205dc29f0be101c604780710595022e05d808a81c3142c048c2190bf20dcc04840c98a16023c107404d809a101a060c5f10f5616f2050c7050a8501663e785ca80af08c40db40418082012a026c0ed008f0204339887d039e001c0024035882e0472008c107056d000e0a08003013600ec001c14100ae00440018567009a050402380c502010046008804d028200d400180c10bb6011c06287050b7d000e026814101c2055c0768047024603240788002809b05040268057811e011a026c5390022050401a814501fe03b402680eb008e028421a887f095e0384084805700b20a3a0a2c02b0bb50306015814080b301640604141882e0042074c7670b79013636f843d01d1000e06082b700e60132000c001000504ee3ca8002826f053400140d381a6000a09ac263000502ae05580028137026c001412d8c56000a023c047000500ee01d800282530854001412584b6000a091c1350005046e17f8002823304dc00141138372000a087c14f000504360968002807300e40014109863a000a083c8a3000501a60348002811f023c00140ff834e000a057c0af000503f6163800281f313cc00140f7867a000a07ac4ad000502ce08d8002801b003405940f383c6000a076c429000503ae38a800281d31b4400140e187ae000a06fc8cf000501ae03580028037006c00140dd8396000a06bc67d0005034646280028197095c0014025804a000a063c2fd0005030646d80028173234400140b58dd2000a056c13b0005029e4408002814b1a1c00140a190c6000a04cc8850005001e00380028127209c00140918fda000a040c737000501fe1fe800280fb051c001407382ee000a038c4590005015e1fc8002809b0ffc001404b8802000a024c1450005010613b8002807b09e40014031885a000a015c00300e6048a008c53f0022000c03e83d70852) (ReplayFast.packedGroup 5 0x743b88016803b002400b80e7106a1562008c0110ee2007a00ac01d0006002400a85bd000216c420c80d70b5a13043e38299044a142c160401f8012000406b85c0803b00243968080802b007400a8117096a222400f401d802e005425a8783001221f409c8009104a008200dc0d70011005600a801706ca1e240a48008802b005c1b28789096a002400b813d035a21f425081cf003602242a480150251006e2c78008802f005c00440118012000443e8673009a2052004c0110011003e00185e7083617ea004c0090032041400c800f0a7200240d4801b003a017439f86230b5a02442de401d8032003c00485a90b3203842cd81c70352023c000859f03ea000c0a185a30636072420d401b8032003c0648552801f006400481a9013e105c007401384861712007c0030002006400481a90522167c2cc800f0046168412185a308ee0c6c009841a801f166400c80090352003c38281c703ea033a009c22503910036407800280130064009800d0036000c00484650002007428580ef0836000c2d888730b8100760128002803700640068889022e014c00e801b017d007600180290b5100360098019001a007400180010a72009c06480e10e7e100c2e0402780060004012c4030bcd003644480030002004c00c805308ca003420d85e6801b000c00980010032007423284b50fe20e5c012883d06d6148c28d800d004e000c00081d50806158439f85c0804f000c2ae85b100ba185417b401d80061194000841b0b3d004e00180190a7e004c08b801d044621cc2e28283111204542fd401d803a00240158889004e045c01780750b7a018c070862d0b5900be00187ab02b217c411280e28057000c444800105221954017802b0b7900be2858169015500ae001832f022e188c0ac805b044a06dc3ea40278006045c06480090b7a21cc2e5862300ae016c0e0401d822e014c05f8117003700a400140138a96000c232853f0032006c009853900ba078424580e48027032400e80030832119444485670be2018425e80130cb213bc1a0839906de14a4296401d81920ca4173824f0616235402d8251111218b42e580cb0c4602a42de401b803a0064029853f004e154c25a88650c46136c1b485630b661cfc00d4027803a00640298553000600640008291000612d4173832908ca13bc26d839306b20c7c05888d5009e021a00ec0190a7e000c0888053000205f401380250ace17c403084bd003900a625a801c804f000c148832905ce093c09a88d504a202b415b839b026606442488096804b12d4088801f800600760cb87c68033000c000841900c90006000834b000200460048406800b)) (q (ReplayFast.packedGroup 3 0x105a000c00102f214e400081a5000204bc142853902ca00062a2800901a200041a58008800300540048011000216f4047813109ca041c45f82b7000e0012000c0150032033400a8011003206a4004804901ae172c0e3800f051a004c00081f502850006001801501aa00240008291093a126c06d81ed064e11c401f809c8027000c00a80d5051a06a400480010522097c0fd849d093605b40f6809d064d003e00480d70b9600042fd81f7044a004c231800e802706a412a81fa8023005400480110352005c0088003035200240008291003600b40218789089613641b484850a920c6400940178e0a010a008c01105ae) (ReplayFast.packedGroup 0 0x306960002001c53f0006106400680010016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479660 : (runProg 6 (evenMask 217) (s2479660,get4 s2479660 0) p2479660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h94 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479660 := ⟨⟨⟨⟨⟨(R u65 Z22 65),Z1381,(R Z2593 u122 122),Z4153⟩,⟨Z484,Z1756,(R (R (R u56 Z2885 56) u64 64) u184 184),Z484⟩,⟨Z790,Z2152,Z3262,Z790⟩,⟨Z1056,Z2369,Z3979,Z1056⟩⟩,⟨⟨(R u84 Z183 84),(R Z1497 u94 94),(R u56 Z2659 56),(R u84 Z183 84)⟩,⟨Z546,Z1861,(R u121 Z2943 121),Z546⟩,⟨(R u65 Z845 65),Z2219,Z3663,(R u65 Z845 65)⟩,⟨(R u71 Z1165 71),Z2415,Z4025,(R u71 Z1165 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1590,Z2758,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z626,(R u101 Z1932 101),(R u57 Z3118 57),Z626⟩,⟨(R u84 Z903 84),(R u37 Z2278 37),(R u3 Z3905 3),(R u84 Z903 84)⟩,⟨Z1235,Z2477,Z4053,Z1235⟩⟩,⟨⟨Z456,Z1642,(R Z2802 u120 120),Z456⟩,⟨(R u71 Z739 71),Z2064,(R Z3205 u122 122),(R u71 Z739 71)⟩,⟨(R u84 Z999 84),Z2342,Z3948,(R u84 Z999 84)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u121 Z2532 121),Z4106,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1388 u92 92),(R (R (R (R Z2618 u19 19) u35 35) u59 59) u179 179),(R u65 Z64 65)⟩,⟨Z488,(R Z1761 u97 97),(R u57 Z2926 57),Z488⟩,⟨Z796,(R Z2164 u122 122),Z3300,Z796⟩,⟨(R Z1074 u69 69),Z2373,Z4002,(R Z1074 u69 69)⟩⟩,⟨⟨(R u84 Z187 84),Z1557,(R u84 Z2677 84),(R u84 Z187 84)⟩,⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),Z1868,(R u121 Z3037 121),(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140)⟩,⟨Z859,Z2250,Z3743,Z859⟩,⟨(R u71 Z1172 71),(R Z2432 u103 103),Z4032,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1595,(R u56 Z2767 56),(R u71 Z368 71)⟩,⟨Z635,(R u101 Z1937 101),(R u121 Z3138 121),Z635⟩,⟨Z907,(R u101 Z2310 101),(R u3 Z3921 3),Z907⟩,⟨(R u121 Z1265 121),Z2484,Z4060,(R u121 Z1265 121)⟩⟩,⟨⟨Z469,(R (R Z1655 u92 92) u94 94),Z2843,Z469⟩,⟨(R u71 Z746 71),(R u121 Z2096 121),(R (R Z3210 u94 94) u122 122),(R u71 Z746 71)⟩,⟨(R u84 Z1006 84),Z2348,Z3959,(R u84 Z1006 84)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z2562 u58 58) u178 178),Z4113,(R (R (R Z1336 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1392 u92 92),Z2646,(R u65 Z68 65)⟩,⟨Z525,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2935 121),Z525⟩,⟨Z800,(R Z2169 u122 122),Z3318,Z800⟩,⟨Z1121,Z2379,Z4011,Z1121⟩⟩,⟨⟨Z287,Z1581,(R u101 Z2729 101),Z287⟩,⟨Z579,(R u101 Z1891 101),(R u121 Z3041 121),Z579⟩,⟨(R (R (R Z887 u2 2) u17 17) u20 20),Z2258,Z3818,(R (R (R Z887 u2 2) u17 17) u20 20)⟩,⟨(R u56 Z1197 56),Z2450,Z4038,(R u56 Z1197 56)⟩⟩,⟨⟨(R u65 Z418 65),Z1604,Z2773,(R u65 Z418 65)⟩,⟨Z652,(R u101 Z1941 101),(R u121 Z3149 121),Z652⟩,⟨(R u84 Z947 84),(R u101 Z2317 101),(R u3 Z3929 3),(R u84 Z947 84)⟩,⟨(R u121 Z1274 121),Z2488,Z4070,(R u121 Z1274 121)⟩⟩,⟨⟨Z476,Z1712,(R (R Z2855 u103 103) u120 120),Z476⟩,⟨Z758,(R Z2112 u97 97),(R (R (R Z3233 u59 59) u64 64) u191 191),Z758⟩,⟨(R (R u84 Z1017 84) u92 92),Z2356,Z3964,(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z2568,Z4138,(R (R (R Z1340 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨Z87,Z1489,(R u60 (R u56 Z2652 56) 60),Z87⟩,⟨Z535,(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),(R u121 Z2939 121),Z535⟩,⟨Z804,(R (R (R (R (R Z2194 u11 11) u35 35) u44 44) u59 59) u171 171),Z3488,Z804⟩,⟨(R Z1127 u94 94),(R (R Z2404 u15 15) u39 39),Z4017,(R Z1127 u94 94)⟩⟩,⟨⟨(R Z298 u69 69),Z1585,(R u101 Z2745 101),(R Z298 u69 69)⟩,⟨(R Z596 u92 92),(R u37 Z1906 37),(R u57 Z3111 57),(R Z596 u92 92)⟩,⟨Z895,Z2267,(R u3 Z3895 3),Z895⟩,⟨(R u84 Z1219 84),Z2463,Z4044,(R u84 Z1219 84)⟩⟩,⟨⟨Z436,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2796,Z436⟩,⟨(R Z703 u94 94),Z2052,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z703 u94 94)⟩,⟨Z958,Z2329,Z3941,Z958⟩,⟨(R u121 Z1280 121),(R u121 Z2519 121),Z4074,(R u121 Z1280 121)⟩⟩,⟨⟨Z480,Z1752,(R (R (R u56 Z2880 56) u64 64) u184 184),Z480⟩,⟨Z777,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3258,Z777⟩,⟨(R (R u84 Z1022 84) u92 92),Z2365,Z3972,(R (R u84 Z1022 84) u92 92)⟩,⟨(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R Z2588 u122 122),Z4142,(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1384,Z2594,Z4156⟩,⟨Z485,Z1757,(R u57 Z2923 57),Z485⟩,⟨Z791,Z2154,Z3263,Z791⟩,⟨Z1058,Z2370,Z3999,Z1058⟩⟩,⟨⟨(R u84 Z184 84),(R Z1498 u94 94),(R u60 Z2661 60),(R u84 Z184 84)⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z1865,(R u121 Z2944 121),(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u65 Z849 65),Z2220,Z3665,(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),Z2418,Z4026,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1591,Z2762,(R u71 Z362 71)⟩,⟨Z628,(R u101 Z1933 101),(R u121 Z3132 121),Z628⟩,⟨(R u84 Z904 84),(R u37 Z2281 37),(R u3 Z3907 3),(R u84 Z904 84)⟩,⟨(R u57 Z1239 57),Z2478,Z4056,(R u57 Z1239 57)⟩⟩,⟨⟨Z459,Z1652,Z2806,Z459⟩,⟨(R u71 Z740 71),(R u57 Z2067 57),(R (R Z3206 u94 94) u122 122),(R u71 Z740 71)⟩,⟨(R u84 Z1000 84),Z2343,Z3951,(R u84 Z1000 84)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2537 u97 97),Z4108,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1389 u92 92),(R (R (R (R Z2619 u19 19) u35 35) u59 59) u179 179),(R u65 Z65 65)⟩,⟨Z491,(R Z1763 u97 97),(R u57 Z2927 57),Z491⟩,⟨Z797,(R Z2166 u122 122),Z3306,Z797⟩,⟨(R Z1075 u69 69),Z2374,Z4005,(R Z1075 u69 69)⟩⟩,⟨⟨(R Z189 u67 67),Z1560,(R u84 Z2683 84),(R Z189 u67 67)⟩,⟨Z573,Z1869,(R u121 Z3038 121),Z573⟩,⟨Z864,Z2251,Z3746,Z864⟩,⟨(R u71 Z1175 71),(R Z2434 u103 103),Z4033,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1597,(R u56 Z2768 56),(R u71 Z369 71)⟩,⟨(R Z647 u69 69),(R u101 Z1938 101),(R u121 Z3142 121),(R Z647 u69 69)⟩,⟨Z908,(R u101 Z2311 101),(R u3 Z3923 3),Z908⟩,⟨(R u121 Z1268 121),Z2485,Z4063,(R u121 Z1268 121)⟩⟩,⟨⟨Z470,(R Z1656 u94 94),Z2847,Z470⟩,⟨(R u71 Z748 71),(R u121 Z2100 121),Z3211,(R u71 Z748 71)⟩,⟨(R u84 Z1008 84),Z2349,Z3961,(R u84 Z1008 84)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2563 u58 58) u178 178),Z4132,(R (R (R Z1337 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1393,Z2647,(R u65 Z69 65)⟩,⟨Z526,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2936 121),Z526⟩,⟨Z801,Z2170,Z3324,Z801⟩,⟨(R Z1123 u94 94),Z2382,Z4012,(R Z1123 u94 94)⟩⟩,⟨⟨Z290,Z1582,(R u101 Z2736 101),Z290⟩,⟨Z581,(R u101 Z1892 101),Z3105,Z581⟩,⟨(R u84 Z891 84),Z2260,Z3854,(R u84 Z891 84)⟩,⟨(R u84 Z1209 84),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4041,(R u84 Z1209 84)⟩⟩,⟨⟨(R u65 Z421 65),Z1606,Z2784,(R u65 Z421 65)⟩,⟨Z653,Z2011,(R u121 Z3150 121),Z653⟩,⟨(R u84 Z948 84),(R u101 Z2320 101),(R u3 Z3935 3),(R u84 Z948 84)⟩,⟨(R u121 Z1276 121),(R u57 Z2490 57),Z4071,(R u121 Z1276 121)⟩⟩,⟨⟨Z477,Z1726,(R (R Z2856 u103 103) u120 120),Z477⟩,⟨Z770,Z2117,(R (R (R Z3234 u59 59) u64 64) u191 191),Z770⟩,⟨(R (R u84 Z1018 84) u92 92),Z2358,Z3965,(R (R u84 Z1018 84) u92 92)⟩,⟨Z1341,Z2570,Z4139,Z1341⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z1494 u94 94),(R u56 Z2653 56),(R u84 Z179 84)⟩,⟨Z538,(R (R (R Z1844 u4 4) u44 44) u164 164),(R u121 Z2940 121),Z538⟩,⟨Z808,(R (R (R (R (R Z2195 u11 11) u35 35) u44 44) u59 59) u171 171),Z3491,Z808⟩,⟨(R Z1128 u94 94),Z2409,Z4018,(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z320 71),Z1586,Z2748,(R u71 Z320 71)⟩,⟨(R Z597 u92 92),(R u37 Z1907 37),(R u57 Z3112 57),(R Z597 u92 92)⟩,⟨Z897,(R Z2270 u124 124),(R u3 Z3897 3),Z897⟩,⟨(R u84 Z1220 84),Z2465,Z4045,(R u84 Z1220 84)⟩⟩,⟨⟨Z440,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2797,Z440⟩,⟨(R Z704 u94 94),Z2055,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z704 u94 94)⟩,⟨Z961,Z2332,Z3942,Z961⟩,⟨Z1282,(R u121 Z2523 121),Z4077,Z1282⟩⟩,⟨⟨Z481,Z1753,(R (R (R u56 Z2881 56) u64 64) u184 184),Z481⟩,⟨Z785,Z2144,Z3259,Z785⟩,⟨Z1023,Z2366,Z3974,Z1023⟩,⟨(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155),(R Z2589 u122 122),Z4145,(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1385,(R (R (R Z2615 u35 35) u59 59) u179 179),Z4157⟩,⟨Z486,Z1758,(R u57 Z2924 57),Z486⟩,⟨Z794,Z2158,Z3293,Z794⟩,⟨(R Z1070 u69 69),Z2371,Z4000,(R Z1070 u69 69)⟩⟩,⟨⟨Z185,Z1553,(R u60 (R u56 Z2664 56) 60),Z185⟩,⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),Z1866,(R (R u121 Z2945 121) u122 122),(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u65 Z853 65),Z2221,Z3666,(R u65 Z853 65)⟩,⟨(R u71 Z1169 71),Z2427,Z4028,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1592,(R u56 Z2764 56),(R u71 Z365 71)⟩,⟨Z631,(R u101 Z1934 101),(R u121 Z3136 121),Z631⟩,⟨(R u84 Z905 84),(R u101 Z2304 101),(R u3 Z3909 3),(R u84 Z905 84)⟩,⟨(R u57 Z1242 57),Z2480,Z4057,(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),(R (R Z1653 u92 92) u94 94),(R u56 Z2811 56),(R (R Z462 u2 2) u9 9)⟩,⟨(R u71 Z742 71),(R u57 Z2070 57),(R (R Z3207 u94 94) u122 122),(R u71 Z742 71)⟩,⟨(R u84 Z1002 84),Z2345,Z3952,(R u84 Z1002 84)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z2541,Z4109,(R (R (R Z1313 u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1390 u92 92),Z2642,(R u65 Z66 65)⟩,⟨Z522,Z1799,(R u57 Z2928 57),Z522⟩,⟨Z798,(R Z2167 u122 122),(R (R Z3311 u120 120) u124 124),Z798⟩,⟨Z1076,Z2375,Z4008,Z1076⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),Z1566,(R u84 Z2689 84),(R (R (R Z269 u2 2) u5 5) u8 8)⟩,⟨Z576,Z1870,(R u121 Z3039 121),Z576⟩,⟨Z882,Z2253,Z3752,Z882⟩,⟨Z1177,Z2435,Z4034,Z1177⟩⟩,⟨⟨Z386,Z1598,(R u56 Z2769 56),Z386⟩,⟨(R Z649 u69 69),(R u101 Z1939 101),(R u121 Z3143 121),(R Z649 u69 69)⟩,⟨Z910,(R u101 Z2313 101),(R u3 Z3925 3),Z910⟩,⟨(R u121 Z1270 121),Z2486,Z4064,(R u121 Z1270 121)⟩⟩,⟨⟨Z472,(R Z1657 u92 92),Z2850,Z472⟩,⟨(R u71 Z749 71),(R u121 Z2102 121),Z3231,(R u71 Z749 71)⟩,⟨(R u84 Z1009 84),Z2351,Z3962,(R u84 Z1009 84)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z2565 u58 58) u178 178),Z4134,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1447,(R u56 Z2648 56),(R u65 Z70 65)⟩,⟨Z529,Z1818,(R u121 Z2937 121),Z529⟩,⟨Z802,(R (R (R (R Z2191 u35 35) u44 44) u59 59) u171 171),Z3380,Z802⟩,⟨(R Z1124 u94 94),Z2388,Z4015,(R Z1124 u94 94)⟩⟩,⟨⟨Z293,Z1583,(R u101 Z2740 101),Z293⟩,⟨(R Z593 u92 92),(R u101 Z1901 101),(R u57 Z3106 57),(R Z593 u92 92)⟩,⟨(R u84 Z892 84),Z2262,Z3866,(R u84 Z892 84)⟩,⟨Z1210,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4042,Z1210⟩⟩,⟨⟨(R u65 Z422 65),Z1614,Z2786,(R u65 Z422 65)⟩,⟨(R Z701 u94 94),(R u56 Z2025 56),Z3158,(R Z701 u94 94)⟩,⟨(R u84 Z950 84),(R u101 Z2322 101),(R u3 Z3937 3),(R u84 Z950 84)⟩,⟨(R u121 Z1277 121),(R u57 Z2493 57),Z4072,(R u121 Z1277 121)⟩⟩,⟨⟨Z478,Z1749,(R (R Z2857 u103 103) u120 120),Z478⟩,⟨Z771,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191),Z771⟩,⟨(R (R u84 Z1020 84) u92 92),Z2361,Z3968,(R (R u84 Z1020 84) u92 92)⟩,⟨(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155),Z2577,Z4140,(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z1495 u94 94),(R u60 Z2655 60),(R u84 Z181 84)⟩,⟨(R Z540 u67 67),Z1852,(R u121 Z2941 121),(R Z540 u67 67)⟩,⟨(R u65 Z840 65),Z2217,Z3613,(R u65 Z840 65)⟩,⟨(R u71 Z1161 71),Z2411,Z4019,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1588,Z2753,(R u71 Z321 71)⟩,⟨(R Z598 u92 92),(R u37 Z1910 37),(R u57 Z3116 57),(R Z598 u92 92)⟩,⟨(R u84 Z901 84),(R Z2275 u124 124),(R u3 Z3901 3),(R u84 Z901 84)⟩,⟨Z1222,Z2472,Z4048,Z1222⟩⟩,⟨⟨Z452,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2798,Z452⟩,⟨(R u71 Z733 71),(R (R Z2058 u103 103) u120 120),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u71 Z733 71)⟩,⟨(R Z969 u67 67),Z2335,Z3943,(R Z969 u67 67)⟩,⟨Z1288,(R u121 Z2525 121),Z4078,Z1288⟩⟩,⟨⟨Z482,Z1754,(R (R (R u56 Z2883 56) u64 64) u184 184),Z482⟩,⟨Z787,Z2145,Z3260,Z787⟩,⟨Z1051,Z2367,Z3975,Z1051⟩,⟨Z1378,(R Z2591 u122 122),Z4146,Z1378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z1387,(R (R (R Z2616 u19 19) u59 59) u179 179),Z4167⟩,⟨Z487,(R Z1760 u97 97),(R u57 Z2925 57),Z487⟩,⟨Z795,Z2161,Z3294,Z795⟩,⟨(R Z1072 u69 69),Z2372,Z4001,(R Z1072 u69 69)⟩⟩,⟨⟨(R u84 Z186 84),Z1554,Z2676,(R u84 Z186 84)⟩,⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),Z1867,(R u121 Z3036 121),(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u65 Z856 65),Z2222,Z3670,(R u65 Z856 65)⟩,⟨(R u71 Z1171 71),(R Z2430 u103 103),Z4029,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1594,(R u56 Z2766 56),(R u71 Z366 71)⟩,⟨Z632,(R u101 Z1936 101),(R u121 Z3137 121),Z632⟩,⟨(R u84 Z906 84),(R u101 Z2307 101),(R u3 Z3915 3),(R u84 Z906 84)⟩,⟨(R u57 Z1248 57),Z2483,Z4059,(R u57 Z1248 57)⟩⟩,⟨⟨Z467,(R (R Z1654 u92 92) u94 94),(R (R Z2832 u23 23) u39 39),Z467⟩,⟨(R u71 Z745 71),(R u121 Z2093 121),(R (R Z3209 u94 94) u122 122),(R u71 Z745 71)⟩,⟨(R u84 Z1003 84),Z2346,Z3958,(R u84 Z1003 84)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2548,Z4112,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1391 u92 92),Z2644,(R u65 Z67 65)⟩,⟨Z523,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z523⟩,⟨Z799,(R Z2168 u122 122),(R (R Z3315 u120 120) u124 124),Z799⟩,⟨(R (R Z1100 u30 30) u150 150),Z2377,Z4009,(R (R Z1100 u30 30) u150 150)⟩⟩,⟨⟨Z284,Z1580,(R (R Z2694 u120 120) u124 124),Z284⟩,⟨Z577,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3040 121),Z577⟩,⟨(R (R (R Z885 u2 2) u17 17) u20 20),Z2256,Z3754,(R (R (R Z885 u2 2) u17 17) u20 20)⟩,⟨Z1182,Z2439,Z4035,Z1182⟩⟩,⟨⟨(R u65 Z415 65),Z1603,Z2771,(R u65 Z415 65)⟩,⟨(R Z651 u69 69),(R u101 Z1940 101),(R u121 Z3144 121),(R Z651 u69 69)⟩,⟨(R u84 Z945 84),(R u101 Z2316 101),(R u3 Z3927 3),(R u84 Z945 84)⟩,⟨(R u121 Z1271 121),Z2487,Z4067,(R u121 Z1271 121)⟩⟩,⟨⟨Z473,(R (R Z1658 u92 92) u94 94),(R (R Z2853 u103 103) u120 120),Z473⟩,⟨(R u71 Z751 71),(R u121 Z2106 121),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u71 Z751 71)⟩,⟨(R u84 Z1012 84),Z2353,Z3963,(R u84 Z1012 84)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z2567 u58 58) u178 178),Z4135,(R (R Z1339 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1470 u30 30) u157 157),(R u60 Z2649 60),(R u65 Z71 65)⟩,⟨Z531,(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),(R u121 Z2938 121),Z531⟩,⟨Z803,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3415,Z803⟩,⟨(R Z1126 u94 94),Z2394,Z4016,(R Z1126 u94 94)⟩⟩,⟨⟨(R Z295 u69 69),Z1584,(R u101 Z2742 101),(R Z295 u69 69)⟩,⟨(R Z595 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3110 57),(R Z595 u92 92)⟩,⟨(R u84 Z894 84),Z2264,Z3868,(R u84 Z894 84)⟩,⟨(R u84 Z1213 84),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4043,(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2788,(R u65 Z424 65)⟩,⟨(R Z702 u94 94),(R u56 Z2028 56),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z702 u94 94)⟩,⟨(R u84 Z952 84),Z2325,Z3939,(R u84 Z952 84)⟩,⟨(R u121 Z1279 121),(R u121 Z2516 121),Z4073,(R u121 Z1279 121)⟩⟩,⟨⟨Z479,Z1750,(R u56 Z2863 56),Z479⟩,⟨Z774,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3247,Z774⟩,⟨(R (R u84 Z1021 84) u92 92),Z2362,Z3971,(R (R u84 Z1021 84) u92 92)⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),Z2580,Z4141,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z182,(R Z1496 u94 94),(R u60 (R u56 Z2658 56) 60),Z182⟩,⟨(R Z541 u67 67),Z1856,(R u121 Z2942 121),(R Z541 u67 67)⟩,⟨(R u65 Z843 65),Z2218,Z3661,(R u65 Z843 65)⟩,⟨(R u71 Z1163 71),Z2414,Z4022,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1589,(R u56 Z2755 56),(R u71 Z330 71)⟩,⟨Z599,(R u37 Z1913 37),(R u57 Z3117 57),Z599⟩,⟨(R u84 Z902 84),Z2276,(R u3 Z3903 3),(R u84 Z902 84)⟩,⟨(R u84 Z1225 84),Z2475,Z4050,(R u84 Z1225 84)⟩⟩,⟨⟨Z453,Z1641,Z2799,Z453⟩,⟨(R u71 Z736 71),(R (R Z2061 u103 103) u120 120),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u71 Z736 71)⟩,⟨(R u84 Z997 84),Z2341,Z3944,(R u84 Z997 84)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 Z2529 121),Z4105,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z483,Z1755,(R (R (R u56 Z2884 56) u64 64) u184 184),Z483⟩,⟨Z788,Z2150,Z3261,Z788⟩,⟨Z1054,Z2368,Z3978,Z1054⟩,⟨Z1379,(R Z2592 u122 122),Z4152,Z1379⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479660 ok2479660)
